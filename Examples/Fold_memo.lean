/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

import HashCons
import Examples.BDD

open HashCons

/-!
# Memoized Fold for Hash-Consed BDD

This module gives a simple example of using our memoization monad on a
hash-consed type, `BDD`.  Here, by using different memo table tag, we can split
the state of two different functions that are both calling `foldM`.
-/

namespace BDD

/--
Memoized fold with `mdef`.  Since the hash keys of hash-consed values are
cached, our `hash` calls for the memo table lookup are O(1).

Note that it takes a memo `tag` as the parameter, which allows different
specialization of fold to maintain their own memo table.
-/
@[specialize]
mdef foldM {α : Type} (tag : Type) [MemoFun tag BDD α]
    {m : Type → Type} [Monad m] [MonadMemoOf tag m]
    (ρ : BDDVarAsg α) (baseT baseF : α) (step : α → α → α → α)
    (b : memoParam tag BDD) : m α := do
  hmatch b with
  | .T => return baseT
  | .F => return baseF
  | .N v h l =>
    return step (ρ v.label) (← h.foldM tag ρ baseT baseF step)
                            (← l.foldM tag ρ baseT baseF step)

/-! ## Memoized Functions Defined with `foldM` -/

/-
Declare memo table tag for `wmcM`.
-/
declare_memo BDD_wmc : BDD => Float

/--
Memoized weighted model count, using `foldM`.  Here, we are passing the
`BDD_wmc` tag to `foldM`.
-/
def wmcM {m : Type → Type} [Monad m]
    [MonadMemoOf BDD_wmc m]
    (ρ : BDDVarAsg Float) : BDD → m Float :=
  foldM BDD_wmc ρ 1 0 (fun w wh wl => w * wh + (1 - w) * wl)

/-
Declare memo table tag for `evalM`.
-/
declare_memo BDD_eval : BDD => Bool

/--
Memoized evaluation, using `foldM`.  Here, we are passing the `BDD_eval` tag
to `foldM`.
-/
def evalM {m : Type → Type} [Monad m]
    [MonadMemoOf BDD_eval m]
    (ρ : BDDVarAsg Bool) : BDD → m Bool :=
  foldM BDD_eval ρ true false (fun g t e => if g then t else e)

/-
Declare memo table tag for `negEvalM`.
-/
declare_memo BDD_negEval : BDD => Bool

/--
Memoized negated evaluation, using `foldM`.  This has the same state type
(`HashMap BDD Bool`) as `evalM`, but a different tag (`BDD_negEval`), so the
two memo tables are kept separate in the monad stack.
-/
def negEvalM {m : Type → Type} [Monad m]
    [MonadMemoOf BDD_negEval m]
    (ρ : BDDVarAsg Bool) : BDD → m Bool :=
  foldM BDD_negEval ρ false true (fun g t e => if g then t else e)

end BDD

/-!
## Example

Build the BDD for `x₀ ∧ x₁` and run `wmcM`, `evalM`, and `negEvalM` on it.
All three share the same `foldM` implementation but use different memo tags, so
they maintain separate memo tables in the monad stack.

Note that even when `evalM` and `negEvalM` have states of the same type in the
stack, the tag-based separation is able to resolve it properly.

Visualization of the monad stack:

  ┌─────────────────────────────────────────────┐
  │  MaxSharedT BDD      HashMap _hcInd BDD     │  hash-consing table
  ├─────────────────────────────────────────────┤
  │  MemoT BDD_wmc       HashMap BDD Float      │  wmc memo table
  ├─────────────────────────────────────────────┤
  │  MemoT BDD_eval      HashMap BDD Bool       │  eval memo table
  ├─────────────────────────────────────────────┤
  │  MemoT BDD_negEval   HashMap BDD Bool       │  negEval memo table
  ├─────────────────────────────────────────────┤
  │  Id                                         │  (base)
  └─────────────────────────────────────────────┘
-/

open BDD in
private def example_and :
    MaxSharedT BDD (MemoT BDD_wmc (MemoT BDD_eval (MemoT BDD_negEval Id)))
      (Float × Bool × Bool) := do
  -- Build BDD for x₀ ∧ x₁ = N(x₀, N(x₁, T, F), F)
  let bT : BDD := ← hashcons _hcInd.T
  let bF : BDD := ← hashcons _hcInd.F
  let x₁ : BDD := ← hashcons (_hcInd.N ⟨1⟩ bT bF)
  let root : BDD := ← hashcons (_hcInd.N ⟨0⟩ x₁ bF)
  -- Run all three memoized operations on the same BDD.
  -- Despite all calling `foldM`, the tags keep their memo tables independent.
  -- `evalM` and `negEvalM` both store `Bool`, but never share cached results.
  let w ← wmcM (fun _ => 0.5) root
  let b ← evalM (fun _ => true) root
  let nb ← negEvalM (fun _ => true) root
  return (w, b, nb)

-- Expected: (0.25, true, false)
-- WMC:     P(x₀ ∧ x₁) = 0.5 × (0.5 × 1 + 0.5 × 0) + 0.5 × 0 = 0.25
-- Eval:    x₀ ∧ x₁ under all-true = true
-- NegEval: ¬(x₀ ∧ x₁) under all-true = false
#eval do
  let (w, b, nb) :=
    MemoT.run' (MemoT.run' (MemoT.run' (MaxSharedT.run' example_and)))
  s!"wmc = {w}, eval = {b}, negEval = {nb}"
