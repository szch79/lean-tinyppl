/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/
module

public import HashCons
public import BDD.Basic

@[expose] public section

open HashCons

/-!
# BDD ITE Operator

This module defines the ITE operator for our hash-consed `BDD` type.  It also
uses the memoization monad provided in our library.  The ITE operators is also
a good example of non-structural recursive function whose termination measure
is not trival.  In this example, we also demonstrate how to tame termination
proof of such functions, when both hash-consing and memoization are used.
-/

namespace BDD

/--
Encode the BDD invariant that "at least one of `f`, `g`, `h` is decomposable
w.r.t. the first essential variable" as a view.  Each constructor explicitly
points out the one that can be decomposed for sure.
-/
inductive ITEEssential : BDD → BDD → BDD → Type where
  | fstE {g h : BDD} (v : BDDVar) (hi lo : BDD) :
      ITEEssential ⟨(.N v hi lo), _, _⟩ g h
  | sndE {f h : BDD} (v : BDDVar) (hi lo : BDD) :
      ITEEssential f ⟨(.N v hi lo), _, _⟩ h
  | trdE {f g : BDD} (v : BDDVar) (hi lo : BDD) :
      ITEEssential f g ⟨(.N v hi lo), _, _⟩

/--
Find the first essential variable among `f`, `g`, `h`.  That is, the variable
closest to the root node.
-/
def firstEssential3 (f g h : BDD) : Except Unit (ITEEssential f g h) :=
  hmatch f, g, h with
  | .N vf hif lof, .N vg hig log, .N vh hih loh =>
    if vf ≤ vg ∧ vf ≤ vh then
      .ok (.fstE vf hif lof)
    else if vg ≤ vh then
      .ok (.sndE vg hig log)
    else
      .ok (.trdE vh hih loh)
  | .N vf hif lof, .N vg hig log, _ =>
      if vf ≤ vg then
        .ok (.fstE vf hif lof)
      else
        .ok (.sndE vg hig log)
  | .N vf hif lof, _, .N vh hih loh =>
      if vf ≤ vh then
        .ok (.fstE vf hif lof)
      else
        .ok (.trdE vh hih loh)
  | _, .N vg hig log, .N vh hih loh =>
      if vg ≤ vh then
        .ok (.sndE vg hig log)
      else
        .ok (.trdE vh hih loh)
  | .N vf hif lof, _, _ => .ok (.fstE vf hif lof)
  | _, .N vg hig log, _ => .ok (.sndE vg hig log)
  | _, _, .N vh hih loh => .ok (.trdE vh hih loh)
  | _, _, _ => .error ()

/--
Return the pair of positive/negative cofactor of `b` w.r.t. `vₑ`.
If the root variable of `b` is not `vₑ`, return the tuple of `(b, b)`.
-/
def cofactor (vₑ : BDDVar) (b : BDD) : BDD × BDD :=
  hmatch b with
  | .N v h l => if v == vₑ then (h, l) else (b, b)
  | _ => (b, b)

def one? (b : BDD) : Bool := b.val == .T
def zero? (b : BDD) : Bool := b.val == .F

/-
Our efficient implementation of OBDD lives entirely in the hash-consing monad.
-/
variable {m : Type → Type} [Monad m] [MonadHCOf BDD m]

/-
Since hash-consed values are "opaque" representations of their value component,
their size relies completely on the size of the value component.  Here, we
package the reasoning as subtypes for terminals.
-/
def mkT : m {bT : BDD // ∀ b : BDD, sizeOf bT ≤ sizeOf b} := do
  let ⟨v, hval⟩ ← hashcons .T
  return ⟨v, fun b => by
    simp only [sizeOf_eq, show v.val = _hcInd.T from hval, _hcInd.treeSize_T]
    exact _hcInd.treeSize_pos b.val⟩
def mkF : m {bF : BDD // ∀ b : BDD, sizeOf bF ≤ sizeOf b} := do
  let ⟨v, hval⟩ ← hashcons .F
  return ⟨v, fun b => by
    simp only [sizeOf_eq, show v.val = _hcInd.F from hval, _hcInd.treeSize_F]
    exact _hcInd.treeSize_pos b.val⟩

def mkN (v : BDDVar) (h l : BDD) : m BDD :=
  return (← hashcons (_hcInd.N v h l))

/--
Terminal cases for ITE(f, g, h).

See (Meinel & Theobald §7.1.3, §7.1.5).

Constant cases:

  ITE(1, g, h) = g
  ITE(0, g, h) = h
  ITE(f, 1, 0) = f

Also, if f = (xᵢ, 1, 0) and (xᵢ <_π topvar(g) and xᵢ <_π topvar(h)), then:

  ITE(f, g, h) = (xᵢ, g, h)
-/
def iteTryTerminate (bt : BDD × BDD × BDD) : m (Option BDD) :=
  let ⟨f, g, h⟩ := bt
  hmatch f, g, h with
  | .T, _, _ => return some g
  | .F, _, _ => return some h
  | _, .T, .F => return some f
  | .N v hif lof, _, _ =>
    if hif.one? && lof.zero? && f > g && f > h then
      return some (← mkN v g h)
    else
      return none

/--
Canonicalize equivalent ITE triples into standard form.

See (Meinel & Theobald §7.1.5).

Equations:

  ITE(f, f, g) = ITE(f, 1, g)
  ITE(f, g, f) = ITE(f, g, 0)
  ITE(f, 1, g) = ITE(g, 1, f)
  ITE(f, g, 0) = ITE(g, f, 0)

Algorithmically, we choose the side with smaller terms.  When the term sizes are
the same, we choose the triple whose first argument depends on a variable that
occurs earlier in the order.  Also, we get the property that `standardize` never
increases the size of an ITE triple, which is important for `ite`'s termination
proof.

By standardizing ITE triples, we avoid storing unnecessary triples in the
computed table (i.e., the memo table of the `ite` operator).
-/
def standardize (bt : BDD × BDD × BDD) :
    m {res : BDD × BDD × BDD // sizeOf res ≤ sizeOf bt} := do
  match h_eq : bt with
  | (f, g, h) =>
    -- ITE(f, f, h) = f·f + f̄·h = f + f̄·h = ITE(f, 1, h)
    if f =ₕ g then do
      let ⟨t, ht⟩ ← mkT
      return ⟨(f, t, h), by subst h_eq; simp +arith; exact ht g⟩
    -- ITE(f, g, f) = f·g + f̄·f = f·g = ITE(f, g, 0)
    else if f =ₕ h then do
      let ⟨fv, hfv⟩ ← mkF
      return ⟨(f, g, fv), by subst h_eq; simp +arith; exact hfv h⟩
    -- ITE(f, 1, h) = f + h = ITE(h, 1, f),  pick smaller first arg
    else if g.one? && f < h then do
      let ⟨t, ht⟩ ← mkT
      return ⟨(h, t, f), by subst h_eq; simp +arith; exact ht g⟩
    -- ITE(f, g, 0) = f · g = ITE(g, f, 0),  pick smaller first arg
    else if h.zero? && f < g then do
      let ⟨fv, hfv⟩ ← mkF
      return ⟨(g, f, fv), by subst h_eq; simp +arith; exact hfv h⟩
    else
      return ⟨bt, by subst h_eq; omega⟩

/-
Declare memo table for the `ite` operator.  It maps from the ITE triple (thus
having type `BDD × BDD × BDD` to the resulting `BDD`).
-/
declare_memo BDD_ite : BDD × BDD × BDD => BDD

mutual

/--
The ITE operator of BDD.

The ITE operator takes three BDDs and construct a BDD that's equivalent to

  ITE(⟦b₁⟧, ⟦b₂⟧, ⟦b₃⟧) = ⟦b₁⟧·⟦b₂⟧ + ¬⟦b₁⟧·⟦b₃⟧

where the semantics ⟦b⟧ of a BDD `b` is the switching function it represents.

For performance concern, the ITE operator needs to be memoized, and the BDD
literature often refers the memo table as "computed table".  Standardization is
used to prune and canonicalize the memo table keys, which helps maintaining a
canonical computed table.

The logic is splitted into two mutually recursive functions: the core
`iteHelper` that needs to be memoized, and the `ite` entry function that
standardizes the input triple and calls the former.

The termination proof consists of two parts:
- `standardize` does not increase the size of the ITE triple, and
- the actual `ite` algorithm does decrease the size of the ITE triple.

Since we baked the first part into the return value of `standardize`, we can get
it for free.  The second part is achieved by our `ITEEssential` view, which
makes the property structural.  Hence, the termination proof only involves
unfolding definitions and arithmetics (discharged by `omega`).
-/
def ite (bt : BDD × BDD × BDD) [MonadMemoOf BDD_ite m] : m BDD := do
  match ← iteTryTerminate bt with
  | some n => return n
  | none => iteHelper (← standardize bt)
termination_by (sizeOf bt, 1)
decreasing_by
  apply Prod.Lex.right'
  · rename_i std; exact std.property -- `standardize` does not increase the size
  · omega

mdef iteHelper [MonadMemoOf BDD_ite m]
    (bt : memoParam BDD_ite (BDD × BDD × BDD)) : m BDD := do
  let ⟨f, g, h⟩ := bt
  match firstEssential3 f g h with
  -- We should not run into the case where none of `f`, `g`, `h` are nodes,
  -- since `iteTryTerminate` handles constants in the ITE triple.
  | .error () => panic! "no essential var"
  | .ok (.fstE vf hif lof) =>
      let g_co := cofactor vf g
      let h_co := cofactor vf h
      mkN vf (← ite (hif, g_co.1, h_co.1))
             (← ite (lof, g_co.2, h_co.2))
  | .ok (.sndE vg hig log) =>
      let f_co := cofactor vg f
      let h_co := cofactor vg h
      mkN vg (← ite (f_co.1, hig, h_co.1))
             (← ite (f_co.2, log, h_co.2))
  | .ok (.trdE vh hih loh) =>
      let f_co := cofactor vh f
      let g_co := cofactor vh g
      mkN vh (← ite (f_co.1, g_co.1, hih))
             (← ite (f_co.2, g_co.2, loh))
termination_by (sizeOf bt, 0)
decreasing_by
  all_goals unfold cofactor
  repeat' split
  all_goals simp; omega

end

end BDD

end -- @[expose] public section
