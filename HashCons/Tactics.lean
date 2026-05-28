/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public meta import Lean.Elab
public import HashCons.LawfulRealizable

public meta section

namespace HashCons

open Lean Elab Tactic Meta

/-- Build a single `rcases` pattern element: `rfl` for Eq, `_hc_rN` for others. -/
private def mkOnePat (ty : Expr) (idx : Nat) : TacticM (TSyntax `rcasesPat) :=
  if ty.isAppOfArity ``Eq 3 then
    `(rcasesPat| rfl)
  else
    `(rcasesPat| $(mkIdent (.mkSimple s!"_hc_r{idx}")):ident)

/-- Build an `rcases` pattern for a right-associated `And` chain.
    Uses `rfl` for `Eq` components and `_hc_rN` for others. -/
private partial def buildConjPat (ty : Expr) (idx : Nat) :
    TacticM (Array (TSyntax `rcasesPat)) := do
  if ty.isAppOf ``And then
    let left := ty.appFn!.appArg!
    let rest := ty.appArg!
    let leftPat ← mkOnePat left idx
    let restPats ← buildConjPat rest (if left.isAppOfArity ``Eq 3 then idx else idx + 1)
    return #[leftPat] ++ restPats
  else
    return #[← mkOnePat ty idx]

private def hcCasesCore (H : TSyntax `ident) (hval? : Option (TSyntax `ident)) :
    TacticM Unit := do
  withMainContext do
    -- Step 1: Extract the spec variable `b` from H's type (last argument)
    let hExpr ← elabTerm H none
    let hType ← inferType hExpr
    let b := hType.appArg!
    unless b.isFVar do
      throwError "hc_cases: expected the spec value to be a free variable"
    let bName ← b.fvarId!.getUserName

    -- Step 2: have _hc_inv := LawfulRealizable.inv H
    let invId := mkIdent `_hc_inv
    evalTactic (← `(tactic| have $invId := LawfulRealizable.inv $H))

    -- Step 3: Rewrite with value equation if provided (using conv to avoid
    -- location syntax issues)
    if let some hval := hval? then
      evalTactic (← `(tactic| conv at $invId:ident => rw [$hval:ident]))

    -- Step 4: Case-split on b, reduce _hc_inv, handle each branch
    evalTactic (← `(tactic| cases $(mkIdent bName):ident))

    -- Reduce _hc_inv's type at full transparency in each branch.
    -- At TransparencyMode.all, whnf expands:
    --   LawfulRealizable.liftRel (projection) → concrete LiftRel
    --   LiftRel match on known constructors → True / False / conjunction
    let goals6 ← getGoals
    let mut afterReduce : Array MVarId := #[]
    for g in goals6 do
      setGoals [g]
      let g' ← withMainContext do
        let lctx ← getLCtx
        let some decl := lctx.findFromUserName? `_hc_inv
          | throwError "hc_cases: _hc_inv not found after cases"
        let reduced ← withTransparency .all <| whnf decl.type
        withTransparency .all <| g.changeLocalDecl decl.fvarId reduced
      afterReduce := afterReduce.push g'
    setGoals afterReduce.toList
    -- Close branches where _hc_inv became False
    evalTactic (← `(tactic| all_goals try contradiction))

    -- Handle each surviving branch
    let goals ← getGoals
    let mut remaining : Array MVarId := #[]
    for g in goals do
      setGoals [g]
      withMainContext do
        let lctx ← getLCtx
        match lctx.findFromUserName? `_hc_inv with
        | none => pure ()
        | some decl =>
          let invType := decl.type
          if invType.isConstOf ``True then
            -- Nullary: clear trivial hypothesis
            evalTactic (← `(tactic| clear $invId))
          else if invType.isAppOf ``And then
            -- Non-nullary: destructure conjunction.
            -- Use `rfl` for Eq components (auto-substitutes non-recursive args)
            -- and fresh accessible names for realizability components.
            let pats ← buildConjPat invType 0
            evalTactic (← `(tactic| obtain ⟨$[$pats],*⟩ := $invId))
            -- Substitute any equalities that `rfl` patterns didn't auto-subst
            try evalTactic (← `(tactic| subst_vars)) catch _ => pure ()
          else if invType.isAppOfArity ``Eq 3 then
            -- Single equality: substitute
            try evalTactic (← `(tactic| subst $invId)) catch _ => pure ()
          else
            -- Single non-equality (just rename to accessible name)
            let name := mkIdent (.mkSimple "_hc_r0")
            evalTactic (← `(tactic| have $name := $invId))
            evalTactic (← `(tactic| clear $invId))
      remaining := remaining ++ (← getGoals).toArray
    setGoals remaining.toList

/--
Case analysis on a realizability hypothesis via the `LiftRel` congruence.

`hc_cases` is the relational analogue of `cases`: given `H : h ⊩[s] b` where
`HC.val h` is known to be a specific constructor (typically from an `hmatch`
branch), it determines `b`'s constructor and introduces child realizability
proofs.

Internally, `hc_cases` applies `LawfulRealizable.inv` to obtain
`LiftRel (⊩[s]) (HC.val h) b`, then case-splits on `b` and reduces the
`LiftRel` match. Cross-constructor branches (where `LiftRel` reduces to
`False`) are closed automatically. In surviving branches:

- **Nullary constructors**: `b` is substituted to the matching spec constructor.
  No new hypotheses.
- **Non-nullary constructors**: `b` is substituted to the matching spec
  constructor applied to fresh spec variables, non-recursive arg equalities
  are substituted, and child realizability proofs are introduced as
  `_hc_r0`, `_hc_r1`, etc.
-/
scoped syntax "hc_cases " ident : tactic
/--
Variant of `hc_cases` with an explicit value equation.

`hc_cases H using hval` rewrites with the value equation `hval` before
case-splitting. Use this outside `hmatch` branches where the value equation
is not definitionally available.
-/
scoped syntax "hc_cases " ident " using " ident : tactic

scoped elab_rules : tactic
  | `(tactic| hc_cases $H:ident) => hcCasesCore H none
  | `(tactic| hc_cases $H:ident using $hval:ident) => hcCasesCore H (some hval)

end HashCons

end -- public meta section
