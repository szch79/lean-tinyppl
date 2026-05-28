/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public meta import Lean.Elab
public import HashCons.HC.Basic
public meta import HashCons.Macros.Basic

public meta section

open Lean Elab Parser Term Meta

namespace HashCons

register_option hmatch.eqProof : Bool := {
  defValue := true
  descr := "Generate pattern equality proofs in the context."
}

-- `matchAlts` is a parameterized parser, not exposed as a syntax category,
-- so can't use `syntax` to declare this.
@[term_parser]
def hmatchParser : Parser :=
  leading_parser "hmatch " >> optional generalizingParam >> optional motive
    >> sepBy1 matchDiscr ", " >> " with " >> matchAlts

@[term_elab hmatchParser]
def elabHMatch : TermElab := fun stx expectedType? => do
  let optEqProof := (← getOptions).getBool `hmatch.eqProof true
  match stx with
  | `(hmatch $[$gen]? $[$mot]? $discrs,* with $alts) => do
    let mut outerDiscrs : Array (TSyntax ``matchDiscr) := #[]
    let mut outerPats : Array (TSyntax `term) := #[]
    let mut innerDiscrs : Array (TSyntax ``matchDiscr) := #[]

    for discr in discrs.getElems do
      match discr with
      | `(matchDiscr| $[$h :]? $t) =>
        let hasHC ← withoutModifyingState do
          try
            let termExpr ← elabTerm t none
            -- Resolve abbrevs etc. to make sure we are constructing the
            -- correct type name.
            let termType ← whnf (← inferType termExpr)
            let .const typeName _ := termType | return false
            let rawTypeName := typeName ++ _rawTypeName

            if (← getEnv).contains rawTypeName then
              let rawType := Lean.mkConst rawTypeName
              let hcType ← mkAppM ``HC #[termType, rawType]
              match ← trySynthInstance hcType with
              | .some _ => pure true
              | _ => pure false
            else pure false
          catch _ => pure false

        if hasHC then
          let valName  ← mkFreshUserName `hc_val
          let valIdent := mkIdent valName

          let pat ← `(⟨$valIdent, _, _⟩)
          outerPats := outerPats.push pat

          let outerDiscr ←
            if optEqProof then
              `(matchDiscr| _ : $t:term)
            else
              `(matchDiscr| $t:term)
          outerDiscrs := outerDiscrs.push outerDiscr

          let innerDiscr ← `(matchDiscr| $[$h :]? $valIdent)
          innerDiscrs := innerDiscrs.push innerDiscr
        else
          innerDiscrs := innerDiscrs.push discr
      | _ => throwUnsupportedSyntax

    let innerMatch ← `(match $[$gen]? $[$mot]? $[$innerDiscrs],* with $alts)

    if outerDiscrs.isEmpty then
      elabTerm innerMatch expectedType?
    else
      let outerMatch ← `(match $[$outerDiscrs],* with
                         | $[$outerPats],* => $innerMatch)

      elabTerm outerMatch expectedType?
  | _ => throwUnsupportedSyntax

end HashCons

end -- public meta section
