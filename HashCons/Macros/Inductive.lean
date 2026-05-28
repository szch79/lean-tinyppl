/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public meta import Lean.Elab
public import HashCons.HC.Basic
public meta import HashCons.Macros.Basic

public meta section

open Lean Elab Parser Term Command

namespace HashCons

scoped syntax (name := hinductive)
  "hinductive " declId optDeclSig ("where" <|> ":=")? (ctor)* : command

private partial def replaceReturnType
    (ty : TSyntax `term) (old new : Ident) : CommandElabM (TSyntax `term) := do
  match ty with
  | `($lhs → $rhs) =>
    let rhs' ← replaceReturnType rhs old new
    `($lhs → $rhs')
  | `($i:ident) =>
    if i.getId == old.getId then pure new else pure ty
  | _ => pure ty

scoped elab_rules : command
  | `(hinductive $hcDeclId:declId $sig:optDeclSig $[$_kw]? $ctors*) => do
    let `(declId| $hcId:ident) := hcDeclId
      | throwErrorAt hcDeclId "expected Type 1 declaration"
    let rawId := mkIdent $ (hcId.getId) ++ _rawTypeName

    let `(optDeclSig| $binders* $[: $ty]?) := sig | unreachable!
    if not binders.isEmpty then
      throwErrorAt sig "hash-consing data structures cannot be indexed."

    let ctors' ← ctors.mapM fun (ctor : TSyntax ``ctor) => do
      match ctor with
      | `(ctor| | $_:declModifiers $_:ident $sig:optDeclSig) =>
        match sig with
        | `(optDeclSig| $[$params:bracketedBinder]* : $ty) =>
            let ty' ← replaceReturnType ty hcId rawId
            let sig' ← `(optDeclSig| $[$params]* : $ty')
            pure ⟨ctor.raw.setArg 4 sig'.raw⟩
        | _ => pure ctor
      | _ => pure ctor

    let expanded ← `(
      mutual

      inductive $rawId $sig where
        $[$ctors']*
      deriving DecidableEq, Hashable

      structure $hcDeclId where
        $(mkIdent `val):ident : $rawId
        $(mkIdent `id):ident : $(mkIdent ``Nat)
        $(mkIdent `hkey):ident : $(mkIdent ``UInt64)
      deriving DecidableEq

      end

      instance : BEq $hcId where beq x y := decide (Eq x y)
      instance : BEq $rawId where beq x y := decide (Eq x y)

      instance : LawfulBEq $hcId where
        eq_of_beq := of_decide_eq_true
        rfl := decide_eq_true rfl

      -- NOTE: Lean has a default `LawfulHashable` instance for all types with
      -- `LawfulBEq`.
      instance : LawfulBEq $rawId where
        eq_of_beq := of_decide_eq_true
        rfl := decide_eq_true rfl

      instance : $(mkIdent ``HC) $hcId $rawId :=
        ⟨$(mkIdent $ hcId.getId ++ `val),
         $(mkIdent $ hcId.getId ++ `id),
         $(mkIdent $ hcId.getId ++ `hkey),
         $(mkIdent $ hcId.getId ++ `mk),
         by simp, by simp, by simp, fun h => by cases h; rfl⟩)
    elabCommand expanded

end HashCons

end -- public meta section
