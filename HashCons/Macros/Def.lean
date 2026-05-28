/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public meta import Lean.Elab
public import HashCons.Memo

@[expose] public section

namespace HashCons

@[reducible] def memoParam.{u} (_tag : Type) (α : Sort u) : Sort u := α

end HashCons

end -- @[expose] public section

public meta section

open Lean Elab Parser Command

namespace HashCons

syntax memoArrow := "=>" <|> "↦"

syntax (name := declareMemo)
  "declare_memo" Term.ident ":" term memoArrow term : command

private partial def validateArgTy (ty : TSyntax `term) : CommandElabM Unit := do
  match ty with
  | `($_ → $_) =>
    throwErrorAt ty "memo arg type cannot contain arrow types"
  | `($a × $b) =>
    validateArgTy a
    validateArgTy b
  | `(($inner)) =>
    validateArgTy inner
  | `($f $arg) =>
    validateArgTy f
    validateArgTy arg
  | _ => return ()

elab_rules : command
  | `(declare_memo $name : $argTy $_:memoArrow $retTy) => do
    validateArgTy argTy
    let expanded ← `(
      structure $name
      instance : $(mkIdent ``HashCons.MemoFun) $name $argTy $retTy := ⟨⟩
    )
    elabCommand expanded

/-
Memoized def.
-/

scoped syntax (name := mdef)
  declModifiers "mdef " declId optDeclSig declVal : command

private def memoParamMsg :=
  "mdef expects exactly one parameter with memoParam"

private def tryExtractMemoParam (binder : Syntax) :
    MacroM (Option (TSyntax `ident × TSyntax `term)) := do
  let check (ids : Array (TSyntax `ident)) (ty : TSyntax `term) := do
    match ty with
    | `(memoParam $_) =>
        Macro.throwErrorAt binder s!"malformed memoParam, should be memoParam tag ty"
    | `(memoParam $tag $_) =>
      if ids.size == 1 then
        return some (ids[0]!, tag)
      else if ids.size > 1 then
        Macro.throwErrorAt binder s!"{memoParamMsg}, found multiple"
      else
        return none
    | _ => return none

  let toIdent (stx : TSyntax `binderIdent) :
      MacroM (TSyntax `ident) := do
    match stx with
    | `(Lean.Parser.Term.binderIdent| $id:ident) => return id
    | _ => Macro.throwErrorAt stx "wildcards `_` cannot be used as memoParams."

  match binder with
  | `(bracketedBinder| ($ids* : $ty))
  | `(bracketedBinder| {$ids* : $ty})
  | `(bracketedBinder| ⦃$ids* : $ty⦄) =>
    let ids ← ids.mapM fun id => toIdent ⟨id.raw⟩
    check ids ty
  | _ => return none

private def findMemoParam (id : TSyntax ``declId) (sig : TSyntax ``optDeclSig) :
    MacroM (TSyntax `ident × TSyntax `term) := do
  let `(optDeclSig| $binders* $[: $ty]?) := sig
    | Macro.throwErrorAt id "mdef must define a function"

  let result ← binders.foldlM (init := none) fun acc binder => do
    match ← tryExtractMemoParam binder with
    | none => return acc
    | some found =>
      match acc with
      | none => return (some found)
      | some _ =>
        Macro.throwErrorAt binder s!"{memoParamMsg}, found multiple"

  match result with
  | some r => return r
  | none =>
    Macro.throwErrorAt id s!"{memoParamMsg}, found zero"

private def wrapWithMemo (marg : TSyntax `ident) (tag : TSyntax `term)
    (body : TSyntax ``declVal) : MacroM (TSyntax ``declVal) := do
  if body.raw.getKind != ``Lean.Parser.Command.declValSimple then
    Macro.throwErrorAt body "mdef only supports body defined with :="

  if let #[_, bodyTerm, _, _] := body.raw.getArgs then
    let bodyTermTyped : TSyntax `term := ⟨bodyTerm⟩

    let checkFn : TSyntax `term := ⟨mkIdent ``HashCons.MonadMemoOf.check⟩
    let wrapped ← `(do
      let cached ← ($checkFn $tag $marg)
      match cached with
      | $(mkIdent ``some) hit => return hit
      | $(mkIdent ``none) => do
        let res ← ($bodyTermTyped)
        MonadMemoOf.store $tag $marg res
        return res
    )

    -- Swap out the `bodyTerm` (at index 1) for the memoized version.
    return ⟨body.raw.setArg 1 wrapped.raw⟩
  else
    Macro.throwErrorAt body "unexpected declValSimple structure, likely caused by an unsupported Lean version"

/--
`mdef` must be a macro, otherwise `mutual` block complains that it
is not a decl-like.
-/
scoped macro_rules
  | `($mod:declModifiers mdef $id:declId $sig:optDeclSig $body:declVal) => do
    let (marg, tag) ← findMemoParam id sig
    let newBody ← wrapWithMemo marg tag body
    `($mod:declModifiers def $id:declId $sig:optDeclSig $newBody)

end HashCons

end -- public meta section
