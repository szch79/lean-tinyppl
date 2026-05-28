/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/
module

public import Lean.Meta
import TinyPPL.Compiler

@[expose] public meta section

open Lean Elab Term Meta

/- A la curry typing -/

inductive Ty where
  | bool
  | prob
deriving BEq

structure VarInfo where
  name : Name
  ty : Ty
  fakeVar : Expr

-- To fool Lean's tooltip :)
abbrev Prob := Unit

def Ty.toLeanType : Ty → MetaM Expr
  | .bool => return mkConst ``Bool
  | .prob => return mkConst ``Prob

abbrev TyCtx := List VarInfo
def TyCtx.lookup (ctx : TyCtx) (name : Name) : Option VarInfo :=
  ctx.find? (·.name == name)

/-
  Syntax & elab & type checker
-/

declare_syntax_cat tinyppl

/--
Boolean literal `true`.
-/
syntax "true" : tinyppl

/--
Boolean literal `false`.
-/
syntax "false" : tinyppl

syntax ident : tinyppl

/--
Probabilistic coin flip: `flip p` where `p : Float` is the probability of
`true`. Creates a random variable with weight `p`.
-/
syntax "flip" term : tinyppl

/--
Conditional: `if g then t else e`.
-/
syntax "if" tinyppl "then" tinyppl "else" tinyppl : tinyppl

/--
Let binding: `let x = e₁ in e₂`.
-/
syntax "let" ident "=" tinyppl "in" tinyppl : tinyppl

/--
Observation `observe x in body` runs `body` with `x` set to true.
-/
syntax "observe" ident "in" tinyppl : tinyppl

syntax "(" tinyppl ")" : tinyppl

open TinyPPL in
partial def elabTinyPPL (ctx : TyCtx) (stx : Syntax) : TermElabM (Expr × Ty) := do
  match stx with
  | `(tinyppl| true)  =>
    let e ← mkAppM ``Ex.trueE #[]
    return (e, .bool)

  | `(tinyppl| false) =>
    let e ← mkAppM ``Ex.falseE #[]
    return (e, .bool)

  | `(tinyppl| flip $n:term) =>
    let nExpr ← elabTerm n (some (mkConst ``Float))
    let e ← mkAppM ``Ex.flipE #[nExpr]
    return (e, .prob)

  | `(tinyppl| if $g then $t else $e) => do
    let (g, _) ← elabTinyPPL ctx g
    let (thn, thnTy) ← elabTinyPPL ctx t
    let (els, elsTy) ← elabTinyPPL ctx e
    let resTy := if thnTy == .prob || elsTy == .prob then .prob else .bool
    let e ← mkAppM ``Ex.ifE #[g, thn, els]
    return (e, resTy)

  | `(tinyppl| let $x:ident = $e₁ in $e₂) => do
    let name := x.getId
    let (e₁Expr, e₁Ty) ← elabTinyPPL ctx e₁
    let leanTy ← e₁Ty.toLeanType
    withLocalDecl name .default leanTy fun fakeVar => do
      let _ ← addTermInfo x fakeVar
      let newCtx := ⟨name, e₁Ty, fakeVar⟩ :: ctx
      let (e₂Expr, e₂Ty) ← elabTinyPPL newCtx e₂
      let e ← mkAppM ``Ex.letE #[mkStrLit name.toString, e₁Expr, e₂Expr]
      return (e, e₂Ty)

  | `(tinyppl| observe $x:ident in $body) => do
    let (xStr, _) ← resolveIdent x ctx
    let (bodyExpr, bodyTy) ← elabTinyPPL ctx body
    let e ← mkAppM ``Ex.observeE #[xStr, bodyExpr]
    return (e, bodyTy)

  | `(tinyppl| $x:ident) => do
    let (xStr, xTy) ← resolveIdent x ctx
    let e ← mkAppM ``Ex.varE #[xStr]
    return (e, xTy)

  | `(tinyppl| ($e)) => elabTinyPPL ctx e

  | _ => throwError "unsupported TinyPPL syntax: {stx}"
where resolveIdent (x : TSyntax `ident) (ctx : TyCtx) : TermElabM (Expr × Ty) := do
  let name := x.getId
  match ctx.lookup name with
  | none => throwErrorAt x "unbound variable: {x}"
  | some info =>
    let _ ← addTermInfo x info.fakeVar
    return (mkStrLit name.toString, info.ty)

elab "[ppl|" e:tinyppl "]" : term => do
  let (expr, _) ← elabTinyPPL [] e
  return expr

end -- @[expose] public meta section
