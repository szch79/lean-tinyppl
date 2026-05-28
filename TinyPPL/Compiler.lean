/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/
module

public import BDD
public import Std.Data.HashMap

@[expose] public section

open HashCons
open BDD
open Std

namespace TinyPPL

private instance bddInst : Inhabited BDD where
  default := ⟨.T, 0, 0⟩

inductive Ex where
  | varE   : String → Ex
  | flipE  : Float → Ex
  | ifE    : Ex → Ex → Ex → Ex
  | letE   : String → Ex → Ex → Ex
  | trueE  : Ex
  | falseE : Ex
  | observeE : String → Ex → Ex

namespace Ex

def toString : Ex → String
  | varE x => x
  | flipE p => s!"flip {p}"
  | ifE g t e => s!"if {toString g} then {toString t} else {toString e}"
  | letE x e₁ e₂ => s!"let {x} = {toString e₁} in {toString e₂}"
  | trueE => "true"
  | falseE => "false"
  | observeE x body => s!"observe {x} in {toString body}"

instance : ToString Ex where
  toString := toString

end Ex

abbrev CompState := BDD × Array Float -- evidence × weights
abbrev CompM :=
  StateT CompState $
    MemoT BDD_ite $
      MaxShared BDD

def CompM.run {α : Type}
    (compiler : CompM α) (s : CompState) : MaxShared BDD (α × CompState) :=
  MemoT.run' $ StateT.run compiler s

abbrev Env := HashMap String BDD

def Ex.comp (env : Env) (e : Ex) : CompM BDD := do
  match e with
  | varE x => return env[x]!
  | flipE p =>
    let (ev, weights) ← get
    let v : BDDVar := ⟨weights.size⟩
    set (ev, weights.push p)
    mkN v (← mkT) (← mkF)
  | trueE => mkT
  | falseE => mkF
  | letE x e₁ e₂ =>
    let v ← comp env e₁
    comp (env.insert x v) e₂
  | ifE e₁ e₂ e₃ =>
    let g ← comp env e₁
    let thn ← comp env e₂
    let els ← comp env e₃
    ite (g, thn, els)
  | observeE x e =>
    let (ev, weights) ← get
    let obs := env[x]!
    set ((← ite (obs, ev, (← mkF))), weights)
    comp env e

def Ex.compInfer (e : Ex) : MaxShared BDD (BDD × BDD × Array Float) := do
  let (query, (evidence, weights)) ← CompM.run (s := (← mkT, #[])) do
    let body ← comp ∅ e
    let (evidence, _) ← get
    return ← ite (body, evidence, (← mkF))
  return (query, evidence, weights)

def Ex.query' (e : Ex) : MaxShared BDD BDD := do
  return (← e.compInfer).1

def Ex.queryBDD (e : Ex) : BDD := MaxShared.run' e.query'

def makeWeightAsg (weights : Array Float) : BDDVarAsg Float :=
  fun x => match weights[x]? with
    | some v => v
    | none => panic! "invalid BDD weights"

/-! ## Probabilistic inference -/

abbrev InferM := MemoM BDD_wmc

def InferM.run' {α : Type} (inf : InferM α) : α :=
  MemoT.run' (tag := BDD_wmc) inf

def Ex.infer (e : Ex) : InferM Float := do
  let (query, evidence, weights) := MaxShared.run' e.compInfer
  let pQE ← query.wmcM $ makeWeightAsg weights
  let pE ← evidence.wmcM $ makeWeightAsg weights
  return pQE / pE

def Ex.infer' (e : Ex) : Float :=
  e.infer.run'

end TinyPPL

end -- @[expose] public section
