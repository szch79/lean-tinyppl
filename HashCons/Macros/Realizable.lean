/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public meta import Lean.Elab
public import HashCons.HC.Basic
public import HashCons.HC.HcEq
public import HashCons.Realizable
public import HashCons.LawfulRealizable
public meta import HashCons.Macros.Basic

public meta section

open Lean Elab Term Command Meta
open Lean.Parser.Command (ctor optDeclSig)
open Lean.Parser.Term (matchAltExpr matchAlt)
open HashCons
open Std.Do

namespace HashCons

/-! # Constructor analysis -/

/--
Information about a single explicit argument of a constructor.
-/
structure ArgInfo where
  name : Name
  stx : TSyntax `term   -- the type as syntax
  isRecursive : Bool     -- true iff the type is the raw inductive type
deriving Inhabited

/--
Information about a constructor of `_hcInd`.
-/
structure CtorInfo where
  name : Name            -- full name, e.g. `BDD._hcInd.N`
  shortName : Name       -- e.g. `N`
  args : Array ArgInfo   -- explicit arguments only
deriving Inhabited

/--
Extract constructor information from the `_hcInd` inductive.
`hcName` is the wrapper type name (e.g. `BDD`).
-/
def getCtorInfos (hcName : Name) : CommandElabM (Array CtorInfo) := do
  let rawName := hcName ++ _rawTypeName
  let env ← getEnv
  let some (.inductInfo indVal) := env.find? rawName
    | throwError "'{rawName}' not found in environment"
  indVal.ctors.toArray.mapM fun ctorName => do
    let some (.ctorInfo ci) := env.find? ctorName
      | throwError "constructor '{ctorName}' not found"
    let shortName := ctorName.getString!
    let args ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
      let mut result := #[]
      let mut idx := 0
      for x in xs do
        let ld ← x.fvarId!.getDecl
        if ld.binderInfo == .default then
          let ty ← instantiateMVars ld.type
          let isRec := ty.isConstOf hcName
          let stx ← PrettyPrinter.delab ty
          -- Use indexed names to avoid collisions from hygienic names
          let argName := Name.mkSimple s!"a{idx}"
          idx := idx + 1
          result := result.push { name := argName, stx, isRecursive := isRec }
      return result
    return { name := ctorName, shortName := shortName.toName, args }

def CtorInfo.recArgs (ci : CtorInfo) : Array ArgInfo :=
  ci.args.filter (·.isRecursive)

def CtorInfo.isNullary (ci : CtorInfo) : Bool :=
  ci.args.isEmpty

/-! # Helpers -/

private def mkConj (terms : Array (TSyntax `term)) : CommandElabM (TSyntax `term) := do
  if terms.isEmpty then `(True)
  else if terms.size == 1 then pure terms[0]!
  else
    let mut result := terms[terms.size - 1]!
    for i in List.range (terms.size - 1) |>.reverse do
      result ← `($(terms[i]!) ∧ $result)
    pure result

/-! # Item generators -/

/-! ## Item 1: Spec type -/

def mkSpecType (specId : Ident) (ctors : Array CtorInfo) :
    CommandElabM Syntax := do
  let specCtors ← ctors.mapM fun ci => do
    if ci.isNullary then
      `(ctor| | $(mkIdent ci.shortName):ident : $specId)
    else
      let argTypes ← ci.args.mapM fun ai => do
        if ai.isRecursive then `($specId) else pure ai.stx
      let mut ty : TSyntax `term ← `($specId)
      for argTy in argTypes.reverse do
        ty ← `($argTy → $ty)
      `(ctor| | $(mkIdent ci.shortName):ident : $ty)
  `(inductive $specId where $[$specCtors]* deriving DecidableEq)

/-! ## Item 3: LiftRel -/

def mkLiftRel (hcId specId rawId : Ident) (ctors : Array CtorInfo) :
    CommandElabM Syntax := do
  let mut alts : Array (TSyntax ``matchAlt) := #[]

  for ci in ctors do
    let ctor := mkCIdent ci.name
    if ci.isNullary then
      let specCtor := mkCIdent (specId.getId ++ ci.shortName)
      let patterns : Array (TSyntax `term) := #[ctor, specCtor]
      alts := alts.push (← `(matchAltExpr| | $[$patterns:term],* => True))
    else
      let mut rawPats : Array (TSyntax `term) := #[]
      let mut specPats : Array (TSyntax `term) := #[]
      let mut conjuncts : Array (TSyntax `term) := #[]

      for hi : i in [:ci.args.size] do
        let ai := ci.args[i]
        let rn := mkIdent s!"r{i}".toName
        let sn := mkIdent s!"s{i}".toName
        rawPats := rawPats.push rn
        specPats := specPats.push sn
        if ai.isRecursive then
          conjuncts := conjuncts.push (← `(R $rn $sn))
        else
          conjuncts := conjuncts.push (← `($rn = $sn))

      let body ← mkConj conjuncts
      let rawPat ← `($ctor $rawPats*)
      let specPat ← `($(mkCIdent (specId.getId ++ ci.shortName)) $specPats*)
      let patterns : Array (TSyntax `term) := #[rawPat, specPat]
      alts := alts.push (← `(matchAltExpr| | $[$patterns:term],* => $body))

  -- Wildcard arm
  let wcPatterns : Array (TSyntax `term) := #[← `(_), ← `(_)]
  alts := alts.push (← `(matchAltExpr| | $[$wcPatterns:term],* => False))

  let matchBody ← `(match t, b with $alts:matchAlt*)
  let liftRelId := mkIdent `LiftRel
  `(def $liftRelId (R : $hcId → $specId → Prop)
        (t : $rawId) (b : $specId) : Prop := $matchBody)

/-! ## Item 4: HCRealize -/

def mkHCRealize (hcId specId rawId : Ident) (ctors : Array CtorInfo) :
    CommandElabM Syntax := do
  let hcRealizeId := mkIdent `HCRealize

  let sId := mkIdent `s

  let indCtors ← ctors.mapM fun ci => do
    let ctorId := mkIdent ci.shortName
    let hId := mkIdent `h

    if ci.isNullary then
      let ctorCId := mkCIdent ci.name
      let specCId := mkCIdent (specId.getId ++ ci.shortName)
      let valEq ← `(HC.val $hId = $ctorCId)
      let conclusion ← `($hcRealizeId $sId $hId $specCId)
      let mut fullType := conclusion
      fullType ← `($valEq → $fullType)
      fullType ← `(HCState.validate $sId $hId → $fullType)
      fullType ← `(($hId : $hcId) → $fullType)
      `(ctor| | $ctorId:ident : $fullType)
    else
      -- Build val args, spec args, rec hyps
      let mut valArgs : Array (TSyntax `term) := #[]
      let mut specArgs : Array (TSyntax `term) := #[]
      let mut recHyps : Array (TSyntax `term) := #[]

      for ai in ci.args do
        if ai.isRecursive then
          let hcA := mkIdent ai.name
          let spA := mkIdent (Name.mkSimple s!"b_{ai.name}")
          valArgs := valArgs.push hcA
          specArgs := specArgs.push spA
          recHyps := recHyps.push (← `($hcRealizeId $sId $hcA $spA))
        else
          let aId := mkIdent ai.name
          valArgs := valArgs.push aId
          specArgs := specArgs.push aId

      let ctorCId := mkCIdent ci.name
      let specCId := mkCIdent (specId.getId ++ ci.shortName)
      let valPat ← `($ctorCId $valArgs*)
      let specPat ← `($specCId $specArgs*)
      let valEq ← `(HC.val $hId = $valPat)
      let conclusion ← `($hcRealizeId $sId $hId $specPat)

      -- Fold everything into return type as Pi types
      let mut fullType := conclusion
      for rh in recHyps.reverse do
        fullType ← `($rh → $fullType)
      fullType ← `($valEq → $fullType)
      fullType ← `(HCState.validate $sId $hId → $fullType)
      -- Add binder args in reverse
      for ai in ci.args.reverse do
        if ai.isRecursive then
          let spA := mkIdent (Name.mkSimple s!"b_{ai.name}")
          fullType ← `(($spA : $specId) → $fullType)
          let hcA := mkIdent ai.name
          fullType ← `(($hcA : $hcId) → $fullType)
        else
          let aId := mkIdent ai.name
          fullType ← `(($aId : $(ai.stx)) → $fullType)
      -- Add h binder
      fullType ← `(($hId : $hcId) → $fullType)
      `(ctor| | $ctorId:ident : $fullType)

  let sig ← `(optDeclSig| {σ : Type} {dom : σ → $rawId → Prop}
      [MapLike σ $rawId $hcId dom] ($sId : HCState σ) : $hcId → $specId → Prop)
  `(inductive $hcRealizeId $sig where $[$indCtors]*)

/-! ## Instances -/

/--
Access the i-th component of a right-associated conjunction `A ∧ B ∧ C ∧ ...`
via `And.left`/`And.right` projections.
-/
private def mkConjAccess (base : TSyntax `term) (i n : Nat) :
    CommandElabM (TSyntax `term) := do
  if n == 1 then return base
  let mut t := base
  for _ in [:i] do
    t ← `(And.right $t)
  if i < n - 1 then
    t ← `(And.left $t)
  return t

/--
Build per-arity tactic alternatives for `LiftRel.mono`.
Each alternative handles a non-nullary constructor by accessing the
`LiftRel` conjunction components and rebuilding with `Realizable.mono`
on recursive args.
-/
private def mkLiftRelMonoAlts (ctors : Array CtorInfo) :
    CommandElabM (Array (TSyntax `tactic)) := do
  let mut alts : Array (TSyntax `tactic) := #[]
  let mut seenArities : Array Nat := #[]
  for ci in ctors do
    if !ci.isNullary then
      let nArgs := ci.args.size
      if !seenArities.contains nArgs then
        seenArities := seenArities.push nArgs
        let hrel ← `(hrel)
        let mut resultArgs : Array (TSyntax `term) := #[]
        for hi : i in [:nArgs] do
          let accessor ← mkConjAccess hrel i nArgs
          if ci.args[i].isRecursive then
            resultArgs := resultArgs.push (← `(Realizable.mono hle $accessor))
          else
            resultArgs := resultArgs.push accessor
        if nArgs == 1 then
          alts := alts.push (← `(tactic| exact $(resultArgs[0]!)))
        else
          let tuple ← `(⟨$resultArgs,*⟩)
          alts := alts.push (← `(tactic| exact $tuple))
  return alts

/--
Build per-arity tactic alternatives for `LiftRel.recNorm`.
For each non-nullary constructor with recursive args, extract validity
from each recursive hypothesis and use `val_correct`/`keys_normalized`.
-/
private def mkLiftRelRecNormAlts (ctors : Array CtorInfo) :
    CommandElabM (Array (TSyntax `tactic)) := do
  let mut alts : Array (TSyntax `tactic) := #[]
  let mut seenArities : Array Nat := #[]
  for ci in ctors do
    if !ci.isNullary then
      let nArgs := ci.args.size
      if !seenArities.contains nArgs then
        seenArities := seenArities.push nArgs
        let nRec := ci.recArgs.size
        if nRec == 0 then
          alts := alts.push (← `(tactic| trivial))
        else
          -- Build one proof per recursive arg, using a local valid' helper
          -- to avoid circular reference to LawfulRealizable.valid
          let hrel ← `(hrel)
          let mut proofArgs : Array (TSyntax `term) := #[]
          for hi : i in [:nArgs] do
            if ci.args[i].isRecursive then
              let accessor ← mkConjAccess hrel i nArgs
              proofArgs := proofArgs.push (← `(by {
                have ⟨v, hk⟩ := valid' $accessor
                rw [hwf.val_correct hk]; exact hwf.keys_normalized v _ hk
              }))
          if proofArgs.size == 1 then
            alts := alts.push (← `(tactic| exact $(proofArgs[0]!)))
          else
            let tuple ← `(⟨$proofArgs,*⟩)
            alts := alts.push (← `(tactic| exact $tuple))
  return alts

/--
Build the `inv` tactic alternatives for each constructor arity.
Each alternative is tried via `first | alt₁ | alt₂ | ...`.
-/
private def mkInvAlts (ctors : Array CtorInfo) (liftRelRef : Ident) :
    CommandElabM (Array (TSyntax `tactic)) := do
  -- Collect distinct constructor shapes
  let mut alts : Array (TSyntax `tactic) := #[]
  -- Nullary alternative: simp closes the goal (reduces to True)
  if ctors.any CtorInfo.isNullary then
    alts := alts.push (← `(tactic| (simp_all [$liftRelRef:ident]; done)))
  -- Non-nullary alternatives: build exact tuple per distinct arg pattern
  let mut seenArities : Array Nat := #[]
  for ci in ctors do
    if !ci.isNullary then
      let nArgs := ci.args.size
      if !seenArities.contains nArgs then
        seenArities := seenArities.push nArgs
        -- Build tuple: ⟨trivial/by assumption, ...⟩ per arg
        let mut tupleArgs : Array (TSyntax `term) := #[]
        for ai in ci.args do
          if ai.isRecursive then
            tupleArgs := tupleArgs.push (← `(by assumption))
          else
            tupleArgs := tupleArgs.push (← `(trivial))
        if tupleArgs.size == 1 then
          alts := alts.push (← `(tactic| (simp only [$liftRelRef:ident, *]; exact $(tupleArgs[0]!))))
        else
          let tuple ← `(⟨$tupleArgs,*⟩)
          alts := alts.push (← `(tactic| (simp only [$liftRelRef:ident, *]; exact $tuple)))
  return alts

/--
Generate `Realizable` and `LawfulRealizable` instances, plus
standalone `LiftRel.mono` and `LiftRel.recNorm` theorems.
-/
def mkInstances (hcId specId rawId : Ident) (ctors : Array CtorInfo) :
    CommandElabM (Array Syntax) := do
  let hcRealizeRef := mkCIdent `HCRealize
  let liftRelRef := mkCIdent `LiftRel

  -- Build tactic alternatives for various fields
  let invAlts ← mkInvAlts ctors (⟨liftRelRef.raw⟩ : Ident)
  let mut monoAlts ← mkLiftRelMonoAlts ctors
  -- Prepend fallback alternatives for mismatch (False.elim) and nullary (trivial)
  monoAlts := #[← `(tactic| exact hrel.elim), ← `(tactic| trivial)] ++ monoAlts
  let mut recNormAlts ← mkLiftRelRecNormAlts ctors
  recNormAlts := #[← `(tactic| exact hrel.elim)] ++ recNormAlts

  let mut cmds : Array Syntax := #[]

  -- Command 1: Realizable instance with inline mono proof
  cmds := cmds.push (← `(
    @[reducible] instance
        {σ : Type} {dom : σ → $rawId → Prop} [MapLike σ $rawId $hcId dom] :
        Realizable $hcId $specId (HCState σ) where
      rel s h b := $hcRealizeRef s h b
      mono := by
        intro _ _ hle _ _ H
        induction H <;> {
          constructor
          next => apply validate_mono <;> assumption
          all_goals assumption
        }
  ))

  -- Command 2: LawfulRealizable instance (5 fields, no mono/recNorm)
  cmds := cmds.push (← `(
    @[reducible] instance
        {σ : Type} {dom : σ → $rawId → Prop} [MapLike σ $rawId $hcId dom] :
        LawfulRealizable $hcId $specId σ where
      valid H := by cases H <;> assumption
      modest := by
        intro _ _ _ b' H1 H2
        induction H1 generalizing b' <;>
          (cases H2 <;> simp_all <;>
            (constructor <;> (apply_assumption <;> assumption)))
      partitioned := by
        intro s hwf h h' _ H H'
        induction H generalizing h' <;> {
          cases H' <;> (first | (simp_all; done) | skip)
          all_goals {
            apply MonadHCOf.val_eq_imp_eq hwf <;> first
              | assumption
              | (simp_all <;>
                  (constructor <;> (apply_assumption <;> assumption)))
          }
        }
      liftRel := $liftRelRef
      inv H := by cases H <;> first $[| $invAlts:tactic]*
  ))

  -- Command 3: Standalone LiftRel.mono theorem
  -- (Avoids class projection opacity when users call it directly)
  let monoId := mkIdent `LiftRel.mono
  cmds := cmds.push (← `(
    theorem $monoId
        {σ : Type} {dom : σ → $rawId → Prop} [MapLike σ $rawId $hcId dom]
        {s s' : HCState σ} (hle : s ≤ s') {v : $rawId} {b : $specId}
        (hrel : $liftRelRef (Realizable.rel s) v b) :
        $liftRelRef (Realizable.rel s') v b := by
      cases v <;> cases b <;>
        simp only [$liftRelRef:ident] at hrel ⊢ <;>
        first $[| $monoAlts:tactic]*
  ))

  -- Command 4: Standalone LiftRel.recNorm theorem
  let recNormId := mkIdent `LiftRel.recNorm
  cmds := cmds.push (← `(
    theorem $recNormId
        {σ : Type} {dom : σ → $rawId → Prop} [MapLike σ $rawId $hcId dom]
        {s : HCState σ} (hwf : s.wf) {v : $rawId} {b : $specId}
        (hrel : $liftRelRef (Realizable.rel s) v b) :
        LawfulHashConsable.recNorm v := by
      suffices valid' : ∀ {h b}, $hcRealizeRef s h b → s.validate h by
        cases v <;> (first | trivial | skip) <;>
          (cases b <;>
            simp only [$liftRelRef:ident] at hrel <;>
            first $[| $recNormAlts:tactic]*)
      intro h b H; cases H <;> assumption
  ))

  return cmds

/-! ## Phase B: hashcons helpers -/

/--
Build the common prefix of ∀ binders for hashcons helper theorems:
`∀ {σ} {dom} [MapLike] {eqv} [LawfulMapLike] [HashConsRealizable] {m} [Monad] {ps} [WPMonad], _`
-/
private def wrapCommonBinders (hcId specId rawId : Ident)
    (σId mId psId instHcrId : Ident) (hcrRef : Ident) (body : TSyntax `term) :
    CommandElabM (TSyntax `term) := do
  let domId := mkIdent `dom
  let eqvId := mkIdent `eqv
  let mut ty := body
  ty ← `(∀ {$psId : PostShape} [WPMonad $mId $psId], $ty)
  ty ← `(∀ {$mId : Type → Type} [Monad $mId], $ty)
  ty ← `(∀ [$instHcrId : $hcrRef $hcId $specId $σId], $ty)
  ty ← `(∀ {$eqvId : $rawId → $rawId → Bool} [LawfulMapLike $σId $eqvId], $ty)
  ty ← `(∀ {$domId : $σId → $rawId → Prop} [MapLike $σId $rawId $hcId $domId], $ty)
  ty ← `(∀ {$σId : Type}, $ty)
  return ty

/--
Generate `liftRel_eq` simp theorem and per-constructor `hashcons_CtorName`
helpers that wrap the library `hashcons_realize`/`hashcons_after_ihs`.
Uses `theorem name : ∀ ..., ... := proof` form to avoid binder antiquotation
issues in command quotations.
-/
private def mkHashConsHelpers (hcId specId rawId : Ident) (ctors : Array CtorInfo) :
    CommandElabM (Array Syntax) := do
  let liftRelRef := mkCIdent `LiftRel
  let liftRelEqId := mkIdent `liftRel_eq
  let liftRelEqRef := mkCIdent `liftRel_eq
  let liftRelRecNormRef := mkCIdent `LiftRel.recNorm
  let liftRelMonoRef := mkCIdent `LiftRel.mono
  let hcrRef := mkCIdent `HashCons.HashConsRealizable
  let mut cmds : Array Syntax := #[]

  -- Shared names (mkIdent for cross-quotation hygiene)
  let σId := mkIdent `σ
  let mId := mkIdent `m
  let psId := mkIdent `ps
  let s0Id := mkIdent `s₀
  let sMidId := mkIdent `s_mid
  let hleId := mkIdent `hle
  let hleSId := mkIdent `hle_s
  let rLastId := mkIdent `R_last
  let sId := mkIdent `s
  let instHcrId := mkIdent `inst_hcr

  -- 1. liftRel_eq simp theorem
  -- Use ∀-form to avoid binder antiquotation in command quotation
  let liftRelEqType ← do
    let domId := mkIdent `dom
    let mut ty ← `(
      (inferInstance : LawfulRealizable $hcId $specId $σId).liftRel = $liftRelRef)
    ty ← `(∀ {$domId : $σId → $rawId → Prop} [MapLike $σId $rawId $hcId $domId], $ty)
    ty ← `(∀ {$σId : Type}, $ty)
    pure ty
  cmds := cmds.push (← `(
    @[simp] theorem $liftRelEqId : $liftRelEqType := by intros; rfl
  ))

  -- 2. Per-constructor hashcons helpers
  for ci in ctors do
    let recArgs := ci.recArgs
    let nRec := recArgs.size
    if nRec == 0 then continue

    let rawCtor := mkCIdent ci.name
    let specCtor := mkCIdent (specId.getId ++ ci.shortName)
    let thmId := mkIdent (Name.mkSimple s!"hashcons_{ci.shortName}")

    -- Find index of the last recursive arg
    let mut lastRecArgIdx : Nat := 0
    for hi : i in [:ci.args.size] do
      if ci.args[i].isRecursive then
        lastRecArgIdx := i

    -- Build per-arg components
    let mut rawCtorArgs : Array (TSyntax `term) := #[]
    let mut specCtorArgs : Array (TSyntax `term) := #[]
    let mut relTupleArgs : Array (TSyntax `term) := #[]
    -- For k ≥ 2: explicit arrows and lambda names for non-last recursive args
    let mut explicitArrows : Array (TSyntax `term) := #[]
    let mut lambdaNames : Array Ident := #[]
    -- Per-arg ∀ binders (implicit)
    let mut perArgBinderBuilders : Array (TSyntax `term → CommandElabM (TSyntax `term)) := #[]

    for hi : i in [:ci.args.size] do
      let ai := ci.args[i]
      let aId := mkIdent ai.name
      if ai.isRecursive then
        let bId := mkIdent (Name.mkSimple s!"b_{ai.name}")
        -- Capture for closure
        let aId' := aId; let bId' := bId
        perArgBinderBuilders := perArgBinderBuilders.push
          (fun body => do `(∀ {$aId' : $hcId} {$bId' : $specId}, $body))
        rawCtorArgs := rawCtorArgs.push aId
        specCtorArgs := specCtorArgs.push bId
        if i == lastRecArgIdx then
          relTupleArgs := relTupleArgs.push rLastId
        else
          let rId := mkIdent (Name.mkSimple s!"R_{ai.name}")
          explicitArrows := explicitArrows.push
            (← `(Realizable.rel $sMidId $aId $bId))
          lambdaNames := lambdaNames.push rId
          relTupleArgs := relTupleArgs.push
            (← `(Realizable.mono $hleSId $rId))
      else
        let stx := ai.stx; let aId' := aId
        perArgBinderBuilders := perArgBinderBuilders.push
          (fun body => do `(∀ {$aId' : $stx}, $body))
        rawCtorArgs := rawCtorArgs.push aId
        specCtorArgs := specCtorArgs.push aId
        relTupleArgs := relTupleArgs.push (← `(rfl))

    let rawCtorApp ← `($rawCtor $rawCtorArgs*)
    let specCtorApp ← `($specCtor $specCtorArgs*)
    let relTuple ← if relTupleArgs.size == 1 then
      pure relTupleArgs[0]!
    else
      `(⟨$relTupleArgs,*⟩)

    let lastRawId := mkIdent ci.args[lastRecArgIdx]!.name
    let lastSpecId := mkIdent (Name.mkSimple s!"b_{ci.args[lastRecArgIdx]!.name}")

    if nRec == 1 then
      -- Single recursive arg: wrap hashcons_after_ihs with s_mid := s₀
      -- Build conclusion
      let mut thmType ← `(
        ⦃ fun $sId => ⌜HCState.wf $sId ∧ $s0Id ≤ $sId ∧
            Realizable.rel $sId $lastRawId $lastSpecId⌝ ⦄
        (hashcons $rawCtorApp : HashConsT $hcId $σId $mId _)
        ⦃ ⇓ hv s' => ⌜s'.wf ∧ $s0Id ≤ s' ∧
            ↑hv ⊩[s'] (($instHcrId).specMk $specCtorApp)⌝ ⦄)
      -- Add state binder
      thmType ← `(∀ {$s0Id : HCState $σId}, $thmType)
      -- Add per-arg binders (reverse order)
      for builder in perArgBinderBuilders.reverse do
        thmType ← builder thmType
      -- Add common prefix
      thmType ← wrapCommonBinders hcId specId rawId σId mId psId instHcrId hcrRef thmType

      -- Proof: hashcons_after_ihs with LiftRel.recNorm, LiftRel.mono, le_refl
      let thmProof ← `(
        HashCons.hashcons_after_ihs $liftRelRecNormRef $liftRelMonoRef (le_refl _)
          (fun $hleSId $rLastId => by
            simp only [$liftRelEqRef:ident]; exact $relTuple))
      cmds := cmds.push (← `(
        theorem $thmId : $thmType := $thmProof
      ))
    else
      -- Multiple recursive args: wrap hashcons_after_ihs
      -- Build conclusion (triple)
      let mut thmType ← `(
        ⦃ fun $sId => ⌜HCState.wf $sId ∧ $sMidId ≤ $sId ∧
            Realizable.rel $sId $lastRawId $lastSpecId⌝ ⦄
        (hashcons $rawCtorApp : HashConsT $hcId $σId $mId _)
        ⦃ ⇓ hv s' => ⌜s'.wf ∧ $s0Id ≤ s' ∧
            ↑hv ⊩[s'] (($instHcrId).specMk $specCtorApp)⌝ ⦄)
      -- Add explicit param arrows (reverse order)
      for arrow in explicitArrows.reverse do
        thmType ← `($arrow → $thmType)
      thmType ← `($s0Id ≤ $sMidId → $thmType)
      -- Add state binders
      thmType ← `(∀ {$sMidId : HCState $σId}, $thmType)
      thmType ← `(∀ {$s0Id : HCState $σId}, $thmType)
      -- Add per-arg binders (reverse order)
      for builder in perArgBinderBuilders.reverse do
        thmType ← builder thmType
      -- Add common prefix
      thmType ← wrapCommonBinders hcId specId rawId σId mId psId instHcrId hcrRef thmType

      -- Build proof term: fun hle R_a1 ... => hashcons_after_ihs ...
      -- Omit (v := ...) (b := ...) to avoid free variables; Lean infers from type
      let mut thmProof ← `(
        HashCons.hashcons_after_ihs $liftRelRecNormRef $liftRelMonoRef $hleId
          (fun $hleSId $rLastId => by
            simp only [$liftRelEqRef:ident]; exact $relTuple))
      for name in lambdaNames.reverse do
        thmProof ← `(fun $name => $thmProof)
      thmProof ← `(fun $hleId => $thmProof)

      cmds := cmds.push (← `(
        theorem $thmId : $thmType := $thmProof
      ))

  return cmds

/-! ## Phase A command: derive_realizable -/

scoped syntax (name := deriveRealizable)
  "derive_realizable " ident " spec " ident : command

scoped elab_rules : command
  | `(derive_realizable $hcId:ident spec $specId:ident) => do
    let ctors ← getCtorInfos hcId.getId
    let rawId := mkIdent (hcId.getId ++ _rawTypeName)
    -- Item 1: Spec type
    elabCommand (← mkSpecType specId ctors)
    -- Item 3: LiftRel
    elabCommand (← mkLiftRel hcId specId rawId ctors)
    -- Item 4: HCRealize
    elabCommand (← mkHCRealize hcId specId rawId ctors)
    -- Items 5+: Instances (Realizable + LawfulRealizable) + standalone theorems
    let cmds ← mkInstances hcId specId rawId ctors
    for cmd in cmds do
      elabCommand cmd
    -- liftRel_eq + per-constructor hashcons helpers
    let hcCmds ← mkHashConsHelpers hcId specId rawId ctors
    for cmd in hcCmds do
      elabCommand cmd

end HashCons

end -- public meta section
