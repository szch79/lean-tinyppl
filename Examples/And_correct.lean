/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

import HashCons
import Examples.BDD
open Std.Do
open HashCons

namespace BDD

def and (bp : BDD × BDD)
    {m : Type → Type} [Monad m] [MonadHCOf BDD m]: m BDD :=
  let ⟨f, g⟩ := bp
  hmatch f, g with
  | _, .T | .F, _ => pure f
  | .T, _ | _, .F => pure g
  | .N v h l, .N v' h' l' => do
    if v > v' then
      let hp ← and (h, g)
      let hn ← and (l, g)
      let r ← hashcons ((.N v hp hn : BDD._hcInd))
      pure r
    else if v' > v then
      let hp ← and (f, h')
      let hn ← and (f, l')
      let r ← hashcons ((.N v' hp hn : BDD._hcInd))
      pure r
    else  -- v == v'
      let r ← hashcons ((.N v (← and (h, h')) (← and (l, l')) : BDD._hcInd))
      pure r

end BDD

/-!
# Specification type + realizability (auto-generated)
-/

derive_realizable BDD spec B

namespace B

def mk (b : B) : B :=
  match b with
  | .N _v h l => if h = l then h else b
  | _ => b

def and (bp : B × B) : B :=
  let (f, g) := bp
  match f, g with
  | .T, .T => .T
  | .T, b | b, .T => b
  | .F, _ | _, .F => .F
  | f@(.N v h l), g@(.N v' h' l') =>
    if v > v' then
      let hp := and (h, g)
      let hn := and (l, g)
      mk (.N v hp hn)
    else if v' > v then
      let hp := and (f, h')
      let hn := and (f, l')
      mk (.N v' hp hn)
    else  -- v == v'
      mk (.N v (and (h, h')) (and (l, l')))

@[simp] theorem and_rT (b : B) : B.and (b, .T) = b := by cases b <;> simp [B.and]
@[simp] theorem and_lF (b : B) : B.and (.F, b) = .F := by cases b <;> simp [B.and]
@[simp] theorem and_lT (b : B) : B.and (.T, b) = b := by cases b <;> simp [B.and]
@[simp] theorem and_rF (b : B) : B.and (b, .F) = .F := by cases b <;> simp [B.and]

/-
Case analysis lemmas for `B.and`, on the comparison results of `v` and `v'`.
-/

theorem and_NN_gt {v v' : BDDVar} {bh bl : B} {bh' bl' : B} (hvgt : v > v') :
    B.and (.N v bh bl, .N v' bh' bl') =
    B.mk (.N v (B.and (bh, .N v' bh' bl')) (B.and (bl, .N v' bh' bl'))) := by simp [B.and, hvgt]

theorem and_NN_lt {v v' : BDDVar} {bh bl : B} {bh' bl' : B}
    (hvngt : ¬(v > v')) (hv'gt : v' > v) :
    B.and (.N v bh bl, .N v' bh' bl') =
    B.mk (.N v' (B.and (.N v bh bl, bh')) (B.and (.N v bh bl, bl'))) := by simp [B.and, hvngt, hv'gt]

theorem and_NN_eq {v v' : BDDVar} {bh bl : B} {bh' bl' : B}
    (hvngt : ¬(v > v')) (hv'ngt : ¬(v' > v)) :
    B.and (.N v bh bl, .N v' bh' bl') =
    B.mk (.N v (B.and (bh, bh')) (B.and (bl, bl'))) := by simp [B.and, hvngt, hv'ngt]

/-
Denotational semantics: Boolean formula
-/

def bool (ρ : BDD.BDDVarAsg Bool) : B → Bool
  | .T => true
  | .F => false
  | .N v h l => if ρ v.label then h.bool ρ else l.bool ρ

theorem mk_bool (ρ : BDD.BDDVarAsg Bool) (b : B) :
    B.bool ρ (B.mk b) = B.bool ρ b := by
  cases b with
  | T | F => rfl
  | N v h l =>
    simp only [B.mk]
    split <;> simp_all [B.bool]

/-
A theorem about the specification type (non-hash-consed) that `B.and` preserves
the denotational semantics of Boolean conjunction.
-/

theorem and_correct (ρ : BDD.BDDVarAsg Bool) : ∀ (f g : B),
    B.bool ρ (B.and (f, g)) = (B.bool ρ f && B.bool ρ g)
  | .T, g => by cases g <;> simp [B.bool]
  | .F, g => by cases g <;> simp [B.bool]
  | .N v h l, .T => by simp [B.bool]
  | .N v h l, .F => by simp [B.bool]
  | .N v h l, .N v' h' l' => by
    by_cases hvgt : v > v'
    · rw [and_NN_gt hvgt, mk_bool, B.bool,
          and_correct ρ h (.N v' h' l'), and_correct ρ l (.N v' h' l')]
      simp [B.bool]; cases ρ v.label <;> simp
    · by_cases hv'gt : v' > v
      · rw [and_NN_lt hvgt hv'gt, mk_bool, B.bool,
            and_correct ρ (.N v h l) h', and_correct ρ (.N v h l) l']
        simp [B.bool]; cases ρ v'.label <;> simp
      · have hveq : v = v' := by
          rcases v with ⟨a⟩; rcases v' with ⟨b⟩
          simp only [BDDVar.mk.injEq]
          have h1 := mt Nat.compare_eq_lt.mpr hvgt
          have h2 := mt Nat.compare_eq_lt.mpr hv'gt
          dsimp at h1 h2; omega
        subst hveq
        rw [and_NN_eq hvgt hv'gt, mk_bool, B.bool,
            and_correct ρ h h', and_correct ρ l l']
        simp [B.bool]; cases ρ v.label <;> simp
termination_by f g => (f, g)

end B

/-
Realizability helpers.
-/

open HashConsable (normalize)

/-
Building `HCRealize` from `normalize`/`B.mk` correspondence.
-/

private theorem normalize_realize {σ : Type}
    {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom]
    {s : HCState σ} (hwf : s.wf)
    {hv : BDD} (hvalid : s.validate hv)
    {v : BDD._hcInd} {b : B}
    (hval : HC.val hv = normalize v)
    (hrel : LiftRel (Realizable.rel s) v b) :
    HCRealize s hv (B.mk b) := by
  cases v with
  | T =>
    cases b with
    | T => simp [B.mk]; exact HCRealize.T hv hvalid (by simpa [normalize] using hval)
    | _ => exact hrel.elim
  | F =>
    cases b with
    | F => simp [B.mk]; exact HCRealize.F hv hvalid (by simpa [normalize] using hval)
    | _ => exact hrel.elim
  | N v' hl hr =>
    cases b with
    | T | F => exact hrel.elim
    | N v'' bl br =>
      obtain ⟨hv_eq, Hl, Hr⟩ := hrel
      subst hv_eq
      simp only [normalize] at hval
      by_cases hceq : hl =ₕ hr
      · simp only [hceq, ↓reduceIte] at hval
        have hbl_eq := (LawfulRealizable.hceq_iff hwf Hl Hr).mp hceq
        simp only [B.mk, hbl_eq, ↓reduceIte]
        have heq := MonadHCOf.val_eq_imp_eq hwf hvalid (LawfulRealizable.valid Hl) hval
        subst heq; exact hbl_eq ▸ Hl
      · simp only [hceq, ↓reduceIte] at hval
        have hbl_neq := mt (LawfulRealizable.hceq_iff hwf Hl Hr).mpr hceq
        simp only [B.mk, show ¬(bl = br) from hbl_neq, ↓reduceIte]
        exact HCRealize.N hv v' hl bl hr br hvalid hval Hl Hr

/-
`HashConsRealizable` instance: bridges `normalize_realize` to library infrastructure.
-/

instance {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom] :
    HashConsRealizable BDD B σ where
  specMk := B.mk
  normalizeRealize := normalize_realize

/-
Main theorem: `BDD.and` realizes `B.and`.
-/

theorem and_realize
      {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom]
      {eqv : BDD._hcInd → BDD._hcInd → Bool} [inst : LawfulMapLike σ eqv]
      {m : Type → Type} [Monad m] {ps : PostShape} [WPMonad m ps]
      {s₀ : HCState σ}
      {f g : BDD} {bf bg : B}
      (Hf : f ⊩[s₀] bf) (Hg : g ⊩[s₀] bg) :
    ⦃ fun s => ⌜s.wf ∧ s₀ ≤ s⌝ ⦄
    (BDD.and (f, g) : HashConsT BDD σ m BDD)
    ⦃ ⇓ r s' => ⌜s'.wf ∧ s₀ ≤ s' ∧ r ⊩[s'] (B.and (bf, bg))⌝ ⦄ := by
  -- Generalize to universally quantified form for induction
  suffices ∀ (bp : BDD × BDD) (bf bg : B) (s₀ : HCState σ),
      bp.1 ⊩[s₀] bf → bp.2 ⊩[s₀] bg →
      ⦃ fun s => ⌜s.wf ∧ s₀ ≤ s⌝ ⦄
      (BDD.and bp : HashConsT BDD σ m BDD)
      ⦃ ⇓ r s' => ⌜s'.wf ∧ s₀ ≤ s' ∧ r ⊩[s'] (B.and (bf, bg))⌝ ⦄ by
    exact this (f, g) bf bg s₀ Hf Hg
  apply BDD.and.induct
  -- Case 1: g = .T → pure f
  · intro _ _ _ _ _ bf bg s₀ Hf Hg
    hc_cases Hg
    unfold BDD.and; mvcgen
    case vc1 s hpre =>
      obtain ⟨hwf, hle⟩ := hpre; mpure_intro
      exact ⟨hwf, hle, by simp; exact Realizable.mono hle Hf⟩
  -- Case 2: f = .F, g ≠ .T → pure f
  · intro _ _ _ _ x hexcl bf bg s₀ Hf Hg
    hc_cases Hf; clear hexcl
    cases x <;> (
      unfold BDD.and; mvcgen; rename_i s hpre; mpure_intro
      obtain ⟨hwf, hle⟩ := hpre; exact ⟨hwf, hle, by simp; exact Realizable.mono hle Hf⟩)
  -- Case 3: f = .T, g ≠ .T → pure g
  · intro _ _ _ _ x hexcl bf bg s₀ Hf Hg
    hc_cases Hf
    cases x <;> first | (simp_all; done) | (
      clear hexcl; unfold BDD.and; mvcgen; rename_i s hpre; mpure_intro
      obtain ⟨hwf, hle⟩ := hpre; exact ⟨hwf, hle, by simp; exact Realizable.mono hle Hg⟩)
  -- Case 4: g = .F, f ≠ .F, f ≠ .T → pure g
  · intro _ _ _ _ x hexcl1 hexcl2 bf bg s₀ Hf Hg
    hc_cases Hg
    cases x <;> first | (simp_all; done) | (
      clear hexcl1 hexcl2; unfold BDD.and; mvcgen; rename_i s hpre; mpure_intro
      obtain ⟨hwf, hle⟩ := hpre; exact ⟨hwf, hle, by simp; exact Realizable.mono hle Hg⟩)
  -- Case 5: .N v h l, .N v' h' l' with v > v'
  · intro _ _ _ _ v h l v' h' l' hvgt ih ih' bf bg s₀ Hf Hg
    hc_cases Hf
    have Rh := _hc_r0; have Rl := _hc_r1; clear _hc_r0 _hc_r1
    hc_cases Hg
    rw [B.and_NN_gt hvgt]
    have spec1 := ih _ _ s₀ Rh Hg
    have spec2_gen := fun (s₁ : HCState σ) (hle₁ : s₀ ≤ s₁) =>
      ih' _ _ s₁ (Realizable.mono hle₁ Rl) (Realizable.mono hle₁ Hg)
    unfold BDD.and
    mvcgen [spec1, spec2_gen] with
      (simp_all; try { mpure_intro; exact Std.IsPreorder.le_refl _ })
    · rename_i _ _ _ _ _ ih1_post ih2_post
      obtain ⟨_, hle_s0_s1, Rhp⟩ := ih1_post
      obtain ⟨hwf2, hle_mid, Rhn⟩ := ih2_post
      exact SPred.entails.trans (SPred.pure_intro ⟨hwf2, hle_mid, Rhn⟩)
        ((hashcons_N hle_s0_s1 Rhp) _)
  -- Case 6: .N v h l, .N v' h' l' with ¬(v > v') ∧ v' > v
  · intro _ _ _ _ v h l v' h' l' hvngt hv'gt ih ih' bf bg s₀ Hf Hg
    hc_cases Hf
    hc_cases Hg
    rw [B.and_NN_lt hvngt hv'gt]
    have spec1 := ih _ _ s₀ Hf _hc_r0
    have spec2_gen := fun (s₁ : HCState σ) (hle₁ : s₀ ≤ s₁) =>
      ih' _ _ s₁ (Realizable.mono hle₁ Hf) (Realizable.mono hle₁ _hc_r1)
    unfold BDD.and
    mvcgen [spec1, spec2_gen] with
      (simp_all; try { mpure_intro; exact Std.IsPreorder.le_refl _ })
    · rename_i _ _ _ _ _ ih1_post ih2_post
      obtain ⟨_, hle_s0_s1, Rhp⟩ := ih1_post
      obtain ⟨hwf2, hle_mid, Rhn⟩ := ih2_post
      exact SPred.entails.trans (SPred.pure_intro ⟨hwf2, hle_mid, Rhn⟩)
        ((hashcons_N hle_s0_s1 Rhp) _)
  -- Case 7: .N v h l, .N v' h' l' with ¬(v > v') ∧ ¬(v' > v)
  · intro _ _ _ _ v h l v' h' l' hvngt hv'ngt ih ih' bf bg s₀ Hf Hg
    hc_cases Hf
    have Rh := _hc_r0; have Rl := _hc_r1; clear _hc_r0 _hc_r1
    hc_cases Hg
    rw [B.and_NN_eq hvngt hv'ngt]
    have spec1 := ih _ _ s₀ Rh _hc_r0
    have spec2_gen := fun (s₁ : HCState σ) (hle₁ : s₀ ≤ s₁) =>
      ih' _ _ s₁ (Realizable.mono hle₁ Rl) (Realizable.mono hle₁ _hc_r1)
    unfold BDD.and
    mvcgen [spec1, spec2_gen] with
      (simp_all; try { mpure_intro; exact Std.IsPreorder.le_refl _ })
    · rename_i _ _ _ _ _ ih1_post ih2_post
      obtain ⟨_, hle_s0_s1, Rhp⟩ := ih1_post
      obtain ⟨hwf2, hle_mid, Rhn⟩ := ih2_post
      exact SPred.entails.trans (SPred.pure_intro ⟨hwf2, hle_mid, Rhn⟩)
        ((hashcons_N hle_s0_s1 Rhp) _)

/-
Semantic transfer: realizability preserves evaluation.
-/

theorem HCRealize.bool_eq (ρ : BDD.BDDVarAsg Bool)
    {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom]
    {s : HCState σ} {h : BDD} {b : B}
    (H : h ⊩[s] b) : BDD.bool ρ h = B.bool ρ b := by
  induction H with
  | T h _ hval =>
    obtain ⟨hv, hi, hk⟩ := h; simp only [HC.val] at hval; subst hval; rfl
  | F h _ hval =>
    obtain ⟨hv, hi, hk⟩ := h; simp only [HC.val] at hval; subst hval; rfl
  | N h _ _ _ _ _ _ hval _ _ ih_l ih_r =>
    obtain ⟨hv, hi, hk⟩ := h; simp only [HC.val] at hval; subst hval
    simp only [BDD.bool, BDD.fold, B.bool]
    split
    · exact ih_l
    · exact ih_r

/-
Main corollary: `BDD.and` preserves Boolean AND semantics.
-/

theorem and_bool_correct (ρ : BDD.BDDVarAsg Bool)
    {σ : Type} {dom : σ → BDD._hcInd → Prop} [MapLike σ BDD._hcInd BDD dom]
    {eqv : BDD._hcInd → BDD._hcInd → Bool} [inst : LawfulMapLike σ eqv]
    {m : Type → Type} [Monad m] {ps : PostShape} [WPMonad m ps]
    {s₀ : HCState σ}
    {f g : BDD} {bf bg : B}
    (Hf : f ⊩[s₀] bf) (Hg : g ⊩[s₀] bg) :
  ⦃ fun s => ⌜s.wf ∧ s₀ ≤ s⌝ ⦄
  (BDD.and (f, g) : HashConsT BDD σ m BDD)
  ⦃ ⇓ r s' => ⌜s'.wf ∧ s₀ ≤ s' ∧
    BDD.bool ρ r = (BDD.bool ρ f && BDD.bool ρ g)⌝ ⦄ := by
  refine (and_realize Hf Hg).trans
    ((wp (BDD.and (f, g) : HashConsT BDD σ m BDD)).mono _ _ ?_)
  constructor
  · intro r s'
    exact SPred.pure_mono fun ⟨hwf', hle', Rr⟩ =>
      ⟨hwf', hle', by rw [Rr.bool_eq ρ, B.and_correct ρ bf bg,
                            Hf.bool_eq ρ, Hg.bool_eq ρ]⟩
  · exact ExceptConds.entails.rfl
