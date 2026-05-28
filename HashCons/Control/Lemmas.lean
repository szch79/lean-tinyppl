/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.HC.Basic
public import HashCons.HC.HcEq
public import HashCons.Control.HashConsT
public import Std.Tactic.Do

public section

open Std.Do
open HashCons HashConsable

namespace HashCons

/-! # WP -/

instance HashConsT.instWP {H σ : Type}
    {m : Type → Type} {ps : PostShape} [WP m ps] :
    WP (HashConsT H σ m) (.arg (HCState σ) ps) :=
  inferInstanceAs (WP (StateT (HCState σ) m) (.arg (HCState σ) ps))

instance HashConsT.instWPMonad {H σ : Type}
    {m : Type → Type} {ps : PostShape} [Monad m] [WPMonad m ps] :
    WPMonad (HashConsT H σ m) (.arg (HCState σ) ps) :=
  inferInstanceAs (WPMonad (StateT (HCState σ) m) (.arg (HCState σ) ps))

/-! # Spec Lemma -/

structure HCState.wf {H τ : Type} [HashConsable τ] [HC H τ]
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
    (s : HCState σ) : Prop where
  next_bound (v : τ) (hv : H) :
    s.tbl[v]? = some hv
      → HC.id hv < s.next

  injective (v v' : τ) (hv hv' : H) :
    s.tbl[v]? = some hv → s.tbl[v']? = some hv'
      → hv =ₕ hv' → v = v'

  keys_normalized (v : τ) (hv : H) :
    s.tbl[v]? = some hv
      → normalize v = v

  val_correct {v : τ} {hv : H} :
    s.tbl[v]? = some hv
      → (HC.val hv) = v

attribute [grind →] HCState.wf.val_correct HCState.wf.next_bound
                     HCState.wf.injective HCState.wf.keys_normalized

attribute [spec] HashConsT.run

namespace MonadHCOf

@[spec]
theorem hashcons_HashConsT {H τ : Type} [HashConsable τ] [HC H τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} {Q : PostCond { h : H // HC.val h = normalize v } (.arg (HCState σ) psm)} :
    ⦃ fun s =>
        let sv := normalize v
        match s.tbl[sv]? with
        | some hv => Q.1 ⟨HC.mkH sv (HC.id hv) (HC.hkey hv), HC.val_mkH⟩ s
        | none =>
            let hv := HC.mkH sv s.next (hash s.next)
            Q.1 ⟨hv, HC.val_mkH⟩ { tbl := insert s.tbl sv hv, next := s.next + 1 } ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ Q ⦄ := by
  simp only [hashcons, HashConsT.hashcons]
  mvcgen [get, modifyGet] with simp_all
  next _ _ t => simp_all [t]

/-! # Correctness -/

theorem hashcons_wf_mono {H τ : Type} [HC H τ]
      [HashConsable τ] [LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {eqv : τ → τ → Bool} [inst : LawfulMapLike σ eqv]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} (s₀ : HCState σ) (hrecNorm : LawfulHashConsable.recNorm v) :
    ⦃ fun s => ⌜s.wf ∧ s = s₀⌝ ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ ⇓ _hv s' => ⌜s'.wf ∧ s₀ ≤ s'⌝ ⦄ := by
  mvcgen
  case vc1 s hpre vnorm =>
    obtain ⟨hwf, rfl⟩ := hpre
    have heqv_eq : ∀ {a b}, eqv a b = true → a = b := inst.eqv_eq
    split
    case h_1 _ h =>
      mpure_intro
      exact ⟨hwf, fun _ hl => hl, Nat.le_refl _⟩
    case h_2 _ h =>
      mpure_intro
      constructor
      case left =>
        constructor
        case next_bound => intro v' hv'; dsimp only []; grind
        case val_correct => intro v' hv'; dsimp only []; grind
        case injective =>
          intro v v' hv hv' hl hl' hid; dsimp only [] at *; grind
        case keys_normalized => intro v' hv' h'; dsimp only [] at h'; grind
      case right =>
        simp only [LE.le]; constructor
        · intro hv v' hlookup'; grind [LawfulMapLike.congr]
        · exact Nat.le_succ _

theorem hashcons_factorization {H τ : Type} [HC H τ] [HashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} :
    ⦃ fun s => ⌜s.wf⌝ ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ ⇓ hv _s' => ⌜HC.val hv.val = normalize v⌝ ⦄ := by
  mvcgen
  case vc1 s hwf v =>
    split
    case h_1 _ h =>
      mpure_intro
      exact HC.val_mkH
    case h_2 _ h =>
      mpure_intro
      exact HC.val_mkH

theorem hashcons_retraction {H τ : Type} [HC H τ] [HashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {hv : H} :
    ⦃ fun s => ⌜s.wf ∧ s.validate hv⌝ ⦄
    (hashcons (HC.val hv) : HashConsT H σ m { h : H // HC.val h = normalize (HC.val hv) })
    ⦃ ⇓ hv' _s' => ⌜hv = hv'.val⌝ ⦄ := by
  mvcgen
  case vc1 s hpre v =>
    obtain ⟨hwf, v', hlookup⟩ := hpre
    have hval : HC.val hv = v' := hwf.val_correct hlookup
    have hnorm : normalize v' = v' := hwf.keys_normalized v' hv hlookup
    have : v = v' := by simp only [v, hval, hnorm]
    have hv_is_val : v = HC.val hv := by
      show normalize (HC.val hv) = HC.val hv
      rw [hval, hnorm]
    split
    case h_1 hv_tbl h =>
      mpure_intro
      rw [this] at h
      have : hv_tbl = hv := Option.some.inj (hlookup ▸ h.symm)
      subst this
      simp only [hv_is_val, HC.eta]
    case h_2 h =>
      rw [this] at h; simp_all

theorem hashcons_representativeness {H τ : Type} [HC H τ]
      [HashConsable τ] [inst : LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} (hrecNorm : LawfulHashConsable.recNorm v) :
    ⦃ fun s => ⌜s.wf⌝ ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ ⇓ hv _s' => ⌜inst.r v (HC.val hv.val)⌝ ⦄ := by
  mvcgen
  case vc1 s hwf v =>
    split
    case h_1 _ hlookup =>
      mpure_intro
      rw [HC.val_mkH]
      exact LawfulHashConsable.repr _ hrecNorm
    case h_2 =>
      mpure_intro
      rw [HC.val_mkH]
      exact LawfulHashConsable.repr _ hrecNorm

theorem hashcons_valid {H τ : Type} [HC H τ]
      [HashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {eqv : τ → τ → Bool} [inst : LawfulMapLike σ eqv]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} :
    ⦃ fun s => ⌜s.wf⌝ ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ ⇓ hv s' => ⌜s'.validate hv.val⌝ ⦄ := by
  mvcgen
  case vc1 s hwf v =>
    split
    case h_1 hv hlookup =>
      mpure_intro
      have hval := hwf.val_correct hlookup
      have : HC.mkH v (HC.id hv) (HC.hkey hv) = hv := by
        rw [← hval]; exact HC.eta hv
      rw [this]
      exact ⟨v, hlookup⟩
    case h_2 hlookup =>
      mpure_intro
      exists v
      simp [LawfulMapLike.insert, inst.eqv_refl]

theorem hashcons_wf_complete {H τ : Type} [HC H τ]
      [HashConsable τ] [LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {eqv : τ → τ → Bool} [inst : LawfulMapLike σ eqv]
      {m : Type → Type} [Monad m] {psm : PostShape} [WPMonad m psm]
      {v : τ} (s₀ : HCState σ) (hrecNorm : LawfulHashConsable.recNorm v) :
    ⦃ fun s => ⌜s.wf ∧ s = s₀⌝ ⦄
    (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
    ⦃ ⇓ hv s' => ⌜s'.wf ∧ s₀ ≤ s' ∧ s'.validate hv.val ∧ HC.val hv.val = normalize v⌝ ⦄ := by
  have h1 : ⦃ fun s => ⌜s.wf ∧ s = s₀⌝ ⦄
      (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
      ⦃ ⇓ _hv s' => ⌜s'.wf ∧ s₀ ≤ s'⌝ ⦄ := hashcons_wf_mono s₀ hrecNorm
  have h2 : ⦃ fun s => ⌜s.wf (H := H)⌝ ⦄
      (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
      ⦃ ⇓ hv _s' => ⌜HC.val hv.val = normalize v⌝ ⦄ := hashcons_factorization
  have h3 : ⦃ fun s => ⌜s.wf (H := H)⌝ ⦄
      (hashcons v : HashConsT H σ m { h : H // HC.val h = normalize v })
      ⦃ ⇓ hv s' => ⌜s'.validate hv.val⌝ ⦄ := hashcons_valid
  have h12 := Triple.and _ h1 h2
  have h123 := Triple.and _ h12 h3
  refine SPred.entails.trans ?pre (SPred.entails.trans h123 ((wp _).mono _ _ ?post))
  case post =>
    constructor
    · intro hv s'
      exact (SPred.and_intro (SPred.and_elim_l.trans SPred.pure_and.mp)
        SPred.and_elim_r).trans (SPred.pure_and.mp.trans
        (SPred.pure_mono fun ⟨⟨⟨hwf, hle⟩, hval⟩, hvalid⟩ => ⟨hwf, hle, hvalid, hval⟩))
    · exact ExceptConds.and_false
  case pre =>
    intro s
    exact SPred.and_intro (SPred.and_intro SPred.entails.rfl
      (SPred.pure_mono And.left)) (SPred.pure_mono And.left)

theorem maximal_sharing {H τ : Type} [HC H τ]
      [HashConsable τ] [inst : LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {s : HCState σ} (hwf : s.wf)
      {a b : H} (hva : s.validate a) (hvb : s.validate b) :
    inst.r (HC.val a) (HC.val b) ↔ (a =ₕ b) := by
  obtain ⟨va, hlookup_a⟩ := hva
  obtain ⟨vb, hlookup_b⟩ := hvb
  have hval_a := hwf.val_correct hlookup_a
  have hval_b := hwf.val_correct hlookup_b
  have hnorm_a := hwf.keys_normalized va a hlookup_a
  have hnorm_b := hwf.keys_normalized vb b hlookup_b
  constructor
  · intro hrel
    have := LawfulHashConsable.norm_eq_if_rel hrel
    simp_all only [Option.some_inj]
    apply HcEq.refl
  · intro hceq
    have hkey_eq := hwf.injective va vb a b hlookup_a hlookup_b hceq
    simp_all
    apply Setoid.refl

theorem maximal_sharing_eq {H τ : Type} [HC H τ]
      [HashConsable τ] [inst : LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {s : HCState σ} (hwf : s.wf)
      {a b : H} (hva : s.validate a) (hvb : s.validate b) :
    inst.r (HC.val a) (HC.val b) ↔ (a = b) := by
  rw [maximal_sharing hwf hva hvb]
  constructor
  · intro hceq
    obtain ⟨va, hlookup_a⟩ := hva
    obtain ⟨vb, hlookup_b⟩ := hvb
    have := hwf.injective va vb a b hlookup_a hlookup_b hceq
    simp_all
  · intro heq
    exact HcEq.of_eq heq

/-! # Realizability helpers -/

/--
Two valid values with the same `HC.val` must be equal in a well-formed state.
-/
theorem val_eq_imp_eq {H τ : Type} [HC H τ] [HashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {s : HCState σ} (hwf : s.wf)
      {a b : H} (hva : s.validate a) (hvb : s.validate b)
      (hvals : HC.val a = HC.val b) : a = b := by
  obtain ⟨va, hlka⟩ := hva; obtain ⟨vb, hlkb⟩ := hvb
  grind

/--
Lifts `hashcons_wf_complete` from raw operational facts (`validate`, `val = normalize v`)
to user-chosen `pre`/`post` predicates on the state. This absorbs the invariant
management (`wf`, `s₀ ≤ s'`, `validate`, normalization) so that callers only need
to provide three domain-specific callbacks:

- `hRecNorm`: `pre s` implies `recNorm v` (hashconsing requires normalized children),
- `hMono`: `pre` is monotone in the state (survives state extension by `hashcons`),
- `hPost`: given the raw output (`validate hv`, `val hv = normalize v`) and `pre s`,
  derive the desired `post hv s`.

The `pre`/`post` are embedded inside the WP triple alongside the standard `wf`/`s₀ ≤ s'`
frame, so downstream lemmas can focus on their domain logic without touching
hashcons internals.

Used by `HashCons.hashcons_realize`, which instantiates `pre` to `liftRel` and
`post` to realizability, with the callbacks supplied by the per-type
`LiftRel.recNorm`/`LiftRel.mono` theorems and `HashConsRealizable`.
-/
theorem hashcons_realize_of {H τ : Type} [HC H τ]
      [HashConsable τ] [LawfulHashConsable τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {eqv : τ → τ → Bool} [LawfulMapLike σ eqv]
      {m : Type → Type} [Monad m] {ps : PostShape} [WPMonad m ps]
      (v : τ) {s₀ : HCState σ}
      {pre : HCState σ → Prop}
      {post : H → HCState σ → Prop}
      (hRecNorm : ∀ s, s.wf → pre s → LawfulHashConsable.recNorm v)
      (hMono : ∀ {s s' : HCState σ}, s ≤ s' → pre s → pre s')
      (hPost : ∀ (s : HCState σ) (hv : H), s.wf → s.validate hv →
          HC.val hv = normalize v → pre s → post hv s) :
    ⦃ fun s => ⌜s.wf ∧ s₀ ≤ s ∧ pre s⌝ ⦄
    (hashcons v : HashConsT H σ m _)
    ⦃ ⇓ hv s' => ⌜s'.wf ∧ s₀ ≤ s' ∧ post (↑hv) s'⌝ ⦄ := by
  show _ ⊢ₛ _
  intro s; apply SPred.pure_elim'
  intro ⟨hwf, hle₀, hpre⟩
  have hrecNorm := hRecNorm s hwf hpre
  refine SPred.entails.trans (SPred.pure_intro ⟨hwf, rfl⟩)
    (SPred.entails.trans ((hashcons_wf_complete s hrecNorm) s)
      (((wp (hashcons v : HashConsT H σ m _)).mono _ _ ?mono) s))
  case mono =>
    constructor
    · intro hv s'
      exact SPred.pure_mono fun ⟨hwf', hle', hvalid, hval⟩ =>
        ⟨hwf', Trans.trans hle₀ hle',
          hPost s' hv hwf' hvalid hval (hMono hle' hpre)⟩
    · exact ExceptConds.entails.rfl

end MonadHCOf

theorem HCState.empty_wf {H τ : Type} [HashConsable τ] [HC H τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {eqv : τ → τ → Bool} [LawfulMapLike σ eqv]
      (capacity : Nat := 256) :
    (emptyHCState (σ := σ) capacity).wf (H := H) := by
  constructor <;> {
    intros
    simp_all [emptyHCState, LawfulMapLike.empty_eq]
  }

end HashCons

end -- public section
