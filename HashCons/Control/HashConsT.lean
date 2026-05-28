/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.HC.Basic
public import HashCons.MapLike

@[expose] public section

namespace HashCons

/--
MTL interface for the hash-consing monad.
-/
class MonadHCOf
    (H : outParam Type) {τ : Type} [HC H τ] [HashConsable τ]
    (m : Type → Type) where
  hashcons : (v : τ) → m { h : H // HC.val h = HashConsable.normalize v }

/--
Lean needs a bit more hints to infer `H` from the value `v : τ`.
For some reason, `export MonadHCOf (hashcons)` loses that information,
so we have to manually define it with the the same type information.
-/
def hashcons {H τ : Type} [HC H τ] [HashConsable τ]
    {m : Type → Type} [MonadHCOf H m]
    (v : τ) : m { h : H // HC.val h = HashConsable.normalize v } :=
  MonadHCOf.hashcons v

/--
Wrapper of `StateT` for hash-consing states.  Takes the HC type `H`
as a phantom type for indexing (though not forced).
-/
abbrev HashConsT (_H : Type) (σ : Type) (m : Type → Type) (α : Type) : Type :=
  StateT (HCState σ) m α

instance {m : Type → Type} [Monad m]
    {H σ : Type} : Monad (HashConsT H σ m) :=
  inferInstanceAs (Monad (StateT (HCState σ) m))

instance {m : Type → Type} [Monad m]
    {H σ : Type} : MonadState (HCState σ) (HashConsT H σ m) :=
  inferInstanceAs (MonadState (HCState σ) (StateT (HCState σ) m))

@[always_inline, inline]
def HashConsT.run {σ H α : Type} {m : Type → Type}
    (x : HashConsT H σ m α) (s : HCState σ) : m (α × HCState σ) :=
  StateT.run x s

@[always_inline, inline]
def HashConsT.run' {σ H α : Type} {m : Type → Type} [Functor m]
    (x : HashConsT H σ m α) (s : HCState σ) : m α :=
  StateT.run' x s

/-
Monad operations
-/

@[always_inline, inline]
protected def HashConsT.hashcons {H τ : Type} [HashConsable τ] [HC H τ]
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
    {m : Type → Type} [Monad m]
    (val : τ) : HashConsT H σ m { h : H // HC.val h = HashConsable.normalize val } := do
  let state ← get
  let sv := HashConsable.normalize val
  match state.tbl[sv]? with
  | some v => return ⟨HC.mkH sv (HC.id v) (HC.hkey v), HC.val_mkH⟩
  | none => do
    let hv := HC.mkH sv state.next (hash state.next)
    modify fun s => {
      tbl := insert s.tbl sv hv,
      next := s.next + 1
    }
    return ⟨hv, HC.val_mkH⟩

instance {H τ : Type} [HashConsable τ] [HC H τ]
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
    {m : Type → Type} [Monad m] : MonadHCOf H (HashConsT H σ m) where
  hashcons := HashConsT.hashcons

end HashCons

end -- @[expose] public section
