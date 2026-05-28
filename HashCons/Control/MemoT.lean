/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.Memo.Basic
public import HashCons.MapLike

@[expose] public section

namespace HashCons

/--
MTL interface for the memoization monad.
-/
class MonadMemoOf (tag : Type) {a r : Type} [MemoFun tag a r]
    (m : Type → Type) where
  check : a → m (Option r)
  store : a → r → m Unit

/--
Wrapper of `StateT` for memo table.  Takes the function signature
type `tag` phantom type for indexing (though not forced).
-/
abbrev HCMemoT (_tag : Type) (σ : Type) (m : Type → Type) (α : Type) : Type :=
  StateT σ m α

instance {m : Type → Type} [Monad m]
    {tag σ : Type} : Monad (HCMemoT tag σ m) :=
  inferInstanceAs (Monad (StateT σ m))

instance {m : Type → Type} [Monad m]
    {tag σ : Type} : MonadState σ (HCMemoT tag σ m) :=
  inferInstanceAs (MonadState σ (StateT σ m))

@[always_inline, inline]
def HCMemoT.run {tag σ α : Type} {m : Type → Type}
    (x : HCMemoT tag σ m α) (s : σ) : m (α × σ) :=
  StateT.run x s

@[always_inline, inline]
def HCMemoT.run' {tag σ α : Type} {m : Type → Type} [Functor m]
    (x : HCMemoT tag σ m α) (s : σ) : m α :=
  StateT.run' x s

/-
Monad operations
-/

@[always_inline, inline]
protected def HCMemoT.check {tag σ a r : Type}
    {dom : σ → a → Prop} [MapLike σ a r dom]
    {m : Type → Type} [Monad m]
    (arg : a) : HCMemoT tag σ m (Option r) := do
  pure (← get)[arg]?

@[always_inline, inline]
protected def HCMemoT.store {tag σ a r : Type}
    {dom : σ → a → Prop} [MapLike σ a r dom]
    {m : Type → Type} [Monad m]
    (arg : a) (res : r) : HCMemoT tag σ m Unit :=
  modify (insert · arg res)

instance {tag σ a r : Type} [MemoFun tag a r]
    {dom : σ → a → Prop} [MapLike σ a r dom]
    {m : Type → Type} [Monad m] : MonadMemoOf tag (HCMemoT tag σ m) where
  check := HCMemoT.check
  store := HCMemoT.store

end HashCons

end -- @[expose] public section
