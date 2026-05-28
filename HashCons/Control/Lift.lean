/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.Control.HashConsT
public import HashCons.Control.MemoT
public import HashCons.Memo.Basic

public section

namespace HashCons

/--
Unlock `liftM` for `HashConsT`.
-/
instance {m : Type → Type} [Monad m]
    {H σ : Type} : MonadLift m (HashConsT H σ m) :=
  inferInstanceAs (MonadLift m (StateT (HCState σ) m))

/--
Unlock `liftM` for `HCMemoT`.
-/
instance {m : Type → Type} [Monad m]
    {tag σ : Type} : MonadLift m (HCMemoT tag σ m) :=
  inferInstanceAs (MonadLift m (StateT σ m))

/- Lift-through instances -/

/- Memoization monad -/

/--
Lift `MonadMemoOf` through `HashConsT`.
-/
instance {tag a r : Type} [MemoFun tag a r]
    {m : Type → Type} [Monad m] [MonadMemoOf tag m]
    {H σ : Type} : MonadMemoOf tag (HashConsT H σ m) where
  check arg := liftM (MonadMemoOf.check tag arg : m (Option r))
  store arg res := liftM (MonadMemoOf.store tag arg res : m Unit)

-- TODO: how do we say that no tag collision in the stack?
-- This might matter in the proof of correctness.
/--
Lift `MonadMemoOf tag` through `HCMemoT tag'`.
-/
instance {tag a r : Type} [MemoFun tag a r]
    {m : Type → Type} [Monad m] [MonadMemoOf tag m]
    {tag' σ : Type} : MonadMemoOf tag (HCMemoT tag' σ m) where
  check arg := liftM (MonadMemoOf.check tag arg : m (Option r))
  store arg res := liftM (MonadMemoOf.store tag arg res : m Unit)

/--
Lift `MonadMemoOf` through `StateT`.
-/
instance {tag a r : Type} [MemoFun tag a r]
    {m : Type → Type} [Monad m] [MonadMemoOf tag m]
    {σ : Type} : MonadMemoOf tag (StateT σ m) where
  check arg := liftM (MonadMemoOf.check tag arg : m (Option r))
  store arg res := liftM (MonadMemoOf.store tag arg res : m Unit)

/- Hash-consing monad -/

/--
Lift `MonadHCOf H` through `HashConsT H'`.
-/
instance {H τ : Type} [HC H τ] [HashConsable τ]
    {m : Type → Type} [Monad m] [MonadHCOf H m]
    {H' σ : Type} : MonadHCOf H (HashConsT H' σ m) where
  hashcons v := liftM (MonadHCOf.hashcons v :
    m { h : H // HC.val h = HashConsable.normalize v })

/--
Lift `MonadHCOf` through `HCMemoT`.
-/
instance {H τ : Type} [HC H τ] [HashConsable τ]
    {m : Type → Type} [Monad m] [MonadHCOf H m]
    {tag σ : Type} : MonadHCOf H (HCMemoT tag σ m) where
  hashcons v := liftM (MonadHCOf.hashcons v :
    m { h : H // HC.val h = HashConsable.normalize v })

/--
Lift `MonadHCOf` through `StateT`.
-/
instance {H τ : Type} [HC H τ] [HashConsable τ]
    {m : Type → Type} [Monad m] [MonadHCOf H m]
    {σ : Type} : MonadHCOf H (StateT σ m) where
  hashcons v := liftM (MonadHCOf.hashcons v :
    m { h : H // HC.val h = HashConsable.normalize v })

end HashCons

end -- public section
