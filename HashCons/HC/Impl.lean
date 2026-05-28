/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.Control.HashConsT

@[expose] public section

namespace HashCons

/--
Default `MapLike` impl with `Std.HashMap`.
-/
abbrev MaxSharedT {τ : Type} [Hashable τ] [BEq τ]
    (H : Type) [HC H τ]
    (m : Type → Type) : Type → Type :=
  HashConsT H (Std.HashMap τ H) m

abbrev MaxShared {τ : Type} [Hashable τ] [BEq τ]
    (H : Type) [HC H τ] : Type → Type :=
  MaxSharedT H Id

@[always_inline, inline]
def MaxSharedT.run' {τ : Type} [Hashable τ] [BEq τ]
    {H : Type} [HC H τ]
    {m : Type → Type} [Monad m]
    {α : Type} (x : MaxSharedT H m α) : m α :=
  HashConsT.run' x emptyHCState

@[always_inline, inline]
def MaxShared.run' {τ : Type} [Hashable τ] [BEq τ]
    {H : Type} [HC H τ]
    {α : Type} (x : MaxShared H α) : α :=
  MaxSharedT.run' (m := Id) x

end HashCons

end -- @[expose] public section
