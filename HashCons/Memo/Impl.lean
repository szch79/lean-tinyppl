/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.Control.MemoT

@[expose] public section

namespace HashCons

/--
Default `MapLike` impl with `Std.HashMap`.
-/
abbrev MemoT {a r : Type} [Hashable a] [BEq a]
    (tag : Type) [MemoFun tag a r]
    (m : Type → Type) : Type → Type :=
  HCMemoT tag (Std.HashMap a r) m

abbrev MemoM {a r : Type} [Hashable a] [BEq a]
    (tag : Type) [MemoFun tag a r] : Type → Type :=
  MemoT tag Id

@[always_inline, inline]
def MemoT.run' {tag a r : Type} [MemoFun tag a r] [Hashable a] [BEq a]
    {m : Type → Type} [Monad m]
    {α : Type} (x : MemoT tag m α) : m α :=
  StateT.run' x emptyMemo

end HashCons

end -- @[expose] public section
