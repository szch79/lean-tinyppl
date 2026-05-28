/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.MapLike

@[expose] public section

namespace HashCons

/-
Interface for declaring a memo function signature.
-/

class MemoFun (tag : Type) (a : outParam Type) (r : outParam Type)

def emptyMemo {a r σ : Type} {dom : σ → a → Prop} [MapLike σ a r dom]
    (capacity : Nat := 256) : σ :=
  empty capacity

end HashCons

end -- @[expose] public section
