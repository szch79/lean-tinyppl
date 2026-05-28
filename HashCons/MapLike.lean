/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import Std.Data.HashMap

@[expose] public section

namespace HashCons

class MapLike (σ : Type) (α : outParam Type) (β : outParam Type)
    (dom : outParam (σ → α → Prop)) where
  [getElemInst : GetElem? σ α β dom]
  empty : Nat → σ
  insert : σ → α → β → σ

export MapLike (empty insert)

attribute [reducible, instance] MapLike.getElemInst

class LawfulMapLike (σ : Type) {α β : Type}
    {dom : (σ → α → Prop)} [MapLike σ α β dom]
    (eqv : outParam (α → α → Bool)) where
  eqv_refl (a : α) : eqv a a
  eqv_eq {a b : α} : eqv a b = true → a = b
  insert {tbl : σ} {k k' : α} {v : β} :
    (insert tbl k v)[k']? = if eqv k k' then some v else tbl[k']?
  empty_eq {capacity : Nat} {k : α} :
    (empty capacity : σ)[k]? = none

attribute [grind =] LawfulMapLike.insert

theorem LawfulMapLike.congr {σ α β : Type} {dom : σ → α → Prop} [MapLike σ α β dom]
    {eqv : α → α → Bool} [inst : LawfulMapLike σ eqv]
    {tbl : σ} {k k' : α} (h : eqv k k' = true) :
    tbl[k]? = tbl[k']? :=
  inst.eqv_eq h ▸ rfl

/-! # Instances of `MapLike` data types -/

open Std

instance {α β : Type} [Hashable α] [BEq α] :
    MapLike (HashMap α β) α β (flip (· ∈ ·)) where
  empty c := .emptyWithCapacity c
  insert := .insert

instance {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] :
    LawfulMapLike (HashMap α β) (· == ·) where
  eqv_refl := beq_self_eq_true
  eqv_eq := eq_of_beq
  insert := HashMap.getElem?_insert
  empty_eq := HashMap.getElem?_emptyWithCapacity

end HashCons

end -- @[expose] public section
