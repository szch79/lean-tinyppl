/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.HC.Basic

@[expose] public section

namespace HashCons

structure HcEq {H τ : Type} [HC H τ] (a b : H) : Prop where
  eq : HC.id a = HC.id b

infix:50 " =ₕ " => HcEq

namespace HcEq

@[refl, simp]
theorem refl {H τ : Type} [HC H τ] (a : H) : a =ₕ a := ⟨rfl⟩

@[symm]
theorem symm {H τ : Type} [HC H τ] {a b : H} (h : a =ₕ b) : b =ₕ a := ⟨h.eq.symm⟩

theorem trans {H τ : Type} [HC H τ] {a b c : H}
    (h : a =ₕ b) (h' : b =ₕ c) : a =ₕ c :=
  ⟨h.eq.trans h'.eq⟩

@[grind =] theorem iff_id_eq {H τ : Type} [HC H τ] {a b : H} :
    (a =ₕ b) ↔ (HC.id a = HC.id b) :=
  ⟨HcEq.eq, HcEq.mk⟩

theorem of_eq {H τ : Type} [HC H τ] {a b : H} (h : a = b) : a =ₕ b :=
  h ▸ HcEq.refl a

private unsafe def decUnsafe {H τ : Type} [HC H τ]
    (a b : H) : Decidable (a =ₕ b) :=
  if ptrEq a b then
    isTrue ⟨lcProof⟩
  else
    isFalse fun _ => lcProof

@[implemented_by decUnsafe]
instance instDecidable {H τ : Type} [HC H τ] (a b : H) : Decidable (a =ₕ b) :=
  if h : HC.id a = HC.id b then
    isTrue ⟨h⟩
  else
    isFalse (fun ⟨eq⟩ => h eq)

end HcEq

end HashCons

end -- @[expose] public section
