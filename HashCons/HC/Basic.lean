/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

public import HashCons.MapLike

@[expose] public section

namespace HashCons

/-! # Hash-consable data types (the raw type) -/

/--
Minimal interface for a hash-consable data type.  Implementing this bare
interface does *not* gurantee any property about the hash-consing.
-/
class HashConsable (τ : Type) where
  normalize : τ → τ := id

open HashConsable (normalize)

/--
Interface for a hash-consable data type.
-/
class LawfulHashConsable (τ : Type) [HashConsable τ] extends Setoid τ where
  recNorm : τ → Prop
  idem (x : τ) : recNorm x → normalize (normalize x) = normalize x
  dec (x y : τ) : r x y ↔ normalize x = normalize y
  repr (x : τ) (h : recNorm x) : r x (normalize x) :=
    (dec x (normalize x)).mpr (idem x h).symm

namespace LawfulHashConsable

/--
If two values are in the relation, their normalized values must be equivalent.
-/
theorem norm_eq_if_rel {τ : Type} [HashConsable τ] [inst : LawfulHashConsable τ]
    {x y : τ} : inst.r x y → normalize x = normalize y :=
  (dec x y).mp

attribute [grind =] LawfulHashConsable.idem

end LawfulHashConsable

/-! # Hash-consing data types (the retract type) -/

/--
Unified interface for hash-consing data types.
-/
class HC (H : Type) (τ : outParam Type) where
  val : H → τ
  id : H → Nat
  hkey : H → UInt64
  mkH : τ → Nat → UInt64 → H
  val_mkH {v : τ} {n : Nat} {k : UInt64} :
    val (mkH v n k) = v
  id_mkH {v : τ} {n : Nat} {k : UInt64} :
    id (mkH v n k) = n
  hkey_mkH {v : τ} {n : Nat} {k : UInt64} :
    hkey (mkH v n k) = k
  eta (h : H) : mkH (val h) (id h) (hkey h) = h

attribute [grind =] HC.val_mkH HC.id_mkH

/-! # Efficient `hash` function, proved lawful for correctness of DP table -/
instance {H τ : Type} [HC H τ] : Hashable H where
  hash := HC.hkey
instance {H τ : Type} [HC H τ] [BEq H] [LawfulBEq H] : LawfulHashable H where
  hash_eq := fun _ _ h => congrArg HC.hkey (eq_of_beq h)

/-! # Hash-consing states. -/

structure HCState (σ : Type) where
  tbl : σ
  next : Nat

def HCState.validate {H τ : Type}
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
    (s : HCState σ) (hv : H) : Prop :=
  ∃ (v : τ), s.tbl[v]? = some hv

instance {H τ : Type}
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom] : LE (HCState σ) where
  le s s' :=
    (∀ {h : H} (v : τ), s.tbl[v]? = some h
      → s'.tbl[v]? = some h)
    ∧ s.next ≤ s'.next

open Std in
instance {H τ : Type}
    {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom] : IsPreorder (HCState σ) where
  le_refl _s := ⟨fun _ h => h, Nat.le_refl _⟩
  le_trans _ _ _ h h' :=
    ⟨fun v hlookup => h'.1 v (h.1 v hlookup), Nat.le_trans h.2 h'.2⟩

theorem validate_mono {H τ : Type} [HC H τ]
      {σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
      {s s' : HCState σ} (hle : s ≤ s') {hv : H} :
    s.validate hv → s'.validate hv := by
  intro ⟨v, hlookup⟩
  exact ⟨v, hle.1 v hlookup⟩

def emptyHCState {τ H σ : Type} {dom : σ → τ → Prop} [MapLike σ τ H dom]
    (capacity : Nat := 256) : HCState σ :=
  { tbl := empty capacity, next := 0 }

/-! # The `Quotient` API. -/

namespace LawfulHashConsable

/--
A `Quotient` type from `LawfulHashConsable`.
-/
def Qt (τ : Type) [HashConsable τ] [inst : LawfulHashConsable τ] : Type :=
  Quotient (inst.toSetoid (τ := τ))

/--
Place an element of a type into the quotient induced.
-/
def Qt.mk {τ : Type} [HashConsable τ] [LawfulHashConsable τ]
    (x : τ) : Qt τ := Quotient.mk _ x

/-! # Properties of `normalize` -/

/--
The normalization procedure is idempotent (given recursive normalization).
-/
theorem norm_idem {τ : Type} [HashConsable τ] [LawfulHashConsable τ]
    (x : τ) (h : recNorm x) : normalize (normalize x) = normalize x :=
  idem x h

/--
The normalization procedure represents the equivalence relation.
-/
theorem norm_repr {τ : Type} [HashConsable τ] [inst : LawfulHashConsable τ]
    (x : τ) (h : inst.recNorm x) : inst.r x (normalize x) :=
  repr x h

/--
If two normalized values are equivalent, their arguments must be in the
relation.
-/
theorem norm_rel_if_eq {τ : Type} [HashConsable τ] [inst : LawfulHashConsable τ]
    {x y : τ} : normalize x = normalize y → inst.r x y :=
  (dec x y).mpr

end LawfulHashConsable

end HashCons

end -- @[expose] public section
