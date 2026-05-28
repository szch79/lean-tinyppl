/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/
module

public import HashCons

@[expose] public section

open HashCons

/-!
# Hash-Consed BDD

This module shows the classic hash-consing example of Binary Decision Diagrams.
-/

/-! ## BDD Variables -/

structure BDDVar where
  label : Nat
deriving DecidableEq

namespace BDDVar

instance : Hashable BDDVar where
  hash v := hash v.label

/-!
### BDD Variable Order

For example, for the following variable order:

π = x₀ < x₁ < ... < xₙ

x₀ is closer to the root node than x₁ in the BDD, and so on.
-/

instance : Ord BDDVar where
  compare := compareOn (·.label)
instance : LT BDDVar := ltOfOrd
instance : LE BDDVar := leOfOrd

def toString (v : BDDVar) : String :=
  s!"x{v.label}"
instance : ToString BDDVar := ⟨toString⟩

end BDDVar

/-! ## BDD -/

hinductive BDD where
  | T | F
  | N : BDDVar → BDD → BDD → BDD

instance : Inhabited BDD := ⟨⟨.T, 0, 0⟩⟩

namespace BDD

/-!
### Size Measure

Override SizeOf for BDD types to use tree structure only (ignore id/hkey),
since size of `Nat` in Lean is the number itself.
This ensures termination proofs work correctly with hash-consed values.
-/
def _hcInd.treeSize : BDD._hcInd → Nat
  | .T => 1
  | .F => 1
  | .N _ ⟨hv, _, _⟩ ⟨lv, _, _⟩ => 1 + hv.treeSize + lv.treeSize

instance (priority := high) : SizeOf _hcInd where sizeOf := _hcInd.treeSize
instance (priority := high) : SizeOf BDD where sizeOf b := b.val.treeSize

@[simp] theorem _hcInd.treeSize_T : (.T : _hcInd).treeSize = 1 := rfl
@[simp] theorem _hcInd.treeSize_F : (.F : _hcInd).treeSize = 1 := rfl
@[simp] theorem _hcInd.treeSize_N (v : BDDVar) (h l : BDD) :
    _hcInd.treeSize (.N v h l) = 1 + h.val.treeSize + l.val.treeSize := by
  obtain ⟨_, _, _⟩ := h; obtain ⟨_, _, _⟩ := l; rfl

@[simp] theorem sizeOf_eq (b : BDD) : sizeOf b = b.val.treeSize := rfl

theorem _hcInd.treeSize_pos : ∀ x : _hcInd, 1 ≤ x.treeSize
  | .T | .F => by simp [_hcInd.treeSize]
  | .N _ ⟨_, _, _⟩ ⟨_, _, _⟩ => by simp [_hcInd.treeSize]; omega

theorem treeSize_pos (b : BDD) : 1 ≤ sizeOf b := b.val.treeSize_pos

/-! ### Instances -/

/-! #### On the Signature Type `BDD._hcInd` -/

/--
Comparison criteria:
- Sinks (`T` and `F`) are the bottom.
- Nodes are compared in the *reverse* order of variable order; i.e., the node
  closer to the root node is larger.
-/
instance : Ord _hcInd where
  compare x y := match x, y with
    | .N v _ _, .N v' _ _ => Ord.compare v' v
    | .N _ _ _, _ => .gt
    | _, .N _ _ _ => .lt
    | _, _ => .eq
instance : BEq _hcInd where
  beq
    | .T, .T | .F, .F => true
    | .N v h l, .N v' h' l' => v == v' && h == h' && l == l'
    | _, _ => false
instance : LT _hcInd := ltOfOrd
instance : LE _hcInd := leOfOrd

instance : Hashable _hcInd where
  hash b := match b with
    | .T => hash 1
    | .F => hash 0
    | .N v h l => mixHash (hash v) <|
                  mixHash (hash h) (hash l)

/-! #### On Hash-Consed Type `BDD` -/

instance : Ord BDD where
  compare := compareOn (·.val)
instance : LT BDD := ltOfOrd
instance : LE BDD := leOfOrd

/-! #### `toString` -/

mutual
  def _hcInd.toString : BDD._hcInd → String
    | .T => "T"
    | .F => "F"
    | .N v h l => s!"({v} {h.toString} {l.toString})"

  def toString : BDD → String
    | ⟨val, _, _⟩ => s!"{val.toString}"
end
instance : ToString BDD where toString := toString
instance : ToString _hcInd where toString := _hcInd.toString

/-! ### Hash-Consable -/

/-- A BDD is canonical if without isomorphic children.  Here we use the
efficient `=ₕ` comparison on children. -/
instance : HashConsable _hcInd where
  normalize b := match b with
    | .N _ h l => if h =ₕ l then h.val else b
    | _ => b

/-! ### Lawful Hash-Consable -/

open HashConsable in
instance : LawfulHashConsable _hcInd where
  r x y := normalize x = normalize y
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h h' => h.trans h'
  }
  recNorm x := match x with
    | .T | .F => True
    | .N _ h l => normalize (HC.val h) = HC.val h ∧
                  normalize (HC.val l) = HC.val l
  idem x hrecNorm := by
    match x with
    | .T => rfl
    | .F => rfl
    | .N v h l =>
      simp only [normalize] at hrecNorm
      obtain ⟨hnormH, hnormL⟩ := hrecNorm
      -- Manually split on h =ₕ l before simp unfolds normalize
      by_cases heq : h =ₕ l
      · simp only [normalize, heq, ↓reduceIte]
        exact hnormH
      · simp only [normalize, heq, ↓reduceIte]
  dec x y := Iff.rfl

/-! ### Assignments and Fold -/

abbrev BDDVarAsg (α : Type) := Nat → α

def fold {α : Type} (ρ : BDDVarAsg α)
    (baseT baseF : α) (step : α → α → α → α) (b : BDD) : α :=
  hmatch b with
  | .T => baseT
  | .F => baseF
  | .N v h l =>
    step (ρ v.label) (h.fold ρ baseT baseF step)
                     (l.fold ρ baseT baseF step)

/-! ### Semantics -/

/-- Simple semantics as `Bool`, using unmemoized `fold`. -/
def bool (ρ : BDDVarAsg Bool) : BDD → Bool :=
  fold ρ true false (fun vb hb lb => if vb then hb else lb)

end BDD

end -- @[expose] public section
