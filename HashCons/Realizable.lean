/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

@[expose] public section

namespace HashCons

/--
The realizability type class, read as "α realizes β under σ".

Note that given the hash-consing table we are able to infer the hash-consed
type.
-/
class Realizable (α : outParam Type) (β : Type) (σ : Type) [LE σ] where
  rel : σ → α → β → Prop
  mono : ∀ {s s' : σ}, s ≤ s' → ∀ {a b}, rel s a b → rel s' a b

scoped syntax:50 term " ⊩[" term "] " term:51 : term
scoped macro_rules | `($a ⊩[$s] $b) => `(Realizable.rel $s $a $b)

end HashCons

end -- @[expose] public section
