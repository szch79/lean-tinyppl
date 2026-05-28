/-
SPDX-FileCopyrightText: 2026 Mingtong Lin
SPDX-License-Identifier: MIT
-/

module

@[expose] public section

namespace HashCons

/--
Name for the underlying inductive type.
-/
def _rawTypeName := `_hcInd

/-
Extend WF tactics to substitute named patterns' equality proofs.
This is a complement to `hmatch`, which generates the equality proofs.

NOTE: we could've just extend `decreasing_tactic` instead and replace
`subst_vars` by `subst_eqs`, but I suppose extending
`decreasing_trivial` is preferred and more resistent to upstream
updates?
-/

macro_rules
  | `(tactic| decreasing_trivial) =>
    `(tactic| subst_eqs; (simp +arith -failIfUnchanged) <;> done)

macro_rules
  | `(tactic| decreasing_trivial) =>
    `(tactic| subst_eqs; omega)

end HashCons

end -- @[expose] public section
