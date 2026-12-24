/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fin.Basic

/-!
# Fast kernel decisions over `Fin n`

`decide +kernel` on a statement `∀ i : Fin n, P i` goes through the instance `Nat.decidableBallLT`,
which the kernel reduces slowly: for the tables of the flag circuits, nested quantifiers over
`Fin 15`, `Fin 16` and `Fin 256` take seven seconds where the same test written with `List.all`
takes one. The scoped instance `FastDecide.decidableForallFin` decides `∀ i : Fin n, P i` by the
Boolean test `List.all` on `0, …, n - 1`; `open scoped FastDecide` turns it on in a file.

## Main definitions

* `FastDecide.decidableForallFin`: `∀ i : Fin n, P i`, decided on the list `0, …, n - 1`.
-/

namespace FastDecide

/-- Decide `∀ i : Fin n, P i` by the test `List.all` on `0, …, n - 1`. -/
scoped instance (priority := high) decidableForallFin {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] : Decidable (∀ i, P i) :=
  decidable_of_iff ((List.range n).all fun k => if h : k < n then decide (P ⟨k, h⟩) else true) (by
    simp only [List.all_eq_true, List.mem_range]
    exact ⟨fun h i => by simpa [i.isLt] using h i i.isLt, fun h k hk => by simp [hk, h]⟩)

end FastDecide
