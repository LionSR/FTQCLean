/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group
import Mathlib.Topology.Instances.Matrix

/-!
# Universality of Clifford plus any non-Clifford gate

The Clifford group together with any non-Clifford gate of determinant one generates a dense
subgroup of the special unitary group `SU(2^n)` (Theorem 6.9). This file stays in the frontier
library as a target statement.

Source: Gottesman, Section 6.5 (Theorem 6.9, p. 107).

## Main statements

* `Clifford.specialUnitaryGroup_subset_closure`: Theorem 6.9.
-/

open Matrix

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- SKEL unit=clifford.matrix.universality size=XL route=not planned. The proof needs: the Clifford
--   group modulo phases is a maximal finite subgroup of the projective unitary group, and a
--   closed infinite subgroup of `SU(2^n)` containing it is everything (Nebe, Rains, Sloane); for
--   one qubit it follows from the classification of closed subgroups of `SU(2)`. State only
/-- A group of unitaries of determinant one that contains every Clifford unitary of determinant
one and some unitary outside the Clifford group is dense in the special unitary group: every
unitary of determinant one is a limit of elements of the group (Gottesman, Theorem 6.9,
p. 107).

**Book ambiguity:** the book writes `Ĉ_n ⊂ G ⊆ SU(2^n)` and `G ≠ Ĉ_n`, although `Ĉ_n` is a
quotient of the Clifford group and not a subgroup of `SU(2^n)`. The reading formalized here: `G`
contains the Clifford unitaries of determinant one (which map onto `Ĉ_n`) and an element that
is not in the Clifford group. -/
theorem specialUnitaryGroup_subset_closure {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hne : ∃ U ∈ G, U ∉ Clifford ι) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) := by
  sorry

end Clifford
