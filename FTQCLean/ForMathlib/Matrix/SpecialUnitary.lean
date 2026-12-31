/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# The special unitary group as a compact group

* `Matrix.specialUnitaryGroup.isCompact`: `SU(n)` is compact; with the instances
  `IsTopologicalGroup` and `CompactSpace` it is a compact group.
* `Matrix.smul_mem_unitaryGroup`: a phase multiple of a unitary matrix is unitary.
* `Matrix.exists_phase_mem_specialUnitaryGroup`: a unitary matrix is a phase times a
  special unitary one.
-/

open Matrix

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp]
theorem coe_inv (A : specialUnitaryGroup n ℂ) :
    ((A⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = star (A : Matrix n n ℂ) := by
  rw [← star_eq_inv]
  rfl

instance : ContinuousInv (specialUnitaryGroup n ℂ) where
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    have h : ((↑) ∘ fun A : specialUnitaryGroup n ℂ => A⁻¹) =
        fun A : specialUnitaryGroup n ℂ => star (A : Matrix n n ℂ) := by
      funext A
      exact coe_inv A
    rw [h]
    exact continuous_subtypeVal.star

instance : IsTopologicalGroup (specialUnitaryGroup n ℂ) where

/-- `SU(n)` is closed in the matrices: it is cut out by `U U† = U† U = 1` and `det U = 1`. -/
theorem isClosed : IsClosed (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have h : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) =
      (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) ∩ (fun A : Matrix n n ℂ => A.det) ⁻¹' {1} := by
    ext A
    exact mem_specialUnitaryGroup_iff
  rw [h]
  exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- **`SU(n)` is compact**: it is closed, and the entries of a unitary matrix are bounded by
`1`. -/
theorem isCompact : IsCompact (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset isClosed fun A hA i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 hA).1 i j

instance : CompactSpace (specialUnitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.1 isCompact

end Matrix.specialUnitaryGroup

/-- A phase multiple of a unitary matrix is unitary. -/
theorem Matrix.smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {μ : ℂ}
    (hμ : ‖μ‖ = 1) {A : Matrix n n ℂ} (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    μ • A ∈ Matrix.unitaryGroup n ℂ :=
  Unitary.smul_mem_of_mem (by
    rw [Unitary.mem_iff_star_mul_self, Complex.star_def, Complex.conj_mul', hμ]; simp) hA

/-- Every unitary is a global phase times a special unitary: for `U ∈ U(n)` (`n` nonempty) there
is `μ` with `|μ| = 1` and `μ⁻¹ U ∈ SU(n)`, an `n`-th root of `det U`. -/
theorem Matrix.exists_phase_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (U : Matrix.unitaryGroup n ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ⁻¹ • (U : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hdet : ‖(U : Matrix n n ℂ).det‖ = 1 :=
    CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.property)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix n n ℂ).det hpos
  have hμn : ‖μ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').1 (by rw [← norm_pow, hμ, hdet])
  refine ⟨μ, hμn, Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.smul_mem_unitaryGroup (by rw [norm_inv, hμn, inv_one]) U.property, ?_⟩⟩
  rw [Matrix.det_smul, inv_pow, hμ, inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [hdet]))]
