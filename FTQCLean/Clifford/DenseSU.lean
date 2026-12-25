/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.DenseDiagonal
/-!
# Theorem 6.9 in the special unitary group

Gottesman states Theorem 6.9 for groups of gates of determinant one: if `G ⊆ SU(2^n)` contains
the Clifford gates of determinant one and a gate outside the Clifford group, then `G` is dense
in `SU(2^n)`. The library proves its cases in the unitary group, for groups that contain the
whole Clifford group (which contains all phases). This file passes from one form to the other:
the group `phaseSat G` of the phase multiples of the elements of `G` contains the Clifford
group, and if it is dense in `U(2^n)` then every unitary of determinant one is a limit of
elements of `G`. This gives the book's form of the theorem

* on one qubit (the full statement of the book for `n = 1`),
* on any register, for a group that is infinite modulo phases and for a diagonal extra gate,
* on any register whose Clifford group is maximal among the groups that are finite modulo
  phases (`UniversalityInfinite.CliffordMaximal`, proved for every register in
  `FTQCLean.Clifford.Maximal`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107.

## Main definitions

* `CliffordDense.phaseSat`: the phase multiples of the elements of a group of unitaries.

## Main statements

* `CliffordDense.specialUnitaryGroup_subset_closure_of_dense_phaseSat`: from the unitary group
  to the special unitary group.
* `CliffordDense.specialUnitaryGroup_subset_closure_of_unique`: Theorem 6.9 for one qubit.
* `CliffordDense.specialUnitaryGroup_subset_closure_of_not_finiteModPhases`,
  `CliffordDense.specialUnitaryGroup_subset_closure_of_diagonal`: Theorem 6.9 for groups that
  are infinite modulo phases and for a diagonal extra gate.
* `CliffordDense.specialUnitaryGroup_subset_closure_of_cliffordMaximal`: Theorem 6.9 from the
  maximality of the Clifford group.
-/

open Matrix ClosedSubgroupTangent UniversalityInfinite Filter Topology

namespace CliffordDense

section PhaseSat

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The phase saturation of a group `G` of unitaries: all `μ • W` with `|μ| = 1`, `W ∈ G`. -/
def phaseSat (G : Subgroup (Matrix.unitaryGroup n ℂ)) : Subgroup (Matrix.unitaryGroup n ℂ) where
  carrier := {W | ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ W' ∈ G, (W : Matrix n n ℂ) = μ • (W' : Matrix n n ℂ)}
  mul_mem' := by
    rintro W V ⟨μ, hμ, W', hW', hW⟩ ⟨ν, hν, V', hV', hV⟩
    refine ⟨μ * ν, by rw [norm_mul, hμ, hν, one_mul], W' * V', G.mul_mem hW' hV', ?_⟩
    change (W : Matrix n n ℂ) * V = (μ * ν) • (W'.val * V'.val)
    rw [hW, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  one_mem' := ⟨1, norm_one, 1, G.one_mem, by simp⟩
  inv_mem' := by
    rintro W ⟨μ, hμ, W', hW', hW⟩
    refine ⟨star μ, by rw [norm_star, hμ], W'⁻¹, G.inv_mem hW', ?_⟩
    change star (W : Matrix n n ℂ) = star μ • star W'.val
    rw [hW, StarModule.star_smul]

theorem le_phaseSat (G : Subgroup (Matrix.unitaryGroup n ℂ)) : G ≤ phaseSat G := fun W hW =>
  ⟨1, norm_one, W, hW, (one_smul ℂ _).symm⟩

/-- The phase saturation of a group that is infinite modulo phases is infinite modulo
phases. -/
theorem not_finiteModPhases_phaseSat {G : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hG : ¬ FiniteModPhases (G : Set (Matrix.unitaryGroup n ℂ))) :
    ¬ FiniteModPhases (phaseSat G : Set (Matrix.unitaryGroup n ℂ)) := fun ⟨F, hF⟩ =>
  hG ⟨F, fun g hg => hF g (le_phaseSat G hg)⟩

end PhaseSat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `G` contains the Clifford unitaries of determinant one, its phase saturation contains
the Clifford group. -/
theorem clifford_le_phaseSat {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G) :
    Clifford ι ≤ phaseSat G := by
  intro C hCmem
  obtain ⟨μ, hμ, hsu⟩ := SolovayKitaev.exists_phase_mem_specialUnitaryGroup C
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hsu' := Matrix.mem_specialUnitaryGroup_iff.mp hsu
  refine ⟨μ, hμ, ⟨μ⁻¹ • C.val, hsu'.1⟩, hC _ (Universality.smul_mem_clifford hCmem rfl) hsu'.2, ?_⟩
  change (C : Matrix (ι → F2) (ι → F2) ℂ) = μ • μ⁻¹ • (C : Matrix (ι → F2) (ι → F2) ℂ)
  rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]

/-- **From the unitary group to the special unitary group.** Let `G` consist of unitaries of
determinant one and contain the Clifford unitaries of determinant one. If the phase saturation
of `G` is dense in the unitary group, every unitary of determinant one is a limit of elements
of `G`. -/
theorem specialUnitaryGroup_subset_closure_of_dense_phaseSat
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hd : Dense (phaseSat G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) := by
  intro W hW
  obtain ⟨hWu, hWdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hW
  obtain ⟨u, hu, hut⟩ : ∃ u : ℕ → Matrix.unitaryGroup (ι → F2) ℂ, (∀ k, u k ∈ phaseSat G) ∧
      Tendsto u atTop (𝓝 ⟨W, hWu⟩) := by
    open scoped Matrix.Norms.L2Operator in
    exact mem_closure_iff_seq_limit.mp (hd _)
  have hu' : ∀ k, ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ g ∈ G,
      ((u k : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        μ • (g : Matrix (ι → F2) (ι → F2) ℂ) := hu
  choose μ hμ g hg hug using hu'
  obtain ⟨ν, hν, φ, hφm, hφ⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq
    fun k => mem_sphere_zero_iff_norm.mpr (hμ k)
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hν]; norm_num)
  have huW : Tendsto (fun k => ((u (φ k) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ)) atTop (𝓝 W) :=
    ((continuous_subtypeVal.tendsto _).comp hut).comp hφm.tendsto_atTop
  have hνN : ν ^ Fintype.card (ι → F2) = 1 := by
    refine tendsto_nhds_unique (hφ.pow _) ?_
    rw [← hWdet]
    refine ((continuous_id.matrix_det.tendsto W).comp huW).congr fun k => ?_
    simp only [Function.comp_apply, id, hug, Matrix.det_smul, hG _ (hg _), mul_one]
  have hP : ν • (1 : Matrix (ι → F2) (ι → F2) ℂ) ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.star_def, Complex.mul_conj',
      mem_sphere_zero_iff_norm.mp hν]
    simp
  have hPG : (⟨ν • 1, hP⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ G :=
    hC _ (Universality.phase_mem_clifford rfl) (by
      change (ν • (1 : Matrix (ι → F2) (ι → F2) ℂ)).det = 1
      rw [Matrix.det_smul, Matrix.det_one, mul_one, hνN])
  have hlim := (tendsto_const_nhds (x := ν)).mul (hφ.inv₀ hν0) |>.smul huW
  rw [mul_inv_cancel₀ hν0, one_smul] at hlim
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k =>
    ⟨_, G.mul_mem hPG (hg (φ k)), ?_⟩)
  have hμ0 : μ (φ k) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hμ]; norm_num)
  change (ν • (1 : Matrix (ι → F2) (ι → F2) ℂ)) * (g (φ k) : Matrix (ι → F2) (ι → F2) ℂ) = _
  rw [Function.comp_apply, hug, smul_smul, Matrix.smul_mul, Matrix.one_mul, mul_assoc,
    inv_mul_cancel₀ hμ0, mul_one]

/-- **Gottesman, Theorem 6.9, for groups that are infinite modulo phases**, in the special
unitary group: a group of unitaries of determinant one that contains the Clifford unitaries of
determinant one and is not covered by finitely many phase classes is dense in `SU(2^n)`. -/
theorem specialUnitaryGroup_subset_closure_of_not_finiteModPhases
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hinf : ¬ FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :=
  specialUnitaryGroup_subset_closure_of_dense_phaseSat hG hC
    (dense_of_clifford_le_of_not_finiteModPhases (clifford_le_phaseSat hC)
      (not_finiteModPhases_phaseSat hinf))

/-- **Gottesman, Theorem 6.9, for a diagonal extra gate**, in the special unitary group, on any
number of qubits: a group of unitaries of determinant one that contains the Clifford unitaries
of determinant one and a diagonal unitary outside the Clifford group is dense in `SU(2^n)`. -/
theorem specialUnitaryGroup_subset_closure_of_diagonal
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) (hUC : U ∉ Clifford ι) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :=
  specialUnitaryGroup_subset_closure_of_dense_phaseSat hG hC
    (dense_of_clifford_le_of_diagonal (clifford_le_phaseSat hC) (le_phaseSat G hU) hd hUC)

/-- **Gottesman, Theorem 6.9, from the maximality of the Clifford group.** On a register whose
Clifford group is maximal among the groups that are finite modulo phases, a group of unitaries
of determinant one that contains the Clifford unitaries of determinant one and a unitary
outside the Clifford group is dense in `SU(2^n)`. The hypothesis `CliffordMaximal ι` is a
theorem of Nebe, Rains and Sloane, proved in `FTQCLean.Clifford.Maximal`. -/
theorem specialUnitaryGroup_subset_closure_of_cliffordMaximal (hmax : CliffordMaximal ι)
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hne : ∃ U ∈ G, U ∉ Clifford ι) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) := by
  obtain ⟨U, hU, hUC⟩ := hne
  exact specialUnitaryGroup_subset_closure_of_dense_phaseSat hG hC
    (dense_of_cliffordMaximal hmax (clifford_le_phaseSat hC)
      fun h => hUC (h (le_phaseSat G hU)))

/-- **Gottesman, Theorem 6.9, for one qubit**, in the form of the book: a group of unitaries of
determinant one on one qubit that contains the Clifford unitaries of determinant one and a
unitary outside the Clifford group is dense in `SU(2)`. -/
theorem specialUnitaryGroup_subset_closure_of_unique [Unique ι]
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : ∀ U ∈ G, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1)
    (hC : ∀ U ∈ Clifford ι, (U : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → U ∈ G)
    (hne : ∃ U ∈ G, U ∉ Clifford ι) :
    (Matrix.specialUnitaryGroup (ι → F2) ℂ : Set (Matrix (ι → F2) (ι → F2) ℂ)) ⊆
      closure ((fun U : Matrix.unitaryGroup (ι → F2) ℂ => (U : Matrix (ι → F2) (ι → F2) ℂ)) ''
        (G : Set (Matrix.unitaryGroup (ι → F2) ℂ))) :=
  specialUnitaryGroup_subset_closure_of_cliffordMaximal cliffordMaximal_unique hG hC hne

end CliffordDense
