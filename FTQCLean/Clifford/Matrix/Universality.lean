/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.Infinite

/-!
# Universality of Clifford plus any non-Clifford gate

The Clifford group together with any non-Clifford gate of determinant one generates a dense
subgroup of the special unitary group `SU(2^n)` (Theorem 6.9), for every number of qubits.

The proof separates two cases. If the group is infinite, its closure contains the rotations about
some Pauli matrix, and the theorem for Pauli rotations applies
(`FTQCLean.FT.Synthesis.Universality.Infinite`). A finite group that contains the Clifford unitaries
of determinant one contains no other unitary (`FTQCLean.Clifford.Matrix.Maximal`). Both are proved
for subgroups of `U(2^n)`; the phase extension of a closed subgroup of `SU(2^n)` is closed, which
gives the statement for `SU(2^n)`.

Source: Gottesman, Section 6.5 (Theorem 6.9, p. 107); Nebe, Rains and Sloane,
arXiv:math/0001038, Section 6.

## Main statements

* `Clifford.dense_specialUnitaryGroup`: Theorem 6.9 for subgroups of `SU(2^n)`.
* `Clifford.specialUnitaryGroup_subset_closure`: Theorem 6.9 for subgroups of `U(2^n)` whose
  elements have determinant one.
-/

open Matrix Universality

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase extension of a closed subgroup of `SU(2^n)` is closed: it is the image of a compact
set, the product of the unit circle and the subgroup. -/
theorem isClosed_phaseExt {K : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hK : IsClosed (K : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ))) :
    IsClosed (phaseExt K : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  have : CompactSpace (Matrix.specialUnitaryGroup (ι → F2) ℂ) := by
    suffices h : IsCompact {A | A ∈ Matrix.specialUnitaryGroup (ι → F2) ℂ} from
      isCompact_iff_compactSpace.mp h
    have hdet : IsClosed {A : Matrix (ι → F2) (ι → F2) ℂ | A.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    have hset : {A | A ∈ Matrix.specialUnitaryGroup (ι → F2) ℂ} =
        (Matrix.unitaryGroup (ι → F2) ℂ : Set _) ∩ {A | A.det = 1} :=
      Set.ext fun _ => Matrix.mem_specialUnitaryGroup_iff
    exact hset ▸ (EastinKnill.isCompact_unitaryGroup (ι → F2)).inter_right hdet
  let f : Metric.sphere (0 : ℂ) 1 × Matrix.specialUnitaryGroup (ι → F2) ℂ →
      Matrix.unitaryGroup (ι → F2) ℂ := fun p =>
    ⟨(p.1 : ℂ) • p.2.val, smul_mem_unitaryGroup (mem_sphere_zero_iff_norm.mp p.1.property)
      p.2.property.1⟩
  have hf : Continuous f := ((continuous_subtypeVal.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  have hset : (phaseExt K : Set (Matrix.unitaryGroup (ι → F2) ℂ)) = f '' (Set.univ ×ˢ K) := by
    ext W
    constructor
    · rintro ⟨μ, hμ, V, hV, hW⟩
      exact ⟨(⟨μ, mem_sphere_zero_iff_norm.mpr hμ⟩, V), ⟨trivial, hV⟩, Subtype.ext hW.symm⟩
    · rintro ⟨⟨μ, V⟩, ⟨-, hV⟩, rfl⟩
      exact ⟨μ, mem_sphere_zero_iff_norm.mp μ.property, V, hV, rfl⟩
  rw [hset]
  exact ((isCompact_univ.prod hK.isCompact).image hf).isClosed

/-- **Clifford plus any non-Clifford gate is universal** (Gottesman, Theorem 6.9, p. 107): a
subgroup of `SU(2^n)` that contains every Clifford unitary of determinant one and some unitary
outside the Clifford group is dense. -/
theorem dense_specialUnitaryGroup {G : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U, specialUnitaryToUnitary ι U ∈ Clifford ι → U ∈ G)
    (hne : ∃ U ∈ G, specialUnitaryToUnitary ι U ∉ Clifford ι) :
    Dense (G : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) := by
  have hCK : ∀ U, specialUnitaryToUnitary ι U ∈ Clifford ι → U ∈ G.topologicalClosure :=
    fun U hU => G.le_topologicalClosure (hC U hU)
  obtain ⟨V, hV, hVC⟩ := hne
  have hdense := UniversalityInfinite.dense_of_clifford_le (clifford_le_phaseExt hCK) fun h =>
    hVC (h ⟨1, norm_one, V, G.le_topologicalClosure hV, (one_smul ℂ _).symm⟩)
  have huniv := (isClosed_phaseExt G.isClosed_topologicalClosure).closure_eq.symm.trans
    hdense.closure_eq
  intro W
  exact mem_of_mem_phaseExt hCK (Set.eq_univ_iff_forall.mp huniv (specialUnitaryToUnitary ι W))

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
  intro W hW
  let G' := G.comap (specialUnitaryToUnitary ι)
  obtain ⟨V, hV, hVC⟩ := hne
  have hdense : Dense (G' : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) :=
    dense_specialUnitaryGroup
      (fun U hU => hC _ hU (Matrix.mem_specialUnitaryGroup_iff.1 U.property).2)
      ⟨⟨V.val, Matrix.mem_specialUnitaryGroup_iff.2 ⟨V.property, hG V hV⟩⟩, hV, hVC⟩
  refine closure_mono ?_
    (image_closure_subset_closure_image continuous_subtypeVal ⟨⟨W, hW⟩, hdense _, rfl⟩)
  rintro _ ⟨U, hU, rfl⟩
  exact ⟨specialUnitaryToUnitary ι U, hU, rfl⟩

end Clifford
