/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Clifford.Matrix.Gates
import Mathlib.Topology.Instances.Matrix

/-!
# Generation of the Clifford group, global phases and universality

Every Clifford unitary is a product of Hadamard gates, phase gates, controlled-NOT gates and a
phase (Theorem 6.8), and the Clifford group together with any other gate is universal
(Theorem 6.9).

Phases. The phase in Theorem 6.8 cannot be omitted, and the scalar matrices that the gates
themselves generate depend on the normalization of the phase gate. With the book's
`R_{π/4} = diag(e^{-iπ/4}, e^{iπ/4})`, of determinant one: `(R_{π/4})^2 = -i Z` and
`(R_{π/4} H)^3 = -i`, a fourth root of unity. With the gate `diag(1, i) = e^{iπ/4} R_{π/4}`
common elsewhere: `(diag(1, i) H)^3 = e^{iπ/4}`, a primitive eighth root of unity.

Source: Gottesman, Sections 6.3 and 6.5.

## Main definitions

* `Clifford.gateSet ι`: the Hadamard, phase and controlled-NOT gates in the unitary group.

## Main statements

* `Clifford.phaseGate_mul_phaseGate`, `Clifford.phaseGate_mul_hadamard_pow_three`,
  `Clifford.smul_phaseGate_mul_hadamard_pow_three`: the phases.
* `Clifford.closure_gateSet_le`, `Clifford.exists_smul_mem_closure_gateSet`: Theorem 6.8.
* `Clifford.specialUnitaryGroup_subset_closure`: Theorem 6.9.
-/

open Matrix

namespace Clifford

open Pauli

section Phases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Global phases -/

private theorem exp_pi_div_two_mul_I :
    Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
  rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem exp_neg_pi_div_two_mul_I :
    Complex.exp (-(Real.pi / 2 : ℂ) * Complex.I) = -Complex.I := by
  rw [show -(Real.pi / 2 : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private theorem exp_pi_div_four_mul_I :
    Complex.exp ((Real.pi / 4 : ℂ) * Complex.I) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I) := by
  rw [show (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem exp_neg_pi_div_four_mul_I :
    Complex.exp (-(Real.pi / 4 : ℂ) * Complex.I) =
      ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I) := by
  rw [show -(Real.pi / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- The square of the phase gate is `-i Z`.

**Book erratum:** the proof of Theorem 6.8 (p. 100) says `Z = (R_{π/4})^2`. With the book's
definition of `R_{π/4}` the correct identity is `Z = i (R_{π/4})^2`. -/
theorem phaseGate_mul_phaseGate (j : ι) :
    phaseGate j * phaseGate j = (-Complex.I) • toMatrix (Z j) := by
  have hrot : Qubit.rot (Real.pi / 4) * Qubit.rot (Real.pi / 4) =
      (-Complex.I) • Matrix.diagonal (fun a : F2 => (-1 : ℂ) ^ a.val) := by
    rw [Qubit.rot, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext a
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [← Complex.exp_add]
      have h : (-1 : ℂ) ^ ((0 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I +
          (-1 : ℂ) ^ ((0 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I =
          -(Real.pi / 2 : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ (0 + 1) * ↑(Real.pi / 4) * Complex.I +
          (-1 : ℂ) ^ (0 + 1) * ↑(Real.pi / 4) * Complex.I = _
        push_cast; ring
      rw [h, exp_neg_pi_div_two_mul_I]
      simp
    · rw [← Complex.exp_add]
      have h : (-1 : ℂ) ^ ((1 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I +
          (-1 : ℂ) ^ ((1 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I =
          (Real.pi / 2 : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ (1 + 1) * ↑(Real.pi / 4) * Complex.I +
          (-1 : ℂ) ^ (1 + 1) * ↑(Real.pi / 4) * Complex.I = _
        push_cast; ring
      rw [h, exp_pi_div_two_mul_I]
      simp [show (1 : F2).val = 1 from rfl]
  rw [phaseGate, rot, Qubit.onSite_mul, hrot, Qubit.onSite, Matrix.piKron_update_smul]
  congr 1
  ext t s
  rw [Matrix.piKron_update_apply, toMatrix_Z_apply]
  by_cases hts : t = s
  · subst hts
    simp
  · simp only [hts, ite_false]
    by_cases htj : t j = s j
    · have hex : ∃ i ∈ ({j}ᶜ : Finset ι), t i ≠ s i := by
        by_contra h
        push Not at h
        apply hts
        funext i
        by_cases hij : i = j
        · exact hij ▸ htj
        · exact h i (by simpa using hij)
      obtain ⟨i, hi, hti⟩ := hex
      rw [Finset.prod_eq_zero hi (by simp [hti]), mul_zero]
    · simp [htj]

/-- `(R_{π/4} H)^3 = -i`: the phase gate and the Hadamard gate generate the fourth roots of
unity as global phases. -/
theorem phaseGate_mul_hadamard_pow_three (j : ι) :
    (phaseGate j * hadamard j) ^ 3 = (-Complex.I) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  let A : Matrix F2 F2 ℂ := Matrix.of fun a b : F2 =>
    if a = 0 then (1 - Complex.I) / 2 else (-1 : ℂ) ^ b.val * ((1 + Complex.I) / 2)
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hA : Qubit.rot (Real.pi / 4) * Qubit.hadamard = A := by
    rw [Qubit.rot, Qubit.hadamard]
    ext a b
    rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · have h : (-1 : ℂ) ^ ((0 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I =
          -(Real.pi / 4 : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ (0 + 1) * ↑(Real.pi / 4) * Complex.I = _
        push_cast; ring
      rw [h, exp_neg_pi_div_four_mul_I]
      simp only [A, Matrix.of_apply, ite_true, show (0 : F2).val = 0 from rfl, zero_mul, pow_zero,
        mul_one]
      field_simp [hsqrt]
    · have h : (-1 : ℂ) ^ ((1 : F2).val + 1) * ↑(Real.pi / 4) * Complex.I =
          (Real.pi / 4 : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ (1 + 1) * ↑(Real.pi / 4) * Complex.I = _
        push_cast; ring
      rw [h, exp_pi_div_four_mul_I]
      simp only [A, Matrix.of_apply, one_ne_zero, ite_false, show (1 : F2).val = 1 from rfl,
        one_mul]
      field_simp [hsqrt]
  have hsum : ∀ f : F2 → ℂ, ∑ i : F2, f i = f 0 + f 1 := fun f => by
    rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have hA3 : A ^ 3 = (-Complex.I) • (1 : Matrix F2 F2 ℂ) := by
    rw [pow_succ, pow_two]
    ext a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      apply Complex.ext <;>
      simp [A, Matrix.mul_apply, hsum, show (1 : F2).val = 1 from rfl] <;>
      norm_num
  rw [phaseGate, rot, hadamard, Qubit.onSite_mul, hA, pow_succ, pow_two,
    Qubit.onSite_mul, Qubit.onSite_mul, ← pow_two, ← pow_succ, hA3,
    Qubit.onSite, Matrix.piKron_update_smul]
  change (-Complex.I) • Qubit.onSite j (1 : Matrix F2 F2 ℂ) = _
  rw [Qubit.onSite_one]

/-- With the normalization `diag(1, i) = e^{iπ/4} R_{π/4}` of the phase gate,
`(diag(1, i) H)^3 = e^{iπ/4}`: the gates `diag(1, i)` and `H` generate the eighth roots of unity
as global phases. -/
theorem smul_phaseGate_mul_hadamard_pow_three (j : ι) :
    ((Complex.exp (Real.pi / 4 * Complex.I) • phaseGate j) * hadamard j) ^ 3 =
      Complex.exp (Real.pi / 4 * Complex.I) • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [Matrix.smul_mul, smul_pow, phaseGate_mul_hadamard_pow_three, smul_smul]
  congr 1
  rw [← exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Phases

/-! ### Generation and universality -/

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Hadamard gates, the phase gates `R_{π/4}` and the controlled-NOT gates on the register
`ι`, as a set of unitaries (Gottesman, Theorem 6.8, p. 100). -/
def gateSet : Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
  {V | (∃ j, (V : Matrix (ι → F2) (ι → F2) ℂ) = hadamard j) ∨
    (∃ j, (V : Matrix (ι → F2) (ι → F2) ℂ) = phaseGate j) ∨
    ∃ c t, c ≠ t ∧ (V : Matrix (ι → F2) (ι → F2) ℂ) = cnot c t}

variable {ι}

/-- The generating gates are in the Clifford group. -/
theorem closure_gateSet_le : Subgroup.closure (gateSet ι) ≤ Clifford ι := by
  rw [Subgroup.closure_le]
  rintro V (⟨j, hV⟩ | ⟨j, hV⟩ | ⟨c, t, hct, hV⟩)
  · exact (exists_conjAut_eq_of_forall_mul_eq V.2 (PauliAut.hadamard j)
      (by simpa [hV] using hadamard_mul_toMatrix j)).1
  · exact (exists_conjAut_eq_of_forall_mul_eq V.2 (PauliAut.phaseGate j)
      (by simpa [hV] using phaseGate_mul_toMatrix j)).1
  · exact (exists_conjAut_eq_of_forall_mul_eq V.2 (PauliAut.cnot c t hct)
      (by simpa [hV] using cnot_mul_toMatrix c t hct)).1

/-- Every Clifford unitary is a product of Hadamard gates, phase gates `R_{π/4}`, controlled-NOT
gates and a phase (Gottesman, Theorem 6.8, p. 100). The phase cannot be omitted: the group
generated by the gates is countable, while the Clifford group contains all phases. -/
theorem exists_smul_mem_closure_gateSet (U : Clifford ι) :
    ∃ c : ℂ, ∃ V ∈ Subgroup.closure (gateSet ι),
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
        c • (V : Matrix (ι → F2) (ι → F2) ℂ) := by
  have hsurj : ∀ φ ∈ Subgroup.closure (PauliAut.gateSet ι),
      ∃ V : Matrix.unitaryGroup (ι → F2) ℂ, ∃ hV : V ∈ Subgroup.closure (gateSet ι),
        conjAut ⟨V, closure_gateSet_le hV⟩ = φ := by
    intro φ hφ
    induction hφ using Subgroup.closure_induction with
    | mem ψ hψ =>
      rcases hψ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, hct, rfl⟩
      · refine ⟨⟨hadamard j, hadamard_mem_unitaryGroup j⟩,
          Subgroup.subset_closure (Or.inl ⟨j, rfl⟩), ?_⟩
        exact (exists_conjAut_eq_of_forall_mul_eq (hadamard_mem_unitaryGroup j)
          (PauliAut.hadamard j) (hadamard_mul_toMatrix j)).2
      · refine ⟨⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩,
          Subgroup.subset_closure (Or.inr (Or.inl ⟨j, rfl⟩)), ?_⟩
        exact (exists_conjAut_eq_of_forall_mul_eq (rot_mem_unitaryGroup (Real.pi / 4) j)
          (PauliAut.phaseGate j) (phaseGate_mul_toMatrix j)).2
      · refine ⟨⟨cnot c t, cnot_mem_unitaryGroup hct⟩,
          Subgroup.subset_closure (Or.inr (Or.inr ⟨c, t, hct, rfl⟩)), ?_⟩
        exact (exists_conjAut_eq_of_forall_mul_eq (cnot_mem_unitaryGroup hct)
          (PauliAut.cnot c t hct) (cnot_mul_toMatrix c t hct)).2
    | one =>
      exact ⟨1, one_mem _, map_one conjAut⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨Vx, hVx, hx⟩ := ihx
      obtain ⟨Vy, hVy, hy⟩ := ihy
      exact ⟨Vx * Vy, mul_mem hVx hVy, by
        change conjAut (⟨Vx, closure_gateSet_le hVx⟩ * ⟨Vy, closure_gateSet_le hVy⟩) = x * y
        rw [map_mul, hx, hy]⟩
    | inv x _ ihx =>
      obtain ⟨Vx, hVx, hx⟩ := ihx
      exact ⟨Vx⁻¹, inv_mem hVx, by
        change conjAut (⟨Vx, closure_gateSet_le hVx⟩⁻¹) = x⁻¹
        rw [map_inv, hx]⟩
  have hmem : conjAut U ∈ Subgroup.closure (PauliAut.gateSet ι) := by
    rw [PauliAut.closure_gateSet]
    exact Subgroup.mem_top _
  obtain ⟨V, hV, hconj⟩ := hsurj (conjAut U) hmem
  let V' : Clifford ι := ⟨V, closure_gateSet_le hV⟩
  have hker : U * V'⁻¹ ∈ (conjAut (ι := ι)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hconj, mul_inv_cancel]
  obtain ⟨c, hc⟩ := mem_ker_conjAut.1 hker
  refine ⟨c, V, hV, ?_⟩
  have hUV : ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      (((U * V'⁻¹ : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ) :
        Matrix (ι → F2) (ι → F2) ℂ) * (V : Matrix (ι → F2) (ι → F2) ℂ) := by
    have hU : (U : Matrix.unitaryGroup (ι → F2) ℂ) =
        (U : Matrix.unitaryGroup (ι → F2) ℂ) * V⁻¹ * V := (inv_mul_cancel_right _ _).symm
    exact congrArg Subtype.val hU
  rw [hUV, hc, Matrix.smul_mul, Matrix.one_mul]

-- SKEL unit=clifford.matrix.generation size=XL route=not planned. The proof needs: the Clifford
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
