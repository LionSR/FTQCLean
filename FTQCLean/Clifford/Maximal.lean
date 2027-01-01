/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.DenseSU
import FTQCLean.Clifford.MaximalReduction
import FTQCLean.FT.Synthesis.Universality.Infinite
import Mathlib.GroupTheory.Nilpotent
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Theorem 6.9 on every register, and steps of a second proof of maximality

The maximality of the Clifford group `C_n` among the subgroups of `U(2^n)` that are finite modulo
phases (Nebe, Rains and Sloane) is `UniversalityInfinite.cliffordMaximal`, proved in
`FTQCLean.Clifford.Matrix.Maximal` and `FTQCLean.FT.Synthesis.Universality.Infinite`. This file
deduces from it Theorem 6.9 of the book without any restriction on the extra gate: every group of
unitaries that strictly contains the Clifford group is dense.

The file also keeps the steps of a second argument for maximality, through a congruence kernel
(`FTQCLean.Clifford.MaximalReduction`): for `v ≠ 0` the rotation `r = exp(-iπ/4 σ_v)` is a
Clifford unitary of determinant one with `r² = -i σ_v` and `r² - 1 = √2 (r - √2)`
(`pauliRot_sq_sub_one`); the symplectic group `Sp(2n, F₂)` has no nontrivial normal `2`-subgroup
(`eq_bot_of_normal_of_isPGroup`); a normal `2`-subgroup containing these rotations consists of
phases times Pauli matrices (`exists_smul_sig_of_mem`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9 (p. 107); G. Nebe, E. M. Rains and N. J. A. Sloane, *The invariants of
the Clifford groups*, Des. Codes Cryptogr. 24 (2001), Theorem 6.5 (maximality).

## Main statements

* `CliffordMaximality.eq_bot_of_normal_of_isPGroup`: `Sp(2n, F₂)` has no nontrivial normal
  `2`-subgroup.
* `UniversalityInfinite.dense_of_clifford_lt`, `UniversalityInfinite.dense_clifford_sup_zpowers`,
  `UniversalityInfinite.eq_clifford_or_dense`: **Theorem 6.9** in the unitary group.

Theorem 6.9 in the special unitary group is `Clifford.specialUnitaryGroup_subset_closure` in
`FTQCLean.Clifford.Matrix.Universality`.
-/

open Matrix Pauli ClosedSubgroupTangent UniversalityInfinite UniversalityPauliRotation
open IsLocalRing Submodule

namespace CliffordMaximality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The symplectic group has no nontrivial normal 2-subgroup -/

/-- The binary symplectic group acts transitively on the nonzero vectors. -/
theorem exists_symplectic_mulVec_eq {v w : Symp ι F2} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ A : Matrix.symplecticGroup ι F2, (A : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v = w := by
  obtain ⟨f, hf, hfv⟩ := LinearMap.BilinForm.exists_isometry_apply_eq Symp.form_nondegenerate
    Symp.form_isAlt hv hw
  have hA : ∀ x, LinearMap.toMatrix' (f : Symp ι F2 →ₗ[F2] Symp ι F2) *ᵥ x = f x :=
    fun x ↦ LinearMap.toMatrix'_mulVec _ x
  exact ⟨⟨_, (Symp.mem_symplecticGroup_iff _).2 fun x y ↦ by rw [hA, hA]; exact hf x y⟩,
    (hA v).trans hfv⟩

/-- **The binary symplectic group has no nontrivial normal `2`-subgroup.** A `2`-group acting
linearly on `F₂^{2n}` fixes a nonzero vector; the vectors fixed by a normal subgroup form a
subset stable under the whole group, which is transitive on nonzero vectors. -/
theorem eq_bot_of_normal_of_isPGroup {H : Subgroup (Matrix.symplecticGroup ι F2)}
    (hn : H.Normal) (hH : IsPGroup 2 H) : H = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim _ _
  let _ : MulAction H (Symp ι F2) :=
    { smul := fun A v ↦ (A.val : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v
      one_smul := fun v ↦ Matrix.one_mulVec v
      mul_smul := fun A B v ↦ (Matrix.mulVec_mulVec v _ _).symm }
  have hsmul : ∀ (A : H) (v : Symp ι F2),
      A • v = (A.val : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v := fun _ _ ↦ rfl
  have hcard : 2 ∣ Nat.card (Symp ι F2) := by
    rw [Nat.card_eq_fintype_card]
    simp [Symp, ZMod.card]
  have h0 : (0 : Symp ι F2) ∈ MulAction.fixedPoints H (Symp ι F2) := fun A ↦ by
    rw [hsmul, Matrix.mulVec_zero]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv, hv0⟩ :=
    hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Symp ι F2) hcard h0
  have hfix : ∀ w : Symp ι F2, (h : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ w = w := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact Matrix.mulVec_zero _
    obtain ⟨A, hA⟩ := exists_symplectic_mulVec_eq hv0.symm hw
    have h1 := hv ⟨A⁻¹ * h * A⁻¹⁻¹, hn.conj_mem h hh A⁻¹⟩
    have h2 : h * A = A * (A⁻¹ * h * A⁻¹⁻¹) := by group
    have h3 := congrArg (fun B : Matrix.symplecticGroup ι F2 ↦
      (B : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v) h2
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at h3
    rw [hsmul] at h1
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at h1
    rw [h1, hA] at h3
    exact h3
  exact Subtype.ext (Matrix.ext_of_mulVec_single fun j ↦ by
    rw [hfix]; exact (Matrix.one_mulVec _).symm)

/-! ### Phases times Pauli matrices -/

/-- Every Pauli matrix is a phase times a Hermitian Pauli matrix `σ_v`. -/
theorem exists_smul_sig (Q : Pauli ι) :
    ∃ (c : ℂ) (v : Symp ι F2), toMatrix Q = c • sig v := by
  refine ⟨Complex.I ^ (Q.phase - (numY Q.toSymp : ZMod 4)).val, Q.toSymp, ?_⟩
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp Q]
  rw [sig, herm_eq_scalar_mul_ofSymp, map_mul, map_mul, toMatrix_scalar, toMatrix_scalar,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← phaseChar_apply,
    ← phaseChar_apply, ← phaseChar_apply, ← AddChar.map_add_eq_mul, sub_add_cancel]

/-- A unitary that conjugates every Hermitian Pauli matrix to a scalar multiple of a Hermitian
Pauli matrix is a Clifford unitary. -/
theorem mem_clifford_of_forall_mul_sig {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (h : ∀ v : Symp ι F2, ∃ (c : ℂ) (w : Symp ι F2),
      (U : Matrix (ι → F2) (ι → F2) ℂ) * sig v = c • sig w * U) : U ∈ Clifford ι := by
  rw [Clifford.mem_iff]
  have key : ∀ v : Symp ι F2, ∃ Q : Pauli ι,
      (U : Matrix (ι → F2) (ι → F2) ℂ) * sig v = toMatrix Q * U := by
    intro v
    obtain ⟨c, w, hw⟩ := h v
    have hc : c * c = 1 := by
      have h1 : (U : Matrix (ι → F2) (ι → F2) ℂ) = (c * c) • (U : Matrix (ι → F2) (ι → F2) ℂ) := by
        calc (U : Matrix (ι → F2) (ι → F2) ℂ) = U * sig v * sig v := by
              rw [Matrix.mul_assoc, sig_mul_self, Matrix.mul_one]
          _ = c • sig w * (c • sig w * U) := by rw [hw, Matrix.mul_assoc, hw]
          _ = (c * c) • U := by
              rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                ← Matrix.mul_assoc, sig_mul_self, Matrix.one_mul]
      have h2 := congrArg (· * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ) h1
      simp only [Matrix.smul_mul, Clifford.mul_conjTranspose_self] at h2
      simpa using (congrFun (congrFun h2 0) 0).symm
    rcases mul_self_eq_one_iff.mp hc with rfl | rfl
    · exact ⟨herm w, by rw [hw, one_smul]⟩
    · exact ⟨-herm w, by rw [hw, neg_one_smul, toMatrix_neg]⟩
  intro P
  obtain ⟨Q, hQ⟩ := key P.toSymp
  refine ⟨scalar (P.phase - (numY P.toSymp : ZMod 4)) * Q, ?_⟩
  have hP : P = scalar (P.phase - (numY P.toSymp : ZMod 4)) * herm P.toSymp := by
    rw [herm_eq_scalar_mul_ofSymp, ← mul_assoc, ← GenPauli.scalar_add, sub_add_cancel]
    exact GenPauli.eq_scalar_mul_ofSymp P
  conv_lhs => rw [hP]
  rw [map_mul, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hQ,
    Matrix.smul_mul, Matrix.mul_assoc, Clifford.mul_conjTranspose_self, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul]

/-! ### Rotations by Pauli matrices -/

/-- Rotations by the same Pauli matrix multiply by adding the angles. -/
theorem pauliRot_mul_pauliRot (a b : ℝ) (v : Symp ι F2) :
    pauliRot a (herm v) * pauliRot b (herm v) = pauliRot (a + b) (herm v) := by
  rw [pauliRot, pauliRot, pauliRot, smul_add_smul_mul (sig_mul_self v), Real.cos_add,
    Real.sin_add]
  push_cast
  congr 2
  · linear_combination (Complex.sin a * Complex.sin b) * Complex.I_mul_I
  · ring

/-- The rotation by the angle zero is the identity. -/
theorem pauliRot_zero (P : Pauli ι) : pauliRot 0 P = 1 := by
  simp [pauliRot]

/-- A Pauli matrix `σ_w` that anticommutes with `σ_v` inverts the rotations by `σ_v`. -/
theorem pauliRot_mul_sig {v w : Symp ι F2} (h : Symp.form v w = 1) (θ : ℝ) :
    pauliRot θ (herm v) * sig w = sig w * pauliRot (-θ) (herm v) := by
  have h1 : sig v * sig w = -(sig w * sig v) :=
    toMatrix_mul_eq_neg_iff.mpr (by rw [toSymp_herm, toSymp_herm, h])
  rw [pauliRot, pauliRot, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, h1,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Real.cos_neg, Real.sin_neg]
  congr 1
  rw [smul_neg, ← neg_smul]
  congr 1
  push_cast
  ring

/-- The rotations by a Pauli matrix other than `±1` have determinant one. -/
theorem det_pauliRot {v : Symp ι F2} (hv : v ≠ 0) (θ : ℝ) :
    (pauliRot θ (herm v)).det = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, Symp.form v w ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Symp.form_nondegenerate.1 v h)
  have hw1 : Symp.form v w = 1 := (F2.eq_zero_or_eq_one _).resolve_left hw
  have hsq : ∀ a : ℝ, (pauliRot a (herm v)).det * (pauliRot a (herm v)).det = 1 := by
    intro a
    have h1 : (pauliRot a (herm v)).det = (pauliRot (-a) (herm v)).det := by
      have h2 := congrArg Matrix.det (pauliRot_mul_sig hw1 a)
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h2
      refine mul_left_cancel₀ (fun h0 ↦ ?_) h2
      have h3 := congrArg Matrix.det (sig_mul_self w)
      rw [Matrix.det_mul, h0, Matrix.det_one, mul_zero] at h3
      exact zero_ne_one h3
    conv_lhs => arg 1; rw [h1]
    rw [← Matrix.det_mul, pauliRot_mul_pauliRot, neg_add_cancel, pauliRot_zero,
      Matrix.det_one]
  rw [← add_halves θ, ← pauliRot_mul_pauliRot, Matrix.det_mul, hsq]

/-- `exp(-iπ/4 σ_v)² = -i σ_v`. -/
theorem pauliRot_sq (v : Symp ι F2) :
    pauliRot (-(Real.pi / 4)) (herm v) * pauliRot (-(Real.pi / 4)) (herm v) =
      (-Complex.I) • sig v := by
  rw [pauliRot_mul_pauliRot, show -(Real.pi / 4) + -(Real.pi / 4) = -(Real.pi / 2) by ring,
    pauliRot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- `exp(-iπ/4 σ_v)² - 1 = √2 (exp(-iπ/4 σ_v) - √2)`. -/
theorem pauliRot_sq_sub_one (v : Symp ι F2) :
    pauliRot (-(Real.pi / 4)) (herm v) * pauliRot (-(Real.pi / 4)) (herm v) - 1 =
      ((√2 : ℝ) : ℂ) • (pauliRot (-(Real.pi / 4)) (herm v) - ((√2 : ℝ) : ℂ) • 1) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  rw [pauliRot_sq, pauliRot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, smul_sub, smul_add, smul_smul, smul_smul, smul_smul, h2]
  push_cast
  have h3 : ((√2 : ℝ) : ℂ) * (((√2 : ℝ) : ℂ) / 2) = 1 := by rw [← mul_div_assoc, h2]; norm_num
  have h4 : ((√2 : ℝ) : ℂ) * (Complex.I * -(((√2 : ℝ) : ℂ) / 2)) = -Complex.I := by
    linear_combination -Complex.I * h3
  rw [h3, h4, one_smul, show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  abel

/-- The rotation `exp(-iπ/4 σ_v)` is a Clifford unitary. -/
theorem pauliRot_mem_clifford (v : Symp ι F2) :
    (⟨pauliRot (-(Real.pi / 4)) (herm v), pauliRot_mem_unitaryGroup (isHermitian_herm v) _⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  refine mem_clifford_of_forall_mul_sig fun w ↦ ?_
  change ∃ (c : ℂ) (u : Symp ι F2), pauliRot (-(Real.pi / 4)) (herm v) * sig w =
    c • sig u * pauliRot (-(Real.pi / 4)) (herm v)
  rcases F2.eq_zero_or_eq_one (Symp.form v w) with h | h
  · refine ⟨1, w, ?_⟩
    have h1 : sig v * sig w = sig w * sig v :=
      toMatrix_mul_eq_iff.mpr (by rw [toSymp_herm, toSymp_herm, h])
    rw [one_smul, pauliRot, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul, h1,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨c, u, hu⟩ := exists_smul_sig (herm v * herm w)
    refine ⟨-Complex.I * c, u, ?_⟩
    have h1 := pauliRot_mul_sig h (Real.pi / 4)
    calc pauliRot (-(Real.pi / 4)) (herm v) * sig w
        = pauliRot (-(Real.pi / 4)) (herm v) * pauliRot (-(Real.pi / 4)) (herm v) *
            (pauliRot (Real.pi / 4) (herm v) * sig w) := by
          rw [pauliRot_mul_pauliRot, ← Matrix.mul_assoc, pauliRot_mul_pauliRot,
            neg_add_cancel_right]
      _ = (-Complex.I * c) • sig u * pauliRot (-(Real.pi / 4)) (herm v) := by
          rw [h1, pauliRot_sq, ← Matrix.mul_assoc, Matrix.smul_mul, ← map_mul, hu, smul_smul]

/-! ### Normal 2-subgroups of a group containing the Clifford group -/

/-- Every unitary is a phase times a unitary of determinant one. -/
theorem exists_phase_mul_det_eq_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (g : Matrix.unitaryGroup n ℂ) : ∃ (μ : ℂ) (z : Matrix.unitaryGroup n ℂ),
      (z : Matrix n n ℂ) = μ • 1 ∧
        ((z * g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ).det = 1 := by
  obtain ⟨μ, -, hsu⟩ := Matrix.exists_phase_mem_specialUnitaryGroup g
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hsu
  refine ⟨μ⁻¹, ⟨_, hU⟩ * g⁻¹, ?_, ?_⟩
  · change (μ⁻¹ • g.val) * g.valᴴ = μ⁻¹ • 1
    rw [Matrix.smul_mul, Matrix.mul_conjTranspose_of_mem_unitaryGroup g.property]
  · rw [inv_mul_cancel_right]
    exact hdet

/-- An element of a `2`-subgroup `K` of the unitary group that is a Clifford unitary is a phase
times a Pauli matrix, if `K` is normalized by the Clifford unitaries of determinant one: its
image in the symplectic group lies in a normal `2`-subgroup. -/
theorem exists_smul_sig_of_mem_clifford {K : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hK : IsPGroup 2 K)
    (hn : ∀ C ∈ Clifford ι, (C : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → ∀ k ∈ K, C * k * C⁻¹ ∈ K)
    {k : Matrix.unitaryGroup (ι → F2) ℂ} (hk : k ∈ K) (hkC : k ∈ Clifford ι) :
    ∃ (c : ℂ) (v : Symp ι F2), (k : Matrix (ι → F2) (ι → F2) ℂ) = c • sig v := by
  have hnormal : ((K.subgroupOf (Clifford ι)).map Clifford.toSymplectic).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨D, hD, rfl⟩ A
    obtain ⟨C, rfl⟩ := Clifford.toSymplectic_surjective A
    obtain ⟨μ, z, hz, hdet⟩ := exists_phase_mul_det_eq_one (C : Matrix.unitaryGroup (ι → F2) ℂ)
    set z' : Clifford ι := ⟨z, Universality.phase_mem_clifford hz⟩
    have hz' : Clifford.toSymplectic z' = 1 :=
      Clifford.mem_ker_toSymplectic.mpr ⟨μ, 1, hz.trans (by rw [map_one])⟩
    exact ⟨z' * C * D * (z' * C)⁻¹, hn _ (z' * C).property hdet _ hD, by
      rw [map_mul, map_mul, map_inv, map_mul, hz', one_mul]⟩
  have hp : IsPGroup 2 ((K.subgroupOf (Clifford ι)).map Clifford.toSymplectic) :=
    (hK.comap_subtype (K := Clifford ι)).map _
  have h1 : Clifford.toSymplectic (⟨k, hkC⟩ : Clifford ι) = 1 := by
    rw [← Subgroup.mem_bot, ← eq_bot_of_normal_of_isPGroup hnormal hp]
    exact ⟨⟨k, hkC⟩, hk, rfl⟩
  obtain ⟨c, Q, hQ⟩ := Clifford.mem_ker_toSymplectic.mp (MonoidHom.mem_ker.mpr h1)
  obtain ⟨c', v, hv⟩ := exists_smul_sig Q
  exact ⟨c * c', v, hQ.trans (by rw [hv, smul_smul])⟩

/-- If a unitary `g` conjugates each `-i σ_v`, `v ≠ 0`, to a scalar multiple of a Hermitian Pauli
matrix, it is a Clifford unitary. -/
theorem mem_clifford_of_forall_conj {g : Matrix.unitaryGroup (ι → F2) ℂ}
    (h : ∀ v : Symp ι F2, v ≠ 0 → ∃ (k : Matrix.unitaryGroup (ι → F2) ℂ) (c : ℂ) (w : Symp ι F2),
      (k : Matrix (ι → F2) (ι → F2) ℂ) = (-Complex.I) • sig v ∧
        ((g * k * g⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
          c • sig w) : g ∈ Clifford ι := by
  refine mem_clifford_of_forall_mul_sig fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨1, 0, by rw [sig, herm_zero, map_one, Matrix.mul_one, one_smul, Matrix.one_mul]⟩
  obtain ⟨k, c, w, hk, hc⟩ := h v hv
  refine ⟨Complex.I * c, w, ?_⟩
  have h1 : ((g * k : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      c • sig w * (g : Matrix (ι → F2) (ι → F2) ℂ) := by
    rw [← hc, ← Submonoid.coe_mul, inv_mul_cancel_right]
  have h2 : sig v = Complex.I • (k : Matrix (ι → F2) (ι → F2) ℂ) := by
    rw [hk, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [h2, Matrix.mul_smul, ← Submonoid.coe_mul, h1, ← Matrix.smul_mul, smul_smul]

/-- **A finite `2`-group normalized by the Clifford group and containing the Pauli matrices
consists of phases times Pauli matrices.** Let `K` be a finite `2`-subgroup of the unitary group
that contains `-i σ_v` for all `v ≠ 0` and is normalized by the Clifford unitaries of determinant
one. The Clifford unitaries in `K` are phases times Pauli matrices, so an element of `K` that
normalizes them is a Clifford unitary. A proper subgroup of the nilpotent group `K` is different
from its normalizer, so all of `K` consists of Clifford unitaries. -/
theorem exists_smul_sig_of_mem {K : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} [Finite K]
    (hK : IsPGroup 2 K)
    (hn : ∀ C ∈ Clifford ι, (C : Matrix (ι → F2) (ι → F2) ℂ).det = 1 → ∀ k ∈ K, C * k * C⁻¹ ∈ K)
    (hP : ∀ v : Symp ι F2, v ≠ 0 → ∃ k ∈ K,
      (k : Matrix (ι → F2) (ι → F2) ℂ) = (-Complex.I) • sig v)
    {k : Matrix.unitaryGroup (ι → F2) ℂ} (hk : k ∈ K) :
    ∃ (c : ℂ) (v : Symp ι F2), (k : Matrix (ι → F2) (ι → F2) ℂ) = c • sig v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent K := hK.isNilpotent
  have htop : (Clifford ι).subgroupOf K = ⊤ := by
    refine normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent _ (le_antisymm (fun g hg ↦ ?_)
        Subgroup.le_normalizer)
    refine mem_clifford_of_forall_conj fun v hv ↦ ?_
    obtain ⟨x, hx, hxv⟩ := hP v hv
    have hxC : x ∈ Clifford ι :=
      Universality.smul_mem_clifford (C := toUnitary (herm v)) (herm_mem_clifford v) hxv
    have hconj : (g : Matrix.unitaryGroup (ι → F2) ℂ) * x * (g : Matrix.unitaryGroup _ ℂ)⁻¹ ∈
        Clifford ι :=
      Subgroup.mem_subgroupOf.mp ((Subgroup.mem_normalizer_iff.mp hg ⟨x, hx⟩).mp hxC)
    obtain ⟨c, w, hw⟩ := exists_smul_sig_of_mem_clifford hK hn
      (K.mul_mem (K.mul_mem g.property hx) (K.inv_mem g.property)) hconj
    exact ⟨x, c, w, hxv, hw⟩
  exact exists_smul_sig_of_mem_clifford hK hn hk (Subgroup.subgroupOf_eq_top.mp htop hk)

/-! ### Maximality of the Clifford group -/

/-- A group of unitaries that is finite modulo phases has finitely many elements of determinant
one. -/
theorem finite_of_finiteModPhases {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup n ℂ)))
    (hdet : ∀ g ∈ G, (g : Matrix n n ℂ).det = 1) : Finite G := by
  obtain ⟨F, hF⟩ := hG
  have hroots : ∀ a : ℂ, {c : ℂ | c ^ Fintype.card n = a}.Finite := fun a ↦
    (Polynomial.nthRoots (Fintype.card n) a).toFinset.finite_toSet.subset fun c hc ↦ by
      simpa [Polynomial.mem_nthRoots Fintype.card_pos] using hc
  have hfin : (⋃ h ∈ (F : Set (Matrix.unitaryGroup n ℂ)),
      (fun c : ℂ ↦ c • (h : Matrix n n ℂ)) ''
        {c : ℂ | c ^ Fintype.card n = (h : Matrix n n ℂ).det⁻¹}).Finite :=
    F.finite_toSet.biUnion fun h _ ↦ (hroots _).image _
  refine Set.Finite.to_subtype ((hfin.preimage Subtype.val_injective.injOn).subset fun g hg ↦ ?_)
  obtain ⟨h, hh, c, hc⟩ := hF g hg
  have h1 := hdet g hg
  rw [hc, Matrix.det_smul] at h1
  exact Set.mem_biUnion hh ⟨c, eq_inv_of_mul_eq_one_left h1, hc.symm⟩

/-- The image in a group `G` of a normal subgroup of a subgroup `H` is stable under conjugation by
the elements of `H`. -/
theorem conj_mem_map_subtype {G : Type*} [Group G] {H : Subgroup G} {N : Subgroup H}
    (hN : N.Normal) {g k : G} (hg : g ∈ H) (hk : k ∈ N.map H.subtype) :
    g * k * g⁻¹ ∈ N.map H.subtype := by
  obtain ⟨k, hk, rfl⟩ := hk
  exact ⟨⟨g, hg⟩ * k * ⟨g, hg⟩⁻¹, hN.conj_mem k hk ⟨g, hg⟩, rfl⟩

/-- The representation of a group of unitaries by its matrices, as a homomorphism to the monoid of
matrices. -/
def matrixHom {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (Matrix.unitaryGroup n ℂ)) :
    G →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype

end CliffordMaximality

namespace UniversalityInfinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gottesman, Theorem 6.9**, on every finite register: every group of unitaries on `n` qubits
that strictly contains the Clifford group is dense in the unitary group `U(2^n)`. -/
theorem dense_of_clifford_lt {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : Clifford ι < G) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_cliffordMaximal (cliffordMaximal ι) hG.le hG.not_ge

/-- **The Clifford group together with any gate outside it is universal** (Gottesman,
Theorem 6.9): for a unitary `U` on `n` qubits that is not a Clifford unitary, the group generated
by the Clifford group and `U` is dense in `U(2^n)`. -/
theorem dense_clifford_sup_zpowers {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∉ Clifford ι) :
    Dense ((Clifford ι ⊔ Subgroup.zpowers U : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)) :
      Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_cliffordMaximal (cliffordMaximal ι) le_sup_left fun h ↦
    hU (h (le_sup_right (a := Clifford ι) (Subgroup.mem_zpowers U)))

/-- **Every subgroup of `U(2^n)` that contains the Clifford group is the Clifford group or
dense.** -/
theorem eq_clifford_or_dense {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hG : Clifford ι ≤ G) :
    G = Clifford ι ∨ Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  hG.eq_or_lt.imp Eq.symm dense_of_clifford_lt

end UniversalityInfinite
