/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Clifford.Universality.Density
import QICLean.Analysis.Real.EulerAngles
import QICLean.Algebra.Unitary.SingletMatrix

/-!
# One-qubit matrices for the universality of `H` and `T`

The Hadamard gate `H` and the gate `T = R_{π/8}` generate, up to a global phase, a dense subgroup
of the unitary group of one qubit: a closed set of `2 × 2` matrices that is closed under
multiplication and contains `H`, `T` and the phases `μ · 1` contains every unitary.

The proof follows Nielsen and Chuang, Section 4.5.2. The word `T (H T H) T` is the rotation
`R_A(α) = cos α - i sin α A` about the axis `A = a₁ X + a₃ Z` (in the plane of `X` and `Z`) by the
angle `α` with `cos α = cos (π/8) cos (π/4)`, and `α / 2π` is irrational
(`Qubit.irrational_div_two_pi_of_cos_eq`), so the closed set contains all rotations about `A`
(`Qubit.rotAxis_mem_of_irrational`). Conjugating by the Clifford element `H R_{π/2}` gives all
rotations about the orthogonal axis `B = -a₁ Z + a₃ X`. A real rotation `W` takes `Z, X` to
`A, B`, and the `Z X Z` Euler decomposition of `SU(2)` (`Qubit.exists_eq_su2Diag_mul`) writes
every special unitary as `R_A(α) R_B(β) R_A(γ)`. A global phase gives every unitary.

The axis is chosen in the `X Z` plane, unlike the axis `(cos π/8, sin π/8, cos π/8)` of
Nielsen and Chuang eq. (4.76), so that a Clifford element maps it to an orthogonal axis and the
Euler decomposition applies directly. The `2 × 2` computations are carried out on
`Matrix (Fin 2) (Fin 2) ℂ`, transported from the gates of the library (indexed by `F2`) by
`Qubit.toFin2`.

Source: Trivedi, NAT3045 (2026), Part 3 (universality of Clifford + `T`, quoted without proof);
Gottesman, Sections 6.5 and 15.1; Nielsen and Chuang, Section 4.5.2; Boykin, Mor, Pulver,
Roychowdhury and Vatan (1999).

## Main definitions

* `Qubit.toFin2`: the identification of `Matrix F2 F2 ℂ` with `Matrix (Fin 2) (Fin 2) ℂ`.
* `Qubit.hadamardFin2`: the Hadamard matrix on `Fin 2`.

## Main statements

* `Qubit.exists_eq_su2Diag_mul`: the Euler decomposition `V = D(α) X(β) D(γ)` of `SU(2)`.
* `Qubit.toFin2_hadamard`, `Qubit.toFin2_rot`: the library gates on `Fin 2`.

The universality statement itself is in `FTQCLean.Clifford.Universality.OneQubit`.
-/

open Matrix SpinCover

namespace Qubit

/-! ### Two-by-two matrices indexed by `Fin 2` -/

/-- The identification of the index sets `F2` and `Fin 2`. -/
def equivFin2 : F2 ≃ Fin 2 := Equiv.refl _

/-- The identification of one-qubit matrices indexed by `F2` with matrices indexed by `Fin 2`.
-/
noncomputable def toFin2 : Matrix F2 F2 ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ equivFin2

/-- The identification `Qubit.toFin2`, entry by entry. -/
theorem toFin2_eq (M : Matrix F2 F2 ℂ) : toFin2 M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The identification `Qubit.toFin2` commutes with the conjugate transpose. -/
theorem toFin2_conjTranspose (M : Matrix F2 F2 ℂ) : toFin2 Mᴴ = (toFin2 M)ᴴ := by
  simp only [toFin2, coe_reindexAlgEquiv, conjTranspose_reindex]

/-- The inverse of `Qubit.toFin2` commutes with the conjugate transpose. -/
theorem toFin2_symm_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) :
    toFin2.symm Mᴴ = (toFin2.symm M)ᴴ := by
  apply toFin2.injective
  rw [toFin2_conjTranspose, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The inverse of `Qubit.toFin2` preserves unitarity. -/
theorem toFin2_symm_mem_unitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ unitaryGroup (Fin 2) ℂ) : toFin2.symm M ∈ unitaryGroup F2 ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← toFin2_symm_conjTranspose, ← map_mul,
    ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hM, map_one]

/-- The Hadamard matrix `(1/√2) [[1, 1], [1, -1]]` on `Fin 2`. -/
noncomputable def hadamardFin2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, -((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

/-- The Hadamard gate of the library is `Qubit.hadamardFin2` on `Fin 2`. -/
theorem toFin2_hadamard : toFin2 hadamard = hadamardFin2 := by
  rw [toFin2_eq]; simp [hadamard, hadamardFin2, show (1 : F2).val = 1 from rfl]

/-- The rotation `R_θ` of the library is the matrix `su2Diag (2θ)`. -/
theorem toFin2_rot (θ : ℝ) : toFin2 (rot θ) = su2Diag (2 * θ) := by
  rw [toFin2_eq]
  simp [rot, su2Diag, show (1 : F2).val = 1 from rfl]

/-- `(1/√2)² = 1/2`. -/
private theorem inv_sqrt_two_sq :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The Hadamard matrix is an involution. -/
theorem hadamardFin2_mul_self : hadamardFin2 * hadamardFin2 = 1 := by
  have h := inv_sqrt_two_sq
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardFin2, mul_apply, Fin.sum_univ_two] <;> linear_combination 2 * h

/-- The diagonal rotations form a one-parameter group. -/
theorem su2Diag_mul_su2Diag (θ φ : ℝ) : su2Diag θ * su2Diag φ = su2Diag (θ + φ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Diag, mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> congr 1 <;> ring

/-- The diagonal rotation `D(θ)` is `4π`-periodic in `θ`. -/
theorem su2Diag_add_four_pi (θ : ℝ) : su2Diag (θ + 4 * Real.pi) = su2Diag θ := by
  have h1 : Complex.exp (-(((θ + 4 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) =
      Complex.exp (-((θ : ℂ) / 2) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have h2 : Complex.exp ((((θ + 4 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) =
      Complex.exp (((θ : ℂ) / 2) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩
  simp only [su2Diag, h1, h2]

/-- Equality of `2 × 2` matrices given in coordinates. -/
theorem mat2_eq {a b c d a' b' c' d' : ℂ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

/-- `su2Diag θ` in terms of the cosine and sine of `θ / 2`. -/
theorem su2Diag_eq_cos_sin (θ : ℝ) :
    su2Diag θ = !![(Real.cos (θ / 2) : ℂ) - Real.sin (θ / 2) * Complex.I, 0;
      0, (Real.cos (θ / 2) : ℂ) + Real.sin (θ / 2) * Complex.I] := by
  have e1 : Complex.exp (-((θ : ℂ) / 2) * Complex.I) =
      Real.cos (θ / 2) - Real.sin (θ / 2) * Complex.I := by
    rw [show -((θ : ℂ) / 2) * Complex.I = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have e2 : Complex.exp ((θ : ℂ) / 2 * Complex.I) =
      Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I := by
    rw [show (θ : ℂ) / 2 * Complex.I = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [su2Diag, e1, e2]

/-- Conjugating a `Z` rotation by the Hadamard gate gives an `X` rotation. -/
theorem hadamardFin2_mul_su2Diag_mul (θ : ℝ) :
    hadamardFin2 * su2Diag θ * hadamardFin2 = su2Xrot θ := by
  have h := inv_sqrt_two_sq
  rw [su2Diag_eq_cos_sin, hadamardFin2, su2Xrot, mul_fin_two, mul_fin_two]
  refine mat2_eq ?_ ?_ ?_ ?_ <;>
    first
    | linear_combination (2 * (Real.cos (θ / 2) : ℂ)) * h
    | linear_combination (-2 * (Real.sin (θ / 2) : ℂ) * Complex.I) * h

/-! ### The Euler decomposition of `SU(2)` -/

/-- The entries of a special unitary `2 × 2` matrix: `V = [[a, b], [-b̄, ā]]` with
`|a|² + |b|² = 1`. -/
theorem su2_entries {V : Matrix (Fin 2) (Fin 2) ℂ} (hV : V ∈ specialUnitaryGroup (Fin 2) ℂ) :
    V 1 0 = -star (V 0 1) ∧ V 1 1 = star (V 0 0) ∧
      V 0 0 * star (V 0 0) + V 0 1 * star (V 0 1) = 1 := by
  have hadj := adjugate_eq_star_of_mem_specialUnitaryGroup hV
  rw [adjugate_fin_two] at hadj
  have h10 := congrFun (congrFun hadj 1) 0
  have h11 := congrFun (congrFun hadj 0) 0
  have hu := congrFun (congrFun (mem_unitaryGroup_iff.mp
    ((mem_specialUnitaryGroup_iff.mp hV).1)) 0) 0
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    star_apply, RCLike.star_def, mul_apply, Fin.sum_univ_two, one_apply_eq] at h10 h11 hu
  refine ⟨?_, h11, hu⟩
  rw [Complex.star_def]; linear_combination -h10

/-- Two special unitary `2 × 2` matrices with the same first row are equal. -/
theorem su2_ext {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hV : V ∈ specialUnitaryGroup (Fin 2) ℂ) (h0 : U 0 0 = V 0 0) (h1 : U 0 1 = V 0 1) :
    U = V := by
  obtain ⟨hU1, hU2, -⟩ := su2_entries hU
  obtain ⟨hV1, hV2, -⟩ := su2_entries hV
  ext i j; fin_cases i <;> fin_cases j
  · exact h0
  · exact h1
  · simp only [Fin.reduceFinMk, Fin.isValue]; rw [hU1, hV1, h1]
  · simp only [Fin.reduceFinMk, Fin.isValue]; rw [hU2, hV2, h0]

/-- **Euler decomposition.** Every special unitary `2 × 2` matrix is a product
`D(α) X(β) D(γ)` of rotations about the `Z`, `X` and `Z` axes (Nielsen and Chuang, Theorem 4.1,
for the axes `Z` and `X`). -/
theorem exists_eq_su2Diag_mul {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ : ℝ, V = su2Diag α * su2Xrot β * su2Diag γ := by
  obtain ⟨-, -, hn⟩ := su2_entries hV
  set a := V 0 0
  set b := V 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj']
      exact hn
    exact_mod_cast this
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  set β := 2 * Real.arccos ‖a‖
  have hcβ : Real.cos (β / 2) = ‖a‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by ring]
    exact Real.cos_arccos (by linarith [norm_nonneg a]) ha1
  have hsβ : Real.sin (β / 2) = ‖b‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by ring, Real.sin_arccos,
      show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg b)
  set α := -Complex.arg a - Complex.arg b - Real.pi / 2
  set γ := -Complex.arg a + Complex.arg b + Real.pi / 2
  refine ⟨α, β, γ, (su2_ext ?_ hV ?_ ?_).symm⟩
  · exact mul_mem (mul_mem (su2Diag_mem_specialUnitaryGroup α)
      (su2Xrot_mem_specialUnitaryGroup β)) (su2Diag_mem_specialUnitaryGroup γ)
  · simp only [su2Diag, su2Xrot, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, mul_zero, add_zero, zero_mul]
    rw [hcβ]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (V 0 0)]
    rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [α, γ]; push_cast; ring
  · simp only [su2Diag, su2Xrot, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.isValue, mul_zero, add_zero, zero_mul,
      zero_add]
    rw [hsβ]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (V 0 1)]
    have hI : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp
    have hexp : Complex.exp (-((α : ℂ) / 2) * Complex.I) * Complex.exp ((γ : ℂ) / 2 * Complex.I) =
        Complex.exp ((Complex.arg b : ℂ) * Complex.I) *
          Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [α, γ]; push_cast; ring
    rw [hI] at hexp
    linear_combination (-Complex.I * (‖b‖ : ℂ)) * hexp - (‖b‖ : ℂ) *
      Complex.exp ((Complex.arg b : ℂ) * Complex.I) * Complex.I_mul_I

end Qubit
