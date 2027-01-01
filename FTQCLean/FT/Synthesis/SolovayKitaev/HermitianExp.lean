/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary
import QICLean.Analysis.Exponential.HermitianUnitaryPath
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Exponentials of traceless Hermitian matrices, and group commutators to first order

Two analytic ingredients of the Solovay–Kitaev theorem for `SU(D)` with the exponent
`log 5 / log (3/2)` for every `D` (Gottesman, 2026 draft, Section 15.1.2, Theorem 15.1;
Dawson–Nielsen, *The Solovay–Kitaev algorithm*, Section 4).

1. **Hermitian exponentials.** For a Hermitian `A = Q diag(μ) Q⋆`, the path
   `e^{itA} = hermitianUnitaryPath A t` is `Q diag(e^{itμ}) Q⋆`
   (`hermitianUnitaryPath_eq_spectral`). Hence `e^{iA}` has
   determinant `e^{i tr A}` (`det_hermitianUnitaryPath`), so it lies in `SU(n)` when `tr A = 0`
   (`hermitianExpSU`). In the `L²` operator norm, `‖e^{iA} - 1‖ ≤ ‖A‖` and
   `‖e^{iA} - 1 - iA‖ ≤ ‖A‖²` for `‖A‖ ≤ 1`: in an eigenbasis of `A` these are the scalar bounds
   `|e^{ix} - 1| ≤ |x|` and `|e^{ix} - 1 - ix| ≤ x²`.

2. **Group commutators to first order.** For unitaries `a, b` of a C⋆-ring,
   `[a, b] - 1 = (a b - b a) a⋆ b⋆`, so `[a, b] - 1` agrees with the additive commutator of
   `a - 1` and `b - 1` up to `2 ‖a - 1‖ ‖b - 1‖ (‖a - 1‖ + ‖b - 1‖)`
   (`norm_groupComm_sub_one_sub_le`). If moreover `a - 1 ≈ iX` and `b - 1 ≈ iY` to second
   order, then `[a, b] ≈ 1 - (X Y - Y X)` to third order
   (`norm_groupComm_sub_one_add_commutator_le`).

## Main definitions

* `SolovayKitaev.hermitianExpSU`: `e^{iA} ∈ SU(n)` for a traceless Hermitian `A`.

## Main statements

* `SolovayKitaev.hermitianUnitaryPath_eq_spectral`: `e^{itA} = Q diag(e^{itμ}) Q⋆`.
* `SolovayKitaev.det_hermitianUnitaryPath`: `det e^{itA} = e^{it tr A}`.
* `SolovayKitaev.norm_hermitianUnitaryPath_sub_one_le`,
  `SolovayKitaev.norm_hermitianUnitaryPath_sub_one_sub_le`: first- and second-order bounds.
* `SolovayKitaev.norm_groupComm_sub_one_sub_le`,
  `SolovayKitaev.norm_groupComm_sub_one_add_commutator_le`: group commutators to first order.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-! ### Exponentials of Hermitian matrices -/

section HermitianExp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral form of a Hermitian exponential path**: `e^{itA} = Q diag(e^{itμ_j}) Q⋆` with
`Q` the eigenvector unitary and `μ` the eigenvalues of the Hermitian matrix `A`. -/
theorem hermitianUnitaryPath_eq_spectral {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    hermitianUnitaryPath A t =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun i ↦ Complex.exp (Complex.I * (t * hA.eigenvalues i))) *
        (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU_unit : IsUnit U :=
    ⟨⟨U, Uᴴ, Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Unitary.coe_star_mul_self hA.eigenvectorUnitary⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᴴ :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
  have hsmul : t • (Complex.I • A) =
      U * diagonal (fun i ↦ Complex.I * ((t : ℂ) * (hA.eigenvalues i : ℂ))) * U⁻¹ := by
    rw [hU_inv]
    conv_lhs => rw [hA.spectral_form]
    have hdiag : ((t : ℂ) * Complex.I) • diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) =
        diagonal (fun i ↦ Complex.I * ((t : ℂ) * (hA.eigenvalues i : ℂ))) := by
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    simp only [U, star_eq_conjTranspose, ← Complex.coe_smul, smul_smul]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
  unfold hermitianUnitaryPath
  rw [hsmul, Matrix.exp_conj U _ hU_unit, hU_inv, Matrix.exp_diagonal]
  congr 2
  have hexp_fn : NormedSpace.exp (fun i : n ↦ Complex.I * ((t : ℂ) * (hA.eigenvalues i : ℂ))) =
      fun i : n ↦ Complex.exp (Complex.I * ((t : ℂ) * (hA.eigenvalues i : ℂ))) := by
    ext i
    rw [Complex.exp_eq_exp_ℂ]
    let ev : (n → ℂ) →+* ℂ := Pi.evalRingHom (fun _ : n ↦ ℂ) i
    exact NormedSpace.map_exp ev (continuous_apply i) _
  rw [hexp_fn]

/-- The determinant of `e^{itA}` for a Hermitian `A` is `e^{it tr A}`. -/
theorem det_hermitianUnitaryPath {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (hermitianUnitaryPath A t).det = Complex.exp (Complex.I * (t * A.trace)) := by
  rw [hermitianUnitaryPath_eq_spectral hA t, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    ← star_eq_conjTranspose, Unitary.coe_star_mul_self, det_one, one_mul, det_diagonal,
    ← Complex.exp_sum, hA.trace_eq_sum_eigenvalues, Finset.mul_sum, Finset.mul_sum]
  rfl

/-- `e^{iA} ∈ SU(n)` for a traceless Hermitian `A`. -/
theorem hermitianUnitaryPath_mem_specialUnitaryGroup {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : hermitianUnitaryPath A 1 ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr (hermitianUnitaryPath_mul_conjTranspose A hA 1), ?_⟩
  rw [det_hermitianUnitaryPath hA, htr]
  simp

/-- The element `e^{iA}` of `SU(n)` for a traceless Hermitian matrix `A`. -/
noncomputable def hermitianExpSU (A : Matrix n n ℂ) (hA : A.IsHermitian) (htr : A.trace = 0) :
    SU[n] :=
  ⟨hermitianUnitaryPath A 1, hermitianUnitaryPath_mem_specialUnitaryGroup hA htr⟩

@[simp] theorem coe_hermitianExpSU (A : Matrix n n ℂ) (hA : A.IsHermitian) (htr : A.trace = 0) :
    ((hermitianExpSU A hA htr : SU[n]) : Matrix n n ℂ) = hermitianUnitaryPath A 1 := rfl

/-- In an eigenbasis of a Hermitian `A`, the matrix `Q diag(d) Q⋆` has the sup norm of `d`
(`L²` operator norm). -/
theorem norm_eigenvectorUnitary_mul_diagonal_mul_star {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (d : n → ℂ) :
    ‖(hA.eigenvectorUnitary : Matrix n n ℂ) * diagonal d *
      star (hA.eigenvectorUnitary : Matrix n n ℂ)‖ = ‖d‖ := by
  rw [norm_mul_mul_star_of_unitary hA.eigenvectorUnitary.property, l2_opNorm_diagonal]

/-- Every eigenvalue of a Hermitian `A` is at most `‖A‖` in absolute value (`L²` operator
norm). -/
theorem norm_eigenvalues_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : n) :
    ‖(hA.eigenvalues j : ℂ)‖ ≤ ‖A‖ := by
  conv_rhs => rw [hA.spectral_form]
  rw [norm_eigenvectorUnitary_mul_diagonal_mul_star]
  exact norm_le_pi_norm (fun i ↦ (hA.eigenvalues i : ℂ)) j

/-- **Eigenbasis form of `e^{iA} - 1 - cA`**: for a Hermitian `A = Q diag(μ) Q⋆` and `c ∈ ℂ`,
`e^{iA} - 1 - cA = Q diag(e^{iμ_j} - 1 - c μ_j) Q⋆`. -/
theorem hermitianUnitaryPath_sub_one_sub_smul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (c : ℂ) :
    hermitianUnitaryPath A 1 - 1 - c • A =
      (hA.eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun j ↦ Complex.exp (Complex.I * hA.eigenvalues j) - 1 -
          c * hA.eigenvalues j) *
        star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hermitianUnitaryPath_eq_spectral hA 1, ← star_eq_conjTranspose]
  have hc : c • A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun j ↦ c * hA.eigenvalues j) * star (hA.eigenvectorUnitary : Matrix n n ℂ) := by
    conv_lhs => rw [hA.spectral_form]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  generalize hQ : (hA.eigenvectorUnitary : Matrix n n ℂ) = Q at hc ⊢
  have h1 : (1 : Matrix n n ℂ) = Q * diagonal (fun _ ↦ 1) * star Q := by
    rw [diagonal_one, mul_one, ← hQ, Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property]
  rw [hc, h1, ← sub_mul, ← sub_mul, ← mul_sub, ← mul_sub, diagonal_sub, diagonal_sub]
  congr 3
  funext j
  simp

/-- `‖e^{iA} - 1‖ ≤ ‖A‖` for a Hermitian `A` (`L²` operator norm). -/
theorem norm_hermitianUnitaryPath_sub_one_le {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ‖hermitianUnitaryPath A 1 - 1‖ ≤ ‖A‖ := by
  have h := hermitianUnitaryPath_sub_one_sub_smul_eq hA 0
  rw [zero_smul, sub_zero] at h
  rw [h, norm_eigenvectorUnitary_mul_diagonal_mul_star,
    pi_norm_le_iff_of_nonneg (norm_nonneg A)]
  intro j
  simpa using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := hA.eigenvalues j)).trans (by
    simpa using norm_eigenvalues_le hA j)

/-- `‖e^{iA} - 1 - iA‖ ≤ ‖A‖²` for a Hermitian `A` with `‖A‖ ≤ 1` (`L²` operator norm). -/
theorem norm_hermitianUnitaryPath_sub_one_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h1 : ‖A‖ ≤ 1) : ‖hermitianUnitaryPath A 1 - 1 - Complex.I • A‖ ≤ ‖A‖ ^ 2 := by
  rw [hermitianUnitaryPath_sub_one_sub_smul_eq hA, norm_eigenvectorUnitary_mul_diagonal_mul_star,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hj : ‖Complex.I * hA.eigenvalues j‖ ≤ ‖A‖ := by
    simpa using norm_eigenvalues_le hA j
  calc _ ≤ ‖Complex.I * hA.eigenvalues j‖ ^ 2 :=
        Complex.norm_exp_sub_one_sub_id_le (hj.trans h1)
    _ ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj 2

end HermitianExp

/-! ### Group commutators to first order -/

section FirstOrder

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- **The group commutator to first order**: for unitaries `a, b`,
`‖[a, b] - 1 - ((a - 1)(b - 1) - (b - 1)(a - 1))‖ ≤ 2 ‖a - 1‖ ‖b - 1‖ (‖a - 1‖ + ‖b - 1‖)`. -/
theorem norm_groupComm_sub_one_sub_le {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    ‖groupComm a b - 1 - ((a - 1) * (b - 1) - (b - 1) * (a - 1))‖ ≤
      2 * ‖a - 1‖ * ‖b - 1‖ * (‖a - 1‖ + ‖b - 1‖) := by
  rw [← mul_sub_mul_eq_sub_one, groupComm_sub_one ha hb]
  have h : (a * b - b * a) * (star a * star b) - (a * b - b * a) =
      (a * b - b * a) * (star a * star b - 1 * 1) := by
    rw [mul_one, mul_sub, mul_one]
  have hsa : star a - 1 = star (a - 1) := by rw [star_sub, star_one]
  have hsb : star b - 1 = star (b - 1) := by rw [star_sub, star_one]
  have hs : ‖star a * star b - 1 * 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
    refine (norm_mul_sub_mul_le_of_unitary (Unitary.star_mem ha) (one_mem _)).trans ?_
    rw [hsa, hsb, norm_star, norm_star]
  rw [h]
  calc _ ≤ ‖a * b - b * a‖ * ‖star a * star b - 1 * 1‖ := norm_mul_le _ _
    _ ≤ (2 * (‖a - 1‖ * ‖b - 1‖)) * (‖a - 1‖ + ‖b - 1‖) :=
        mul_le_mul (norm_mul_sub_mul_le a b) hs (norm_nonneg _) (by positivity)
    _ = _ := by ring

end FirstOrder

section Lie

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **From a Lie commutator to a group commutator.** Let `a, b` be unitary with
`‖a - 1‖, ‖b - 1‖, ‖X‖, ‖Y‖ ≤ s ≤ 1` and `‖a - 1 - iX‖, ‖b - 1 - iY‖ ≤ s²`. Then
`‖[a, b] - 1 + (X Y - Y X)‖ ≤ 10 s³`. -/
theorem norm_groupComm_sub_one_add_commutator_le {a b X Y : Matrix n n ℂ}
    (ha : a ∈ unitary (Matrix n n ℂ)) (hb : b ∈ unitary (Matrix n n ℂ)) {s : ℝ} (hs : s ≤ 1)
    (ha1 : ‖a - 1‖ ≤ s) (hb1 : ‖b - 1‖ ≤ s) (hX : ‖X‖ ≤ s) (hY : ‖Y‖ ≤ s)
    (haX : ‖a - 1 - Complex.I • X‖ ≤ s ^ 2) (hbY : ‖b - 1 - Complex.I • Y‖ ≤ s ^ 2) :
    ‖groupComm a b - 1 + (X * Y - Y * X)‖ ≤ 10 * s ^ 3 := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans ha1
  set x : Matrix n n ℂ := Complex.I • X with hx_def
  set y : Matrix n n ℂ := Complex.I • Y with hy_def
  set α := a - 1 - x
  set β := b - 1 - y
  have hx : ‖x‖ ≤ s := by rw [hx_def, norm_smul, Complex.norm_I, one_mul]; exact hX
  have hy : ‖y‖ ≤ s := by rw [hy_def, norm_smul, Complex.norm_I, one_mul]; exact hY
  have hm : ∀ {u v : Matrix n n ℂ} {p q : ℝ}, ‖u‖ ≤ p → ‖v‖ ≤ q → 0 ≤ p → ‖u * v‖ ≤ p * q :=
    fun hu hv hp ↦ (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) hp)
  have hXY : X * Y = -(x * y) := by
    rw [hx_def, hy_def, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hYX : Y * X = -(y * x) := by
    rw [hx_def, hy_def, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul, neg_neg]
  have key : groupComm a b - 1 + (X * Y - Y * X) =
      (groupComm a b - 1 - ((a - 1) * (b - 1) - (b - 1) * (a - 1))) +
        (x * β + α * y + α * β - (y * α + β * x + β * α)) := by
    rw [hXY, hYX]
    simp only [α, β]
    noncomm_ring
  have h1 : ‖groupComm a b - 1 - ((a - 1) * (b - 1) - (b - 1) * (a - 1))‖ ≤ 4 * s ^ 3 := by
    refine (norm_groupComm_sub_one_sub_le ha hb).trans ?_
    calc 2 * ‖a - 1‖ * ‖b - 1‖ * (‖a - 1‖ + ‖b - 1‖) ≤ 2 * s * s * (s + s) := by gcongr
      _ = 4 * s ^ 3 := by ring
  have h4 : s ^ 2 * s ^ 2 ≤ s ^ 3 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hs0 hs (by norm_num)
  have h2 : ‖x * β + α * y + α * β - (y * α + β * x + β * α)‖ ≤ 6 * s ^ 3 := by
    have hs2 : 0 ≤ s ^ 2 := by positivity
    calc _ ≤ ‖x * β‖ + ‖α * y‖ + ‖α * β‖ + (‖y * α‖ + ‖β * x‖ + ‖β * α‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_add₃_le) (norm_add₃_le))
      _ ≤ s * s ^ 2 + s ^ 2 * s + s ^ 2 * s ^ 2 + (s * s ^ 2 + s ^ 2 * s + s ^ 2 * s ^ 2) := by
          gcongr
          exacts [hm hx hbY hs0, hm haX hy hs2, hm haX hbY hs2, hm hy haX hs0, hm hbY hx hs2,
            hm hbY haX hs2]
      _ ≤ 6 * s ^ 3 := by nlinarith
  rw [key]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 4 * s ^ 3 + 6 * s ^ 3 := add_le_add h1 h2
    _ = 10 * s ^ 3 := by ring

end Lie

end SolovayKitaev
