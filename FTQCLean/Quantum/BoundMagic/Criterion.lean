/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Qubit

/-!
# The PPT criterion for Pauli channels

Proposition 1 of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872): for a Pauli channel `E` with
Pauli eigenvalues `λ_a`, the map `T ∘ E` is again of Pauli form, with coefficients
`q_b = 4^{-n} ∑_a θ_a λ_a (-1)^{[a,b]}`, and `E` is PPT exactly when every `q_b ≥ 0`.

The paper proves this with the Choi state. Here the identity `(E_p X)ᵀ = E_q X` is checked on
the Pauli basis (both sides multiply `σ_a` by `θ_a λ_a`, by orthogonality of the characters),
and the "only if" direction is `IsPPTPauli.theta_mul_sum_nonneg` of
`FTQCLean.Quantum.BoundMagic.Qubit`, which says `4^n q_c ≥ 0`.

## Main statements

* `BoundMagic.transpose_pauliChannel_eq`: `(E_p X)ᵀ = E_q X` with `q = pptRates p`.
* `BoundMagic.isPPTPauli_iff`: a Pauli channel is PPT iff `pptRates p ≥ 0` (Proposition 1).
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem chi_comm (v a : Symp ι F2) : chi v a = chi a v := by
  rw [chi, chi, Symp.form_comm]

omit [DecidableEq ι] in
theorem chi_mul_chi (b a a' : Symp ι F2) : chi b a * chi b a' = chi b (a + a') := by
  rw [chi, chi, chi, map_add, F2.neg_one_pow_val_add]

omit [DecidableEq ι] in
theorem theta_eq_ofReal (v : Symp ι F2) :
    theta v = (((-1 : ℝ) ^ (Symp.z v ⬝ᵥ Symp.x v).val : ℝ) : ℂ) := by
  rw [theta]; push_cast; rfl

omit [DecidableEq ι] in
theorem chi_eq_ofReal (v a : Symp ι F2) :
    chi v a = (((-1 : ℝ) ^ (Symp.form v a).val : ℝ) : ℂ) := by
  rw [chi]; push_cast; rfl

/-- The coefficients `q_b = 4^{-n} ∑_a θ_a λ_a (-1)^{[a,b]}` of `T ∘ E_p` (Proposition 1). -/
noncomputable def pptRates (p : Symp ι F2 → ℝ) (b : Symp ι F2) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ *
    ∑ a, (-1 : ℝ) ^ (Symp.z a ⬝ᵥ Symp.x a).val *
      (∑ v, p v * (-1 : ℝ) ^ (Symp.form v a).val) * (-1 : ℝ) ^ (Symp.form a b).val

theorem pptRates_cast (p : Symp ι F2 → ℝ) (b : Symp ι F2) :
    (pptRates p b : ℂ) = ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ *
      ∑ a, theta a * eigenvalue p a * chi a b := by
  simp only [pptRates, theta_eq_ofReal, chi_eq_ofReal, eigenvalue]
  push_cast
  rfl

/-- The Pauli eigenvalues of `E_q` with `q = pptRates p` are `θ_a λ_a`. -/
theorem eigenvalue_pptRates (p : Symp ι F2 → ℝ) (a : Symp ι F2) :
    eigenvalue (pptRates p) a = theta a * eigenvalue p a := by
  have hD : ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero)
  calc eigenvalue (pptRates p) a
      = ∑ b, ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ *
          ∑ a', theta a' * eigenvalue p a' * (chi b a' * chi b a) := by
        simp only [eigenvalue, pptRates_cast]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a' _ => by rw [chi_comm a' b]; ring
    _ = ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ *
          ∑ a', theta a' * eigenvalue p a' * ∑ b, chi b (a' + a) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [chi_mul_chi]
    _ = theta a * eigenvalue p a := by
        simp only [sum_chi]
        have : ∀ a' : Symp ι F2, a' + a = 0 ↔ a' = a := fun a' => by
          constructor
          · intro h; funext i; have := congrFun h i
            simp only [Pi.add_apply, Pi.zero_apply] at this
            revert this; generalize a' i = x; generalize a i = y; revert x y; decide
          · rintro rfl; funext i; simp [CharTwo.add_self_eq_zero]
        simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        field_simp

/-- `(E_p X)ᵀ = E_q X` with `q = pptRates p`: the transpose of a Pauli channel is of Pauli
form (Proposition 1 of arXiv:2611.34872, first part). -/
theorem transpose_pauliChannel_eq (p : Symp ι F2 → ℝ) (X : QubitOp ι) :
    (pauliChannel p X)ᵀ = pauliChannel (pptRates p) X := by
  rw [transpose_pauliChannel]
  conv_lhs => rw [Pauli.eq_sum_trace_smul_toMatrix_herm X]
  conv_rhs => rw [Pauli.eq_sum_trace_smul_toMatrix_herm X]
  simp only [transpose_sum, transpose_smul, pauliChannel_sum, pauliChannel_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  change _ • pauliChannel p (pauli a)ᵀ = _ • pauliChannel (pptRates p) (pauli a)
  rw [transpose_pauli, pauliChannel_smul]
  simp only [pauliChannel_pauli, eigenvalue_pptRates, smul_smul]

omit [DecidableEq ι] in
theorem theta_add (b v : Symp ι F2) : theta (b + v) = theta b * theta v * chi b v := by
  simp only [theta, chi, Symp.form_apply, map_add, add_dotProduct, dotProduct_add,
    F2.neg_one_pow_val_add, neg_one_pow_val_sub]
  rw [dotProduct_comm (Symp.x b) (Symp.z v)]
  ring

/-- `2^n q_b = θ_b ∑_v p_v θ_v (-1)^{[b,v]}`. -/
theorem pptRates_mul (p : Symp ι F2 → ℝ) (b : Symp ι F2) :
    (pptRates p b : ℂ) * 2 ^ Fintype.card ι = theta b * ∑ v, (p v : ℂ) * theta v * chi b v := by
  have hN : (2 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ two_ne_zero
  have key : ∑ a, theta a * eigenvalue p a * chi a b =
      (2 : ℂ) ^ Fintype.card ι * ∑ v, (p v : ℂ) * theta (v + b) := by
    calc ∑ a, theta a * eigenvalue p a * chi a b
        = ∑ v, (p v : ℂ) * ∑ a, chi a (v + b) * theta a := by
          simp only [eigenvalue, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← chi_mul_chi, chi_comm v a]; ring
      _ = _ := by
          simp only [sum_theta_chi, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
  rw [pptRates_cast, key]
  have e : ∀ S : ℂ, ((2 : ℂ) ^ Fintype.card ι * 2 ^ Fintype.card ι)⁻¹ *
      (2 ^ Fintype.card ι * S) * 2 ^ Fintype.card ι = S := fun S => by field_simp
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [theta_add, chi_comm v b]
  ring

/-- **Proposition 1** of arXiv:2611.34872: a Pauli channel (rates `p ≥ 0` summing to one) is
PPT exactly when the coefficients `q_b = 4^{-n} ∑_a θ_a λ_a (-1)^{[a,b]}` of `T ∘ E` are all
nonnegative. -/
theorem isPPTPauli_iff {p : Symp ι F2 → ℝ} (hp : ∀ v, 0 ≤ p v) (hs : ∑ v, p v = 1) :
    IsPPTPauli p ↔ ∀ b, 0 ≤ pptRates p b := by
  constructor
  · intro h b
    have h1 := h.theta_mul_sum_nonneg b
    rw [← pptRates_mul] at h1
    have h2 : (0 : ℂ) ≤ ((pptRates p b * 2 ^ Fintype.card ι : ℝ) : ℂ) := by
      push_cast; exact h1
    have h3 := Complex.zero_le_real.1 h2
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h3
  · intro hq
    refine ⟨hp, hs, ?_⟩
    have : (fun X : QubitOp ι => (pauliChannel p X)ᵀ) = pauliChannel (pptRates p) :=
      funext (transpose_pauliChannel_eq p)
    rw [this]
    exact isKraus_pauliChannel hq

end BoundMagic
