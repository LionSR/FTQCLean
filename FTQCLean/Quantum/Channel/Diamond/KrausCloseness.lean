/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.StinespringContinuity

/-!
# Close channels have close Kraus operators (eq. (15.33) in Kraus form)

Gottesman's purified model of independent noise (Section 15.8.2) replaces a noisy location within
`ε` of a unitary location in diamond norm (eq. (15.31)) by purifications within a small distance
(eq. (15.33)). `StinespringContinuity.exists_purification_close` gives Stinespring isometries
`V`, `V_U` with `‖V - V_U‖ ≤ √(d ε)`. This file reads them column by column: the Kraus operators
`N_e` of the noisy channel and the Kraus operators of the unitary channel, which are multiples
`c_e U` of the unitary, satisfy `∑_e (N_e - c_e U)ᴴ (N_e - c_e U) ≤ d ε` with
`∑_e |c_e|² = 1`.

## Main statements

* `StinespringContinuity.exists_eq_smul_one_of_sum_conj_eq`: Kraus operators of the identity
  channel are scalars, with squared moduli summing to `1`.
* `StinespringContinuity.posSemidef_smul_one_sub_conjTranspose_mul_self`: `c - Wᴴ W` is positive
  semidefinite when `‖W‖² ≤ c`.
* `StinespringContinuity.exists_kraus_close` (**eq. (15.33) in Kraus form**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31) and (15.33).
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace StinespringContinuity

variable {k : Type} [Fintype k] [DecidableEq k]

/-- `c - Wᴴ W` is positive semidefinite when `‖W‖² ≤ c` (operator norm). -/
theorem posSemidef_smul_one_sub_conjTranspose_mul_self {m : Type} [Fintype m]
    (W : Matrix m k ℂ) {c : ℝ} (hc : ‖W‖ ^ 2 ≤ c) :
    ((c : ℂ) • (1 : Matrix k k ℂ) - Wᴴ * W).PosSemidef := by
  have h1 := IsSelfAdjoint.le_algebraMap_norm_self (Wᴴ * W)
    (by simp [IsSelfAdjoint, star_eq_conjTranspose])
  rw [l2_opNorm_conjTranspose_mul_self] at h1
  rw [← Matrix.le_iff]
  refine h1.trans ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
  have e : ((c : ℂ)) • (1 : Matrix k k ℂ) - (‖W‖ * ‖W‖) • 1 =
      (((c - ‖W‖ * ‖W‖ : ℝ)) : ℂ) • 1 := by
    rw [Complex.ofReal_sub, sub_smul, ← Complex.coe_smul]
  rw [e]
  exact PosSemidef.one.smul (by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ c - ‖W‖ * ‖W‖))

/-- The entries of `T X Tᴴ` at a matrix unit `X = |i⟩⟨j|`. -/
theorem mul_single_mul_conjTranspose_apply (T : Matrix k k ℂ) (i j a b : k) :
    (T * Matrix.single i j (1 : ℂ) * Tᴴ : Matrix k k ℂ) a b = T a i * star (T b j) := by
  simp [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, ite_and]

/-- **Kraus operators of the identity channel are scalars**: if `∑_e T_e X T_eᴴ = X` for every
`X`, then `T_e = d_e 1` with `∑_e |d_e|² = 1`. -/
theorem exists_eq_smul_one_of_sum_conj_eq [Nonempty k] {E : Type} [Fintype E]
    {T : E → Matrix k k ℂ} (hT : ∀ X, ∑ e, T e * X * (T e)ᴴ = X) :
    ∃ d : E → ℂ, (∀ e, T e = d e • 1) ∧ ∑ e, ‖d e‖ ^ 2 = 1 := by
  have hent : ∀ i j a b, ∑ e, T e a i * star (T e b j) = Matrix.single i j (1 : ℂ) a b := by
    intro i j a b
    rw [← hT (Matrix.single i j 1), Matrix.sum_apply]
    exact sum_congr rfl fun e _ => (mul_single_mul_conjTranspose_apply _ _ _ _ _).symm
  have hns : ∀ a i, ∑ e, ((Complex.normSq (T e a i) : ℝ) : ℂ) =
      if i = a then 1 else 0 := by
    intro a i
    rw [← (by simpa [Matrix.single_apply] using hent i i a a :
      ∑ e, T e a i * star (T e a i) = if i = a then 1 else 0)]
    exact sum_congr rfl fun e _ => (Complex.mul_conj _).symm
  have hns' : ∀ a i, ∑ e, Complex.normSq (T e a i) = if i = a then 1 else 0 := by
    intro a i
    apply Complex.ofReal_injective
    push_cast
    rw [hns]
    split_ifs <;> simp
  have hoff : ∀ e a i, a ≠ i → T e a i = 0 := by
    intro e a i hai
    have h := hns' a i
    rw [ite_eq_right (Ne.symm hai)] at h
    exact Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h e (mem_univ e))
  have hdiag : ∀ e i j, T e i i = T e j j := by
    intro e i j
    have hij : ∑ e, T e i i * star (T e j j) = 1 := by
      rw [hent]
      simp
    have hsum : ∑ e, Complex.normSq (T e i i - T e j j) = 0 := by
      simp only [Complex.normSq_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      rw [hns' i i, hns' j j, ite_eq_left rfl, ite_eq_left rfl, ← Complex.re_sum]
      have : ∑ e, T e i i * (starRingEnd ℂ) (T e j j) = 1 := hij
      rw [this, Complex.one_re]
      ring
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hsum e (mem_univ e)))
  obtain ⟨i₀⟩ := ‹Nonempty k›
  refine ⟨fun e => T e i₀ i₀, fun e => ?_, ?_⟩
  · ext a b
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs with hab
    · rw [hab, mul_one, hdiag e b i₀]
    · rw [mul_zero, hoff e a b hab]
  · have h := hns' i₀ i₀
    rw [ite_eq_left rfl] at h
    rw [← h]
    exact sum_congr rfl fun e _ => (Complex.normSq_eq_norm_sq _).symm

/-- **Eq. (15.33) in Kraus form for a unitary location**: if the channel `Φ` of a noisy location
on a `d`-dimensional system is within `ε` of the unitary channel `X ↦ U X Uᴴ` in diamond norm
(eq. (15.31)), then `Φ` has Kraus operators `N_e`, `e ∈ k × k`, and there are amplitudes `c_e`
with `∑_e |c_e|² = 1` such that `∑_e (N_e - c_e U)ᴴ (N_e - c_e U) ≤ d ε`: the purifications
`∑_e N_e ⊗ |e⟩` and `U ⊗ |c⟩` are within `√(d ε)`. The system is nonempty (`d ≥ 1`). -/
theorem exists_kraus_close [Nonempty k] {K : KrausFamily k k} (hK : K.IsTP)
    {U : Matrix k k ℂ} (hU : U ∈ Matrix.unitaryGroup k ℂ) {ε : ℝ}
    (hε : IndependentNoise.diamondNorm (K.map - (KrausFamily.single U).map) ≤ ε) :
    ∃ (N : k × k → Matrix k k ℂ) (c : k × k → ℂ),
      (∀ X, K.map X = ∑ e, N e * X * (N e)ᴴ) ∧ ∑ e, ‖c e‖ ^ 2 = 1 ∧
      (((Fintype.card k * ε : ℝ) : ℂ) • (1 : Matrix k k ℂ) -
        ∑ e, (N e - c e • U)ᴴ * (N e - c e • U)).PosSemidef := by
  obtain ⟨V, V_U, -, -, hV, hVU, hnorm⟩ := exists_purification_close hK hU hε
  have hε0 : 0 ≤ ε := (IndependentNoise.diamondNorm_nonneg _).trans hε
  set N : k × k → Matrix k k ℂ := fun e => Matrix.of fun o a => V (o, e) a
  set N' : k × k → Matrix k k ℂ := fun e => Matrix.of fun o a => V_U (o, e) a
  have hcol : ∀ (W : Matrix (k × (k × k)) k ℂ) (X : Matrix k k ℂ) (o o' : k),
      ∑ e, (W * X * Wᴴ) (o, e) (o', e) =
        (∑ e, (Matrix.of fun o a => W (o, e) a) * X * (Matrix.of fun o a => W (o, e) a)ᴴ) o o' := by
    intro W X o o'
    rw [Matrix.sum_apply]
    rfl
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hU
  have hUU' : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hU
  have hN' : ∀ X, U * X * Uᴴ = ∑ e, N' e * X * (N' e)ᴴ := fun X => by
    ext o o'
    rw [hVU X o o', hcol]
  obtain ⟨d, hd, hdn⟩ := exists_eq_smul_one_of_sum_conj_eq (T := fun e => Uᴴ * N' e) fun X => by
    calc ∑ e, Uᴴ * N' e * X * (Uᴴ * N' e)ᴴ = Uᴴ * (∑ e, N' e * X * (N' e)ᴴ) * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Finset.mul_sum,
            Finset.sum_mul, Matrix.mul_assoc]
      _ = X := by
          rw [← hN', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
            Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hNc : ∀ e, N' e = d e • U := fun e => by
    calc N' e = U * (Uᴴ * N' e) := by rw [← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = d e • U := by rw [hd e, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨N, d, fun X => ?_, hdn, ?_⟩
  · ext o o'
    rw [hV X o o', hcol]
  · have hsum : ∑ e, (N e - d e • U)ᴴ * (N e - d e • U) = (V - V_U)ᴴ * (V - V_U) := by
      ext a b
      simp only [← hNc, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.sub_apply,
        N, N', Matrix.of_apply]
      exact Finset.sum_comm.trans (Fintype.sum_prod_type
        fun j => star (V j a - V_U j a) * (V j b - V_U j b)).symm
    rw [hsum]
    refine posSemidef_smul_one_sub_conjTranspose_mul_self _ ?_
    have h0 : 0 ≤ (Fintype.card k : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε0
    calc ‖V - V_U‖ ^ 2 ≤ Real.sqrt (Fintype.card k * ε) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = Fintype.card k * ε := Real.sq_sqrt h0

end StinespringContinuity
