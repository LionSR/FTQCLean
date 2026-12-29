/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.QuadraticFilter
import FTQCLean.ForMathlib.Algebra.GridExtrapolation

/-!
# A one-sided filter for exponential moments

Suppose a nonnegative measure has bounded moment with weight
`2^⌊j/D⌋`. To test its atom at zero, construct a degree-`d`
polynomial positive there and nonpositive everywhere else on the
nonnegative integers. On the positive grid its negative part stays
below the moment weight.

For large degree take a finite-grid separator `f` and use
`(1-X/N) f² − 1`. Squaring and tilting fix the sign on the entire
half-line. Gregory–Newton interpolation pays for growth beyond `N`.
-/

open Real

namespace Polynomial

/-- A signed test with exponential control outside its sole positive
exception. The degree and the scale of the moment are independent. -/
structure ExponentialFilter (d D : ℕ) (a : ℝ) where
  poly : Polynomial ℝ
  degree : poly.natDegree ≤ d
  origin : a - 1 ≤ poly.eval 0
  nonpos : ∀ j : ℕ, 0 < j → poly.eval (j : ℝ) ≤ 0
  envelope : ∀ j : ℕ, 0 < j → -((2 : ℝ) ^ (j / D)) ≤ poly.eval (j : ℝ)

namespace ExponentialFilter

variable {d D m : ℕ}

/-- A degree-one test also covers distances near the spread of
the preparation, where a multiplicative loss would be vacuous. -/
noncomputable def linear (hD : 0 < D) (hd : 0 < d) :
    ExponentialFilter d D (1 + 1 / D) := by
  let p := C (1 / (D : ℝ)) * (1 - X)
  have he (j : ℝ) : p.eval j = (1 - j) / D := by simp [p, div_eq_mul_inv, mul_comm]
  have hp : p.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans ?_)
    simpa using (show 1 ≤ d from hd)
  refine ⟨p, hp, by rw [he]; norm_num, ?_, ?_⟩
  · intro j hj
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hj)) (Nat.cast_nonneg _)
  · intro j hj
    rw [he, le_div_iff₀ (by positivity)]
    have hn : j < (2 : ℕ) ^ (j / D) * D := by
      have hs := Nat.lt_two_pow_self (n := j / D)
      have hm := Nat.mod_lt j hD
      have hh := Nat.mul_le_mul_right D hs
      rw [Nat.succ_mul, mul_comm (j / D)] at hh
      have := Nat.mod_add_div j D
      omega
    have he' : (j : ℝ) < 2 ^ (j / D) * D := by exact_mod_cast hn
    linarith

/-- **Conversion from the finite grid.** A gain `a` in degree `m`
yields a one-sided gain `a²` in degree `2m+1`. -/
noncomputable def ofHammingFilter {a : ℝ} (hD : 0 < D)
    (F : HammingFilter (2 * D * (2 * m + 1 + 1)) 0 0 m a 1) :
    ExponentialFilter (2 * m + 1) D (a ^ 2) := by
  let N := 2 * D * (2 * m + 1 + 1)
  let p := (1 - C (N : ℝ)⁻¹ * X) * F.poly ^ 2 - 1
  have hn : 0 < (N : ℝ) := by unfold N; positivity
  have he (j : ℝ) : p.eval j = (1 - j / N) * (F.poly.eval j) ^ 2 - 1 := by
    simp only [p, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, inv_mul_eq_div]
  have hp : p.natDegree ≤ 2 * m + 1 := by
    have hl : (1 - C (N : ℝ)⁻¹ * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans natDegree_X.le))
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
    rw [natDegree_pow]
    have := F.degree
    omega
  have hf (j : ℕ) (hj : 0 < j) : p.eval (j : ℝ) ≤ 0 := by
    rw [he, sub_nonpos]
    by_cases h : j ≤ N
    · have h₁ : F.poly.eval (j : ℝ) ^ 2 ≤ 1 :=
        pow_le_one₀ (F.nonneg j h) (F.far j hj h)
      exact (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity))).trans h₁
    · exact (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((one_le_div hn).mpr (by exact_mod_cast le_of_not_ge h)))
        (sq_nonneg _)).trans zero_le_one
  refine ⟨p, hp, ?_, hf, fun j hj => ?_⟩
  · rw [he, zero_div, sub_zero, one_mul]
    exact sub_le_sub (pow_le_pow_left₀ F.left_nonneg
      (by simpa using F.near 0 le_rfl) 2) le_rfl
  · refine (abs_le.mp (abs_eval_nat_le_pow_two_div hD hp ?_ hj)).1
    intro i hi hi'
    rw [abs_le]
    refine ⟨?_, (hf i hi).trans zero_le_one⟩
    rw [he]
    have h₁ : (i : ℝ) / N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hi')
    linarith [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (F.poly.eval (i : ℝ)))]

/-- A single exponential rate over all positive degrees, with no
prefactor or threshold depending on `D`. -/
theorem exists_exp (hD : 0 < D) :
    Nonempty (ExponentialFilter d D (exp ((d : ℝ) / (40 * D)))) := by
  by_cases hd : 0 < d
  swap
  · rw [show d = 0 by omega, Nat.cast_zero, zero_div, exp_zero]
    refine ⟨⟨0, by simp, by simp, by simp, ?_⟩⟩
    intro j _
    rw [eval_zero]
    exact neg_nonpos.mpr (by positivity)
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have aux {k : ℕ} {a : ℝ} (F : ExponentialFilter k D a) (hk : k ≤ d)
      (ha : exp ((d : ℝ) / (40 * D)) ≤ a) :
      Nonempty (ExponentialFilter d D (exp ((d : ℝ) / (40 * D)))) :=
    ⟨⟨F.poly, F.degree.trans hk, (sub_le_sub ha le_rfl).trans F.origin,
      F.nonpos, F.envelope⟩⟩
  by_cases hs : d ≤ 20
  · refine aux (linear hD hd) le_rfl ?_
    have hle : (d : ℝ) / (40 * D) ≤ 1 / (2 * D) := by
      have hd' : (d : ℝ) ≤ 20 := by exact_mod_cast hs
      field_simp
      linarith
    have h₁ : (1 : ℝ) / (2 * D) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine (exp_le_exp.mpr hle).trans
      ((exp_bound_div_one_sub_of_interval (by positivity) h₁).trans ?_)
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  let k := (d - 1) / 2
  let N := 2 * D * (2 * k + 1 + 1)
  have hk : 10 ≤ k := by unfold k; omega
  have hN : 1 < N := by
    have ht := Nat.mul_le_mul_right (2 * k + 1 + 1) (show 1 ≤ 2 * D by omega)
    unfold N
    omega
  have hkN : k ≤ N - 0 := by
    have ht := Nat.mul_le_mul_right (2 * k + 1 + 1) (show 1 ≤ 2 * D by omega)
    unfold N
    omega
  obtain ⟨F⟩ := HammingFilter.quadratic (b := 0) (by exact hN) hkN
  refine aux (ofHammingFilter hD F) (by unfold k; omega) ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.sub_zero]
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : (d : ℝ) ≤ 2 * (k + 1 : ℝ) := by
    exact_mod_cast (show d ≤ 2 * (k + 1) by unfold k; omega)
  unfold N
  push_cast
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd' (show (0 : ℝ) ≤ k + 1 by positivity)]

end ExponentialFilter

end Polynomial
