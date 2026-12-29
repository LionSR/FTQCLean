/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChebyshevFilter
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact zeros for the first exceptional Hamming shells

A scaled Chebyshev polynomial places a zero at one chosen grid point
while staying bounded on the whole tail. Multiplying such factors for
the first `k` points costs degree at most `π √(N−b) √k + k`. Apply the
continuous Chebyshev estimate only after removing these points.

This is a polynomial version of using exact searches for the first
few possible numbers of marked items. See Buhrman, Cleve, de Wolf and
Zalka, arXiv:cs/9904019, Theorem 4, and de Wolf, arXiv:0802.1816,
p. 7. The shift by `b` keeps the construction valid with an exceptional
ball and a coherent input ball.
-/

namespace Polynomial.HammingFilter

open Real Chebyshev

variable {N b j k r ℓ : ℕ}

private theorem one_sub_cos_bound (x : ℝ) : 1 - cos x ≤ x ^ 2 / 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at h
  have he := cos_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num)] at he
  linarith [sin_sq_add_cos_sq (x / 2)]

private theorem slope_bound (hN : 0 < N) (hj : 0 < j) (d : ℕ)
    (hd : π / 2 * √N / √j ≤ (d : ℝ)) :
    (1 - cos (π / d)) / j * N ≤ 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hd' : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have h := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mp hd) 2
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), div_pow] at h
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (one_sub_cos_bound (π / d)) hj'.le) (Nat.cast_nonneg _)).trans ?_
  field_simp
  linarith

private theorem exists_factor (b : ℕ) (hN : b < N) (hj : 0 < j) :
    ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ π / 2 * √(↑(N - b) : ℝ) / √j + 1 ∧
      (∀ i : ℕ, i ≤ b → 1 ≤ p.eval (i : ℝ)) ∧
      (∀ i : ℕ, b < i → i ≤ N → p.eval (i : ℝ) ∈ Set.Icc 0 1) ∧
      p.eval ((b : ℝ) + j) = 0 := by
  have h₀ : 0 < N - b := by omega
  let d := ⌈π / 2 * √(↑(N - b) : ℝ) / √j⌉₊
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  let c := (1 - cos (π / d)) / (j : ℝ)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
  have hc' : c * (↑(N - b) : ℝ) ≤ 2 := slope_bound h₀ hj d (Nat.le_ceil _)
  let L : Polynomial ℝ := 1 - C c * (X - C (b : ℝ))
  let p := C (1 / 2 : ℝ) * ((T ℝ d).comp L + 1)
  have hl : L.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_sub_C, natDegree_X]
  have hp : p.natDegree ≤ d := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_add_one, natDegree_comp, natDegree_T]
    simpa using Nat.mul_le_mul_left d hl
  have he (i : ℝ) : p.eval i = (1 / 2) * ((T ℝ d).eval (1 - c * (i - b)) + 1) := by
    simp only [p, L, eval_mul, eval_C, eval_add, eval_comp, eval_sub, eval_X, eval_one]
  refine ⟨p, (Nat.cast_le.mpr hp).trans (Nat.ceil_lt_add_one (by positivity)).le, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : (i : ℝ) ≤ b := by exact_mod_cast hi
    rw [he]
    have h : 1 ≤ 1 - c * (i - b) := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hi')]
    linarith [one_le_eval_T_real d h]
  · intro i hi hi'
    have h₁ : (b : ℝ) < i := by exact_mod_cast hi
    have h₂ : (i : ℝ) ≤ N := by exact_mod_cast hi'
    have h : 1 - c * (i - b) ∈ Set.Icc (-1) 1 := by
      constructor
      · have hi₀ : (i : ℝ) - b ≤ ↑(N - b) := by rw [Nat.cast_sub hN.le]; linarith
        linarith [mul_le_mul_of_nonneg_left hi₀ hc]
      · exact sub_le_self _ (mul_nonneg hc (sub_nonneg.mpr h₁.le))
    have hh := eval_T_real_mem_Icc d h
    rw [he]
    constructor <;> linarith [hh.1, hh.2]
  · have hj' : (j : ℝ) ≠ 0 := by positivity
    have hd' : (d : ℝ) ≠ 0 := by positivity
    have ht : 1 - c * ((b : ℝ) + j - b) = cos (π / d) := by
      unfold c
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hj', sub_sub_cancel]
    rw [he, ht, T_real_cos, Int.cast_natCast, mul_div_cancel₀ _ hd', cos_pi]
    norm_num

private theorem degree_step (N k : ℕ) :
    π * √N * √k + k + (π / 2 * √N / √((k : ℝ) + 1) + 1) ≤
      π * √N * √((k : ℝ) + 1) + ((k : ℝ) + 1) := by
  have h₀ : 0 < √((k : ℝ) + 1) := by positivity
  have h : 1 / (2 * √((k : ℝ) + 1)) ≤ √((k : ℝ) + 1) - √k := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√((k : ℝ) + 1) - √k), sq_sqrt (Nat.cast_nonneg k),
      sq_sqrt (show 0 ≤ (k : ℝ) + 1 by positivity)]
  have he : π / 2 * √N / √((k : ℝ) + 1) = π * √N * (1 / (2 * √((k : ℝ) + 1))) := by
    field_simp
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ π * √N by positivity)]

private theorem exists_zeros (b k : ℕ) (hN : b < N) :
    ∃ p : Polynomial ℝ, (p.natDegree : ℝ) ≤ π * √(↑(N - b) : ℝ) * √k + k ∧
      (∀ i : ℕ, i ≤ b → 1 ≤ p.eval (i : ℝ)) ∧
      (∀ i : ℕ, b < i → i ≤ N → p.eval (i : ℝ) ∈ Set.Icc 0 1) ∧
      ∀ i : ℕ, b < i → i ≤ b + k → p.eval (i : ℝ) = 0 := by
  induction k with
  | zero =>
    exact ⟨1, by simp, by simp, fun _ _ _ => by simp, fun _ hi hi' => by omega⟩
  | succ k ih =>
    obtain ⟨p, hp, hl, hu, hz⟩ := ih
    obtain ⟨q, hq, hl', hu', hz'⟩ := exists_factor b hN (Nat.succ_pos k)
    refine ⟨p * q, ?_, ?_, ?_, ?_⟩
    · have hh : ((p * q).natDegree : ℝ) ≤ (p.natDegree : ℝ) + q.natDegree := by
        exact_mod_cast natDegree_mul_le (p := p) (q := q)
      refine (hh.trans (add_le_add hp hq)).trans ?_
      simpa only [Nat.cast_succ] using degree_step (N - b) k
    · intro i hi
      rw [eval_mul]
      exact one_le_mul_of_one_le_of_one_le (hl i hi) (hl' i hi)
    · intro i hi hi'
      rw [eval_mul]
      have ha := hu i hi hi'
      have hb := hu' i hi hi'
      exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
    · intro i hi hi'
      rw [eval_mul]
      by_cases h : i ≤ b + k
      · rw [hz i hi h, zero_mul]
      · rw [show i = b + (k + 1) by omega, Nat.cast_add, hz', mul_zero]

/-- **Discrete Hamming separation.** Spend part of the degree on exact
zeros in the first `k` shells beyond the exceptional ball, and use the
remaining `j` degrees to suppress the rest. -/
theorem discrete (hr : r ≤ b) (hb : b + k + 1 < N)
    (hℓ : π * √(↑(N - b) : ℝ) * √k + k + j ≤ (ℓ : ℝ)) :
    Nonempty (HammingFilter N b r ℓ (gain N (b + k) r j) 1) := by
  obtain ⟨p, hp, hl, hu, hz⟩ := exists_zeros b k (show b < N by omega)
  let F := chebyshev (show r ≤ b + k by omega) hb j
  refine ⟨⟨p * F.poly, ?_, F.left_nonneg, zero_le_one, ?_, ?_, ?_⟩⟩
  · have hd : p.natDegree + j ≤ ℓ := by
      exact_mod_cast (show (p.natDegree : ℝ) + j ≤ ℓ by linarith)
    exact natDegree_mul_le.trans ((Nat.add_le_add_left F.degree _).trans hd)
  · intro i hi
    rw [eval_mul]
    exact mul_nonneg (if h : i ≤ b then zero_le_one.trans (hl i h)
      else (hu i (lt_of_not_ge h) hi).1) (F.nonneg i hi)
  · intro i hi
    rw [eval_mul]
    exact (F.near i hi).trans (le_mul_of_one_le_left (F.nonneg i (by omega))
      (hl i (hi.trans hr)))
  · intro i hi hi'
    rw [eval_mul]
    by_cases h : i ≤ b + k
    · rw [hz i hi h, zero_mul]
      exact zero_le_one
    · exact (mul_le_of_le_one_left (F.nonneg i hi') (hu i hi hi').2).trans
        (F.far i (lt_of_not_ge h) hi')

end Polynomial.HammingFilter
