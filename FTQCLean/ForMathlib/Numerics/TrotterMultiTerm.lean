/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.ExpLipschitz

/-!
# First-order Trotter error for many terms

Let `𝔸` be a complete normed `ℝ`-algebra and `H = A₁ + ⋯ + A_L` a list of terms with
`S = ‖A₁‖ + ⋯ + ‖A_L‖`. Write `P(a) = exp a₁ ⋯ exp a_L` (ordered product).

* `norm_prod_exp_sub_le`: with `s = ∑ ‖aⱼ‖`,
  `‖P(a) - 1 - ∑ aⱼ‖ ≤ e^s - 1 - s` and `‖P(a) - 1‖ ≤ e^s - 1`.
  The proof is a majorant induction based on the identity
  `e^{s+t} - 1 - s - t = (e^s - 1)(e^t - 1) + (e^s - 1 - s) + (e^t - 1 - t)`.
* `local_error`: `‖P(a) - exp (∑ aⱼ)‖ ≤ 2 (e^s - 1 - s)`, hence `≤ 2 s²` for `s ≤ 1`.
* `trotter_error`: for `n ≥ S`, `n > 0`,
  `‖exp (∑ Aⱼ) - P(A/n)ⁿ‖ ≤ 2 S² e^S / n`.

The constant `2` does not depend on the number `L` of terms; this improves the constant `7` of
the two-term bound in `TrotterError.trotter_error`.

## References

* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X 11 (2021).
* M. Suzuki, *General theory of fractal path integrals with applications to many-body theories
  and statistical physics*, J. Math. Phys. 32 (1991).
-/

open NormedSpace

namespace TrotterMultiTerm

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- The sum of the norms of a list. -/
def normSum (l : List 𝔸) : ℝ := (l.map norm).sum

omit [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma normSum_nonneg (l : List 𝔸) : 0 ≤ normSum l := by
  induction l with
  | nil => simp [normSum]
  | cons b l ih => simp only [normSum, List.map_cons, List.sum_cons] at ih ⊢; positivity

omit [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma norm_sum_le (l : List 𝔸) : ‖l.sum‖ ≤ normSum l := by
  induction l with
  | nil => simp [normSum]
  | cons b l ih =>
    simp only [normSum, List.map_cons, List.sum_cons] at ih ⊢
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma normSum_smul (c : ℝ) (hc : 0 ≤ c) (l : List 𝔸) :
    normSum (l.map (c • ·)) = c * normSum l := by
  induction l with
  | nil => simp [normSum]
  | cons b l ih =>
    simp only [normSum, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [ih, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    ring

/-- `e^r - 1 - r` is monotone on `[0, ∞)`. -/
lemma exp_sub_one_sub_mono {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    Real.exp r - 1 - r ≤ Real.exp t - 1 - t := by
  have h1 : Real.exp (t - r) - 1 ≥ t - r := by linarith [Real.add_one_le_exp (t - r)]
  have h2 : Real.exp t = Real.exp r * Real.exp (t - r) := by rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp r := Real.one_le_exp hr
  nlinarith

/-- **Majorant bound** for an ordered product of exponentials. -/
theorem norm_prod_exp_sub_le (l : List 𝔸) :
    ‖(l.map exp).prod - 1 - l.sum‖ ≤ Real.exp (normSum l) - 1 - normSum l ∧
      ‖(l.map exp).prod - 1‖ ≤ Real.exp (normSum l) - 1 := by
  induction l with
  | nil => simp [normSum]
  | cons b l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [normSum, List.map_cons, List.prod_cons, List.sum_cons] at ih1 ih2 ⊢
    set Q := (l.map exp).prod
    set σ := l.sum
    set s := (l.map norm).sum
    set t := ‖b‖
    have hb1 := TrotterError.norm_exp_sub_one_sub_le b
    have hb2 := ExpLipschitz.norm_exp_sub_one_le b
    have hE : Real.exp (t + s) = (Real.exp t - 1) * (Real.exp s - 1) + (Real.exp t - 1) +
        (Real.exp s - 1) + 1 := by rw [Real.exp_add]; ring
    have hs : 0 ≤ s := normSum_nonneg l
    have hes : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
    have het : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp (norm_nonneg b)]
    have hprod : ‖(exp b - 1) * (Q - 1)‖ ≤ (Real.exp t - 1) * (Real.exp s - 1) :=
      (norm_mul_le _ _).trans (mul_le_mul hb2 ih2 (norm_nonneg _) het)
    constructor
    · have e : exp b * Q - 1 - (b + σ) = (exp b - 1) * (Q - 1) + (exp b - 1 - b) +
          (Q - 1 - σ) := by noncomm_ring
      rw [e, hE]
      have n1 := norm_add_le ((exp b - 1) * (Q - 1) + (exp b - 1 - b)) (Q - 1 - σ)
      have n2 := norm_add_le ((exp b - 1) * (Q - 1)) (exp b - 1 - b)
      linarith
    · have e : exp b * Q - 1 = (exp b - 1) * (Q - 1) + (exp b - 1) + (Q - 1) := by noncomm_ring
      rw [e, hE]
      have n1 := norm_add_le ((exp b - 1) * (Q - 1) + (exp b - 1)) (Q - 1)
      have n2 := norm_add_le ((exp b - 1) * (Q - 1)) (exp b - 1)
      linarith

/-- **Local error**: `‖exp a₁ ⋯ exp a_L - exp (a₁ + ⋯ + a_L)‖ ≤ 2 (e^s - 1 - s)`. -/
theorem local_error (l : List 𝔸) :
    ‖(l.map exp).prod - exp l.sum‖ ≤ 2 * (Real.exp (normSum l) - 1 - normSum l) := by
  have h1 := (norm_prod_exp_sub_le l).1
  have h2 := TrotterError.norm_exp_sub_one_sub_le l.sum
  have h3 := exp_sub_one_sub_mono (norm_nonneg _) (norm_sum_le l)
  have e : (l.map exp).prod - exp l.sum = ((l.map exp).prod - 1 - l.sum) -
      (exp l.sum - 1 - l.sum) := by abel
  rw [e]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **Local error**, quadratic form: `≤ 2 s²` when `s ≤ 1`. -/
theorem local_error_sq (l : List 𝔸) (hs : normSum l ≤ 1) :
    ‖(l.map exp).prod - exp l.sum‖ ≤ 2 * normSum l ^ 2 := by
  refine (local_error l).trans ?_
  have h := Real.abs_exp_sub_one_sub_id_le (x := normSum l)
    (by rwa [abs_of_nonneg (normSum_nonneg l)])
  linarith [le_abs_self (Real.exp (normSum l) - 1 - normSum l)]

/-- **First-order Trotter error** for `L` terms: for `n ≥ S = ∑ ‖Aⱼ‖`, `n > 0`,
`‖exp (∑ Aⱼ) - (exp (A₁/n) ⋯ exp (A_L/n))ⁿ‖ ≤ 2 S² e^S / n`. -/
theorem trotter_error (A : List 𝔸) {n : ℕ} (hn : 0 < n) (hS : normSum A ≤ n) :
    ‖exp A.sum - ((A.map ((n : ℝ)⁻¹ • ·)).map exp).prod ^ n‖ ≤
      2 * normSum A ^ 2 * Real.exp (normSum A) / n := by
  set S := normSum A
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := A.map ((n : ℝ)⁻¹ • ·)
  have hs : normSum a = S / n := by
    rw [normSum_smul _ (inv_nonneg.2 hn'.le)]; ring
  have hs1 : normSum a ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hX : exp A.sum = exp a.sum ^ n := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_nsmul]; congr 1
    rw [← List.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne',
      one_smul]
  rw [hX]
  set M := Real.exp (S / n)
  have hXM : ‖exp a.sum‖ ≤ M :=
    (TrotterError.norm_exp_le _).trans (Real.exp_le_exp.2 ((norm_sum_le a).trans hs.le))
  have hYM : ‖(a.map exp).prod‖ ≤ M := by
    have h := (norm_prod_exp_sub_le a).2
    rw [hs] at h
    have := norm_le_insert' ((a.map exp).prod) 1
    rw [norm_one] at this
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel := TrotterError.norm_pow_sub_pow_le hXM hYM m
  rw [norm_sub_rev (exp a.sum)] at htel
  have hloc := local_error_sq a hs1
  have hS0 : 0 ≤ S := normSum_nonneg A
  have hMm : M ^ m ≤ Real.exp S := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_div_assoc']
    refine div_le_of_le_mul₀ hn'.le hS0 ?_
    push_cast
    nlinarith
  calc ‖exp a.sum ^ (m + 1) - (a.map exp).prod ^ (m + 1)‖
      ≤ (m + 1) * M ^ m * ‖(a.map exp).prod - exp a.sum‖ := htel
    _ ≤ (m + 1) * Real.exp S * (2 * (S / (m + 1 : ℕ)) ^ 2) := by
        rw [← hs]; gcongr
    _ = 2 * S ^ 2 * Real.exp S / (m + 1 : ℕ) := by
        push_cast; field_simp

end TrotterMultiTerm
