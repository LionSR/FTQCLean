/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ReportGrowth
import FTQCLean.FT.Noise.CountRadius

/-!
# Fixed-length communication at the count radius

For `m = nq` and `x = k log 2` let `y ≥ m` solve `F(m,y) = x`.
A cap of `⌈y⌉` reports is sufficient for error `2⁻ᵏ`.
Conversely, any reliable code has to get at least half of a whole
shell right, at any size `t ≤ (1 − y/n)y − √(2y) − 1`. In particular
the converse allows arbitrary encoders with no hard cap.
-/

open Finset Real IsLocalStochastic IsLocalStochastic.Count

namespace SparseReports

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]
  {k n b t : ℕ} {y q m c : ℝ}

private theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem exp_precision (k : ℕ) : exp (-(k * log 2)) = 1 / 2 ^ k := by
  rw [exp_neg,exp_natCast_mul,exp_log (by norm_num : (0 : ℝ) < 2),one_div]

/-- Count radius for `k` bits of precision. -/
def size (n : ℕ) (q : ℝ) (k : ℕ) := radius (n * q) (k * log 2)

theorem size_spec (hm : 0 < n * q) (k : ℕ) :
    n * q ≤ size n q k ∧ deviation (n * q) (size n q k) = k * log 2 :=
  radius_spec hm (mul_nonneg (Nat.cast_nonneg _) log_two.le)

/-- **Achievability at the rounded radius.** -/
theorem feasible_size (hm : 0 < n * q) (k : ℕ) :
    Feasible n q k (bits n ⌈size n q k⌉₊) := by
  refine from_cap fun w hw => ?_
  have hs := size_spec hm k
  have hh := deviation_upper hw (by simpa using hm : 0 < Fintype.card (Fin n) * q)
    (by simpa using hs.1 : Fintype.card (Fin n) * q ≤ size n q k)
  rw [Fintype.card_fin,hs.2,exp_precision] at hh
  refine le_trans ?_ hh
  refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun S _ _ => hw.nonneg S)
  exact mem_filter.mpr ⟨mem_univ _,(Nat.le_ceil _).trans
    (Nat.cast_le.mpr (mem_filter.mp hS).2.le)⟩

private theorem save_one (hm : 0 < m) (hc : 0 < c) (hc' : c ≤ 1)
    (ht : c * m ≤ (t : ℝ) + 1) (hy : 0 < y)
    (hu : (t : ℝ) + 1 + √(2 * y) ≤ c * y) :
    deviation (c * m) (t + 1) + 1 ≤ deviation m y := by
  have ha : (t : ℝ) + 1 ≤ c * y := by linarith [sqrt_nonneg (2 * y)]
  have hb : c * y ≤ y := mul_le_of_le_one_left hy.le hc'
  have hh := deviation_incr (mul_pos hc hm) (by positivity) ha
  have hp := mul_nonneg (sub_nonneg.mpr ha)
    (log_nonneg ((one_le_div (mul_pos hc hm)).mpr ht))
  have hsq : 1 ≤ (c * y - (t + 1))^2 / (c * y + (t + 1)) := by
    rw [one_le_div (by positivity)]
    have h : √(2 * y) ≤ c * y - (t + 1) := by linarith
    refine le_trans ?_ (pow_le_pow_left₀ (sqrt_nonneg _) h 2)
    rw [sq_sqrt (by positivity)]
    linarith only [ha,hb]
  rw [deviation_scale hc] at hh
  linarith only [hh,hp,hsq,mul_le_of_le_one_left (deviation_nonneg hm hy) hc']

private theorem sharp_large (hm : 0 < n * q) (hq : q ≤ 1) (hk : 1 ≤ k) (hy : y < n)
    (hy' : y = size n q k) (hu : (t : ℝ) + 1 + √(2 * y) ≤ (1 - y / n) * y) :
    2 * (1 / 2 ^ k) ≤ sharp n t q := by
  have hq' := pos_of_mul_pos_right hm (Nat.cast_nonneg _)
  have hs := size_spec hm k
  rw [← hy'] at hs
  have hp := hm.trans_le hs.1
  have hn := hp.trans hy
  let c : ℝ := 1 - y / n
  have hc : 0 < c := sub_pos.mpr ((div_lt_one hn).mpr hy)
  have hc' : c ≤ 1 := sub_le_self _ (by positivity)
  have ht : (t : ℝ) ≤ y := by
    have he := mul_le_of_le_one_left hp.le hc'
    change _ ≤ c * y at hu
    linarith [sqrt_nonneg (2 * y)]
  have ht' : t ≤ n := by exact_mod_cast ht.trans hy.le
  by_cases h : (t : ℝ) ≤ n * q
  · have he : order n t q = 0 := Nat.eq_zero_of_le_zero
      ((order_le_iff ht' hq).mpr (by simpa [mul_comm] using h))
    simp only [sharp, he, bound, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, div_one]
    rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
    exact le_self_pow₀ (by norm_num) (by omega)
  have ha := save_one hm hc hc' (by linarith [mul_le_of_le_one_left hm.le hc']) hp hu
  have hl : c * (n * q) ≤ ((n : ℝ) - t) * q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (sub_le_sub_left ht (n : ℝ)) hq'.le)
    unfold c
    field_simp
  refine le_trans ?_ (deviation_lower (mul_pos hc hm) ht' hq'.le hl (order_le ht' hq'.le hq))
  rw [← exp_precision, ← exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  linarith only [ha,hs.2,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Finite converse at the count radius.** -/
theorem Code.Reliable.size_lower {C : Code X b} (hw : C.Reliable q (1 / 2 ^ k))
    (hm : 0 < Fintype.card X * q) (hq : q ≤ 1) (hk : 1 ≤ k)
    (hy : y < Fintype.card X) (hy' : y = size (Fintype.card X) q k)
    (ht : 1 ≤ t) (hu : (t : ℝ) + 1 + √(2 * y) ≤ (1 - y / Fintype.card X) * y) :
    t * BinaryRate.bits (y / Fintype.card X) ≤ (b : ℝ) + 1 := by
  have hp := hm.trans_le ((size_spec hm k).1.trans_eq hy'.symm)
  have hn := hp.trans hy
  have hx : y / Fintype.card X ≤ 1 := ((div_lt_one hn).mpr hy).le
  have ht' : (t : ℝ) ≤ y := by
    have he := mul_le_of_le_one_left hp.le
      (sub_le_self (1 : ℝ) (by positivity : 0 ≤ y / Fintype.card X))
    linarith [sqrt_nonneg (2 * y)]
  have ht'' : t ≤ Fintype.card X := by exact_mod_cast ht'.trans hy.le
  have h := sharp_large hm hq hk hy hy' hu
  have hq' := pos_of_mul_pos_right hm (Nat.cast_nonneg _)
  have hh := hw.necessary ht'' hq'.le hq
  rw [← Nat.cast_one, ← Nat.cast_add]
  refine shell_lower (div_pos hp hn) hx ht (by rw [mul_div_cancel₀ _ hn.ne']; exact ht') ?_
  rw [pow_succ]
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) h)
  linarith only [hh,mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg (α := ℝ) ((Fintype.card X).choose t))]

end

end SparseReports
