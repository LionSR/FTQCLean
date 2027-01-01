/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.ErrorCharge
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How many physical errors must one allow?

Write `M = min n (w*q)`. For effective deficit `q`, the probability of
passing the coherent radius-`r` Pauli filter is exponentially small until
the quaternary entropy on `M` sites pays for `q` fair bits. In particular
the necessary radius is linear in `q` whenever either the check weight or
the ratio `n / q` stays bounded. There is no assumption on the number of
checks touching a given site.
-/

open Real Finset

namespace AtomArray.Transport

variable {n w r : ℕ} {q P : ℝ}

private theorem four_tilt {m x : ℝ} (hm : 0 < m) (hx : 0 < x)
    (h : 4 * x ≤ 3 * m) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
      m * log (1 + 3 * p) - x * log p = m * qaryEntropy 4 (x / m) := by
  let z := x / m
  have hz : 0 < z := div_pos hx hm
  have hz' : z ≤ 3 / 4 := (div_le_iff₀ hm).mpr (by linarith)
  have hy : 0 < 1 - z := by linarith
  let u := 3 * (1 - z)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨z / u, div_pos hz hu, (div_le_one hu).mpr (by unfold u; linarith), ?_⟩
  have he : 1 + 3 * (z / u) = (1 - z)⁻¹ := by unfold u; field_simp; ring
  have ha : x = m * z := (mul_div_cancel₀ x hm.ne').symm
  change _ = m * qaryEntropy 4 z
  rw [he, ha, log_div hz.ne' hu.ne', show u = 3 * (1 - z) from rfl,
    log_mul (by norm_num) hy.ne', qaryEntropy, binEntropy, log_inv, log_inv]
  norm_num
  ring

private theorem repair_cost {q m : ℝ} (hq : 0 < q) (hm : 0 ≤ m) :
    let p := q / (12 * max q m)
    0 < p ∧ p ≤ 1 ∧ m * log (1 + 3 * p) ≤ q / 4 := by
  intro p
  have hs := le_max_left q m
  have hd : 0 < 12 * max q m := by positivity
  have hp : 0 < p := div_pos hq hd
  refine ⟨hp, (div_le_one hd).mpr (by linarith), ?_⟩
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) hm).trans ?_
  rw [add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (le_max_right q m) (by positivity : 0 ≤ 3 * p)).trans_eq ?_
  unfold p
  field_simp
  ring

/-- **Optimized physical error bound**, with natural logs. At radius zero
this recovers the full independent-bit exponent. Any upper bound on the
effective number of sites can be used, in particular `n` or `w*q`. -/
theorem BallEstimate.entropy (h : BallEstimate n w r q P) (hq : 0 ≤ q) {m : ℝ}
    (hm : min (n : ℝ) (w * q) ≤ m) (hr : 4 * (r : ℝ) ≤ 3 * m) :
    P ≤ exp (m * qaryEntropy 4 (r / m) - q * log 2) := by
  rcases r.eq_zero_or_pos with rfl | hpos
  · simp only [Nat.cast_zero, zero_div, qaryEntropy_zero, mul_zero]
    refine h.charge (log_pos (by norm_num)) le_rfl fun t y z _ hy => ?_
    rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_zero, one_mul]
    simpa [hammingBallCard] using hy
  have hx : 0 < (r : ℝ) := by positivity
  have hm' : 0 < m := by linarith
  obtain ⟨p, hp, hp', he⟩ := four_tilt hm' hx hr
  refine (h.exponential hq hp hp').trans (exp_le_exp.mpr ?_)
  rw [← he, sub_right_comm]
  gcongr
  exact log_nonneg (by linarith)

/-- **Explicit repair requirement.** Allowing radius at most
`q / (6 log (12 max 1 (min (n / q) w)))` still costs `exp (-q/4)`. -/
theorem BallEstimate.repair (h : BallEstimate n w r q P) (hq : 0 < q)
    (hr : r * log (12 * max q (min (n : ℝ) (w * q)) / q) ≤ q / 6) :
    P ≤ exp (-(q / 4)) := by
  let m := min (n : ℝ) (w * q)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨hp, hp', hc⟩ := repair_cost hq hm
  refine (h.exponential hq.le hp hp').trans (exp_le_exp.mpr ?_)
  change r * log (12 * max q m / q) ≤ q / 6 at hr
  rw [← inv_div, log_inv] at hr
  linarith only [hr, hc, mul_le_mul_of_nonneg_left log_two_gt_d9.le hq.le, hq]

/-- An additive bit penalty corresponds to a multiplicative loss on
the test probability. This remains true for all tilts up to `log 2`. -/
theorem BallEstimate.rescale {b : ℝ} (h : BallEstimate n w r (q - log b / log 2) P)
    (hb : 1 ≤ b) : BallEstimate n w r q (b⁻¹ * P) := by
  have hb' := zero_lt_one.trans_le hb
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h₀ := div_nonneg (log_nonneg hb) hl.le
  refine ⟨(inv_mul_le_iff₀ hb').mpr (by rw [mul_one]; exact h.le_one.trans hb), ?_⟩
  intro η z hη hη' hc
  rw [inv_mul_le_iff₀ hb']
  refine (h.charge hη hη' hc).trans ?_
  conv_rhs => lhs; rw [← exp_log hb']
  rw [← exp_add, exp_le_exp]
  have hh := mul_le_mul_of_nonneg_left hη' h₀
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  linarith

/-- A deficit proportional to `k d / n` excludes physical repair up to
a radius of order `k d / (n log (n² / (k d)))`. -/
theorem BallEstimate.distance_cost {δ : Type} [Fintype δ] {C : StabCode δ} {d : ℕ} {b : ℝ}
    (h : BallEstimate (Fintype.card δ) w r q P)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hb : 1 ≤ b) (he : q = C.numLogical * (d : ℝ) / (b * Fintype.card δ))
    (hr : r * log (12 * b * (Fintype.card δ : ℝ) ^ 2 / (C.numLogical * (d : ℝ))) ≤
      C.numLogical * (d : ℝ) / (6 * b * Fintype.card δ)) :
    P ≤ exp (-(C.numLogical * (d : ℝ) / (4 * b * Fintype.card δ))) := by
  let n : ℝ := Fintype.card δ
  let k : ℝ := C.numLogical
  have hk' : 0 < k := Nat.cast_pos.mpr hk
  have hd₀ : 0 < d := by omega
  have hkn : k ≤ n := Nat.cast_le.mpr (by have := C.rank_add_numLogical; omega)
  have hn := hk'.trans_le hkn
  have hdn : (d : ℝ) ≤ n := Nat.cast_le.mpr (Nat.cast_le.mp
    ((StabCode.le_distance_iff.mpr hd).trans (StabCode.distance_le_card hk.ne')))
  change q = k * d / (b * n) at he
  have hb' := zero_lt_one.trans_le hb
  have hq : 0 < q := by rw [he]; positivity
  have hqn : q ≤ n := by
    rw [he, div_le_iff₀ (by positivity)]
    exact mul_le_mul hkn (hdn.trans (le_mul_of_one_le_left hn.le hb)) (by positivity) hn.le
  have hr' : r * log (12 * n / q) ≤ q / 6 := by
    rw [show 12 * n / q = 12 * b * n ^ 2 / (k * d) by rw [he]; field_simp,
      show q / 6 = k * d / (6 * b * n) by rw [he]; ring]
    exact hr
  refine (h.repair hq ?_).trans_eq ?_
  · exact (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (max_le hqn (min_le_left ..)) (by norm_num)) hq.le)) (Nat.cast_nonneg _)).trans hr'
  change exp (-(q / 4)) = exp (-(k * d / (4 * b * n)))
  rw [he]
  congr 1
  ring

end AtomArray.Transport
