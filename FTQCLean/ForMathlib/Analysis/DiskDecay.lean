/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.GridSampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exponential decay propagated through a bounded disk

A polynomial of arbitrary degree is bounded by one on the unit circle.
An exponentially small bound on a fixed subinterval of the open unit
disk implies an exponentially small bound at the origin. All constants
are explicit, including the effect of rounding the number of samples.
-/

open Real Polynomial

namespace DiskSampling

noncomputable section

variable {w r a b D : ℝ} {n : ℕ}

/-- Cost per sample for a segment of length `w`. -/
def factor (w : ℝ) := 8 * exp 1 / w

/-- Decay rate certified at the center. -/
def decay (r w b : ℝ) := b * (1 - r) / (1 - r + log (factor w))

theorem factor_gt_one (hw : 0 < w) (hw' : w ≤ 2) : 1 < factor w := by
  rw [factor,lt_div_iff₀ hw]
  linarith [Real.add_one_le_exp 1]

theorem decay_pos (hw : 0 < w) (hw' : w ≤ 2) (hr : r < 1) (hb : 0 < b) :
    0 < decay r w b :=
  div_pos (mul_pos hb (sub_pos.mpr hr))
    (add_pos (sub_pos.mpr hr) (log_pos (factor_gt_one hw hw')))

private theorem choose_resolution (hw : 0 < w) (hw' : w ≤ 2) (hr : 0 ≤ r)
    (hr' : r < 1) (hb : 0 < b) (n : ℕ) :
    ∃ d : ℕ, 0 < d ∧ r ^ d ≤ exp (-(decay r w b * n)) ∧
      factor w ^ d * exp (-(b * n)) ≤ factor w * exp (-(decay r w b * n)) := by
  have h₀ := factor_gt_one hw hw'
  have hf := zero_lt_one.trans h₀
  have hu := sub_pos.mpr hr'
  have hl := log_pos h₀
  have ht := add_pos hu hl
  let z := b * n / (1 - r + log (factor w))
  let d := ⌊z⌋₊ + 1
  have hz : 0 ≤ z := div_nonneg (by positivity) ht.le
  have hd : z < d := by unfold d; push_cast; exact Nat.lt_floor_add_one z
  have hd' : (d : ℝ) ≤ z + 1 := by
    unfold d
    push_cast
    exact add_le_add_left (Nat.floor_le hz) _
  have he : decay r w b * n = z * (1 - r) := by
    unfold decay z
    ring
  refine ⟨d,Nat.succ_pos _,?_,?_⟩
  · have ha : r ≤ exp (r-1) := by linarith [Real.add_one_le_exp (r-1)]
    refine (pow_le_pow_left₀ hr ha d).trans ?_
    rw [← exp_natCast_mul, Real.exp_le_exp,he]
    linarith only [mul_le_mul_of_nonneg_right hd.le hu.le]
  have hzz : z * (1 - r + log (factor w)) = b * n := div_mul_cancel₀ _ ht.ne'
  have hi : factor w ^ d = exp (d * log (factor w)) := by rw [exp_natCast_mul,exp_log hf]
  rw [hi,← Real.exp_add,he]
  conv_rhs =>
    lhs
    rw [← exp_log hf]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hzz,mul_le_mul_of_nonneg_right hd' hl.le]

/-- **Exponential propagation**, uniform over all polynomial degrees. -/
theorem exp_bound {P : ℂ[X]} (hw : 0 < w) (hr : 0 ≤ r)
    (hr' : r < 1) (ha : -r ≤ a) (ha' : a + w ≤ r) (hb : 0 < b) (hD : 0 ≤ D)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1)
    (hp : ∀ x ∈ Set.Icc a (a + w), ‖P.eval (x : ℂ)‖ ≤ D * exp (-(b * n))) :
    ‖P.eval 0‖ ≤ (1 + 2 * factor w * D) * exp (-(decay r w b * n)) := by
  obtain ⟨d,hd,h₁,h₂⟩ := choose_resolution hw (by linarith) hr hr' hb n
  have hi := interval hw hd hr hr'.le ha ha' zero_le_one (by positivity) h hp
  change _ ≤ r^d * 1 + 2 * (factor w ^ d * (D * exp (-(b * n)))) at hi
  linarith only [hi,h₁,mul_le_mul_of_nonneg_left h₂ hD]

end

end DiskSampling
