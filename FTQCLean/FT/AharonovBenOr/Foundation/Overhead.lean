/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Suppression

/-!
# Number of levels and numerical overhead for the probabilistic argument

Published Theorem 12 chooses a level from the bad-path bound. Here we
isolate the choice and its polylogarithmic cost. Width, depth and gate
volume factors must still be justified for an actual simulation.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

/-- A safe level has one extra round relative to the logarithm of the
target exponent. That last round allows the top term of the geometric
sum to pay for the target without dividing by the spread budget. -/
noncomputable def targetLevel (k : Nat) (x : ℝ) : Nat :=
  ⌈Real.logb (k + 1 : ℝ) x⌉₊ + 1

theorem exponent_le_geometric {k : Nat} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    x ≤ ∑ j ∈ range (targetLevel k x), ((k + 1 : Nat) ^ j : ℝ) := by
  let b : ℝ := k + 1
  let n : Nat := ⌈Real.logb b x⌉₊
  have hb : 1 < b := by dsimp [b]; exact lt_add_of_pos_left 1 (by exact_mod_cast hk)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hpow : x ≤ b ^ n := by
    calc
      x = b ^ Real.logb b x := (Real.rpow_logb hb0 hb.ne' hx0).symm
      _ ≤ b ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
      _ = b ^ n := Real.rpow_natCast _ _
  calc
    x ≤ b ^ n := hpow
    _ ≤ ∑ j ∈ range (targetLevel k x), ((k + 1 : Nat) ^ j : ℝ) := by
      have hn : n ∈ range (targetLevel k x) := mem_range.mpr (Nat.lt_succ_self _)
      simpa [b] using single_le_sum
        (f := fun j => ((k + 1 : Nat) ^ j : ℝ))
        (fun j _ => pow_nonneg (Nat.cast_nonneg (k + 1)) j) hn

/-- A fixed multiplication factor `B` per level contributes only a power
of the target logarithm. This is a numerical statement about `B^r`, not
an assertion that a recursive circuit achieves any particular `B`. -/
theorem targetLevel_overhead {k : Nat} (hk : 0 < k)
    {B x : ℝ} (hB : 1 ≤ B) (hx : 1 ≤ x) :
    B ^ targetLevel k x ≤ B ^ 2 * x ^ Real.logb (k + 1 : ℝ) B := by
  have hb : (1 : ℝ) < k + 1 := lt_add_of_pos_left 1 (by exact_mod_cast hk)
  rw [targetLevel, pow_succ]
  calc
    _ ≤ (B * x ^ Real.logb (k + 1 : ℝ) B) * B :=
      mul_le_mul_of_nonneg_right (pow_natCeil_logb_le hb hB hx) (zero_le_one.trans hB)
    _ = _ := by ring

/-- An explicit finite-volume error guarantee, under uniform local stochastic bounds on
physical locations and no independence assumption. -/
theorem volume_bound_at_target {m k v : Nat} (hk : 0 < k) {η ε x : ℝ}
    (hη : 0 < η) (hε : 0 < ε) (hv : 0 < v) (hx : 1 ≤ x)
    (hθ0 : 0 < (m.choose (k + 1) : ℝ) * η ^ k)
    (hθ1 : (m.choose (k + 1) : ℝ) * η ^ k < 1)
    (htarget : Real.log (ε / ((v : ℝ) * η)) /
        Real.log ((m.choose (k + 1) : ℝ) * η ^ k) ≤ x) :
    (v : ℝ) * bound m k η (targetLevel k x) ≤ ε := by
  let r := targetLevel k x
  let θ : ℝ := (m.choose (k + 1) : ℝ) * η ^ k
  let δ : ℝ := ε / ((v : ℝ) * η)
  have hvη : 0 < (v : ℝ) * η := mul_pos (by exact_mod_cast hv) hη
  have he : Real.log δ / Real.log θ ≤ (∑ j ∈ range r, (k + 1) ^ j : Nat) := by
    calc
      _ ≤ x := htarget
      _ ≤ _ := by simpa only [Nat.cast_sum, Nat.cast_pow] using exponent_le_geometric hk hx
  have hpow := pow_le_of_log_div_log_le hθ0 hθ1 (div_pos hε hvη) he
  rw [bound_eq, ← mul_assoc, ← le_div_iff₀' hvη]
  exact hpow

end FTQCLean.AharonovBenOr
