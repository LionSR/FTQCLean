/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedRecursiveClock
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalAccuracy

/-!
# Signed threshold constants with the final location count

The gauge is charged for all nonempty sets of bad roots jointly. The
cardinality factor is retained, including in the level chosen before
the device errors are specified. The factor two below is a geometric
series estimate valid when the aggregate rate is at most one half.
-/

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

def limit (m : ℕ) : ℝ := 1 / (2 * 4 ^ m)
def depth (k v : ℕ) (ε : ℝ) : ℕ := PhysicalClock.depth k v (min (ε / 2) (1 / 2))

theorem limit_pos (m : ℕ) : 0 < limit m := by unfold limit; positivity
theorem limit_le (m : ℕ) : limit m ≤ 1 := by
  rw [limit, div_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)]

theorem limit_gain (m : ℕ) {k : ℕ} (hk : 0 < k) : 4 ^ m * limit m ^ k ≤ 1 / 2 := by
  have he : limit m ^ k ≤ limit m := by
    simpa only [pow_one] using pow_le_pow_of_le_one (limit_pos m).le (limit_le m) hk
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4 : ℝ) ^ m)).trans
  rw [limit, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem bernoulli (v : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (1 + q) ^ v * (1 - (v : ℝ) * q) ≤ 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (sq_nonneg q)]

theorem nonempty_estimate (v : ℕ) {q : ℝ} (hq : 0 ≤ q) (hv : (v : ℝ) * q ≤ 1 / 2) :
    (1 + q) ^ v - 1 ≤ 2 * ((v : ℝ) * q) := by
  have h := bernoulli v hq
  have hp : (1 : ℝ) ≤ (1 + q) ^ v := one_le_pow₀ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem rate_at_depth (m v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (1 + rate m k (limit m) (depth k v ε)) ^ v - 1 ≤ ε := by
  have hp := limit_pos m
  have hc := limit_gain m hk
  have ht : (v : ℝ) * rate m k (limit m) (depth k v ε) ≤ min (ε / 2) (1 / 2) := by
    rw [rate_eq, ← mul_assoc, depth]
    apply le_trans _ (geometric_at_depth v hk (by positivity))
    exact mul_le_mul
      ((mul_le_of_le_one_right (Nat.cast_nonneg v) (limit_le m)).trans
        (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
  have he := rate_bounds hp.le (limit_le m) (hc.trans (by norm_num)) (depth k v ε)
  apply (nonempty_estimate v he.1 (ht.trans (min_le_right _ _))).trans
  linarith [ht.trans (min_le_left _ _)]

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V] {m k : ℕ} {ε b : ℝ} {g : Gauge V} {W : Finset A → V}

/-- Works for the gauge of a signed superoperator evaluated at an
input state, or for a signed classical observation. -/
theorem signed_bad_at_depth (hk : 0 < k) (hε : 0 < ε)
    (wire : B × Address m (depth k (Fintype.card B) ε) → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (limit m ^ μ)) (hb : 0 ≤ b) :
    g.size (∑ F with (PhysicalClock.coarse wire k F).Nonempty, W F) ≤ ε * b :=
  (bad_le wire hm h hb (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (rate_at_depth m (Fintype.card B) hk hε) hb)

end

end FTQCLean.AharonovBenOr.SignedClock
