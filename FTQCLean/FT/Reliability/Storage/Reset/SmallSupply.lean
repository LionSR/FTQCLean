/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.SmallEntropy
import FTQCLean.FT.Reliability.Storage.Reset.SmallScale
import FTQCLean.FT.Reliability.Storage.Reset.Construction

/-!
# Equal intervals for a sublinear supply

For each fixed K, the inequalities K² k ≤ n and 160000 K⁹ n ≤ k²
leave a range of reset sizes k at all sufficiently large widths n.
Within this range the gain in lifetime per supply is bounded below
by a constant times √(nk). The constant can be taken arbitrarily
close to √(log(2)/2) by increasing K. The square root bound for
arbitrary schedules has the same leading coefficient.
-/

open Real

namespace Reliability.ExactMemory.LocalFaults.Supply

variable {n k K : ℕ} {v : ℝ}

/-- The two inequalities on the width separate the rounding and
active code costs from the main term. -/
theorem spacing_small (hK : 4 ≤ K) (hk : 0 < k)
    (hl : K ^ 2 * k ≤ n) (hu : 160000 * K ^ 9 * n ≤ k ^ 2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 2 * v ^ 2 + 17 / K ≤ log 2) :
    (v - 4 / K) * √((n : ℝ) * k) ≤ spacing n k := by
  let z := √((n : ℝ) / k)
  let w := K * ⌈z⌉₊
  let t := K * w
  have hp : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hn : (1 : ℝ) ≤ n := by
    have := (Nat.mul_pos (pow_pos (show 0 < K by omega) 2) hk).trans_le hl
    exact_mod_cast this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hz : (K : ℝ) ≤ z := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hk']
    exact_mod_cast hl
  have hz' : 0 < z := by linarith
  have he : (n : ℝ) = k * z ^ 2 := by
    unfold z
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hk'.ne']
  have hr : (k : ℝ) * z = √((n : ℝ) * k) := by
    rw [← sqrt_sq (show 0 ≤ (k : ℝ) * z by positivity), mul_pow]
    congr 1
    rw [he]
    ring
  have hw : (K : ℝ) * z ≤ w := by
    rw [show (w : ℝ) = (K : ℝ) * ⌈z⌉₊ by unfold w; push_cast; rfl]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hw' : (w : ℝ) ≤ 2 * K * z := by
    unfold w
    rw [Nat.cast_mul]
    have hc : (⌈z⌉₊ : ℝ) ≤ 2 * z := by linarith [Nat.ceil_lt_add_one hz'.le]
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)]
  have hw₀ : 0 < w := by
    exact_mod_cast (show (0 : ℝ) < w from (mul_pos (by linarith) hz').trans_le hw)
  have ht₀ := Nat.mul_pos (show 0 < K by omega) hw₀
  have ht : (t : ℝ) = K * (w : ℝ) := Nat.cast_mul _ _
  obtain ⟨hb, h₁, h₂, h₃⟩ :=
    small_parameters hp hk' hz he (by exact_mod_cast hu) (Nat.cast_nonneg _) hw' ht
  have hm : K * activeSize t ≤ n := by unfold activeSize; exact_mod_cast h₃
  have hm' : activeSize t < n := by
    have := Nat.mul_le_mul_right (activeSize t) hK
    have hn' : 1 ≤ n := by exact_mod_cast hn
    omega
  have hq : 0 ≤ 1 / 2 - v / z := by
    rw [sub_nonneg, div_le_iff₀ hz']
    linarith
  have hc := small_cost hp hn hk' hz he hb hv hv' ha
  have hh := spacing_entropy (t := t) ht₀ hw₀ hm' hk hq hc
  rw [← hr]
  exact small_time hp hk' hz he hw ht hv' (Nat.cast_nonneg _) h₁ h₂ (by exact_mod_cast hm) hh

end Reliability.ExactMemory.LocalFaults.Supply
