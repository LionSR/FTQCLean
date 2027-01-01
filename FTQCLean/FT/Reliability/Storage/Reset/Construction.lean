/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Interval

/-!
# An entropy criterion for a periodic reset

Give the inactive register an initial radius qN rounded up, where N
is its width. The cost in pure qubits is at most the entropy deficit
of this ball plus the logarithm of N+1 and the single auxiliary qubit
on the active sites. The time bound accounts for both the rounding
of the radius and the last incomplete group of t rounds.
-/

open Real

namespace Reliability.ExactMemory.LocalFaults.Supply

open Harper

variable {N n k r t w : ℕ} {q : ℝ}

private theorem sufficient (hn : 0 < N) (hr : 2 * r ≤ N)
    (hq : 0 ≤ q) (hl : q * N ≤ r)
    (hk : N * (log 2 - binEntropy q) + log (N + 1) + log 2 ≤ k * log 2) :
    2 ^ (N + 1) ≤ hammingBallCard 2 N r * 2 ^ k := by
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hu : (r : ℝ) / N ≤ 2⁻¹ := by
    rw [div_le_iff₀ hn']
    have hh : 2 * (r : ℝ) ≤ N := by exact_mod_cast hr
    linarith
  have hq' := (le_div_iff₀ hn').mpr hl
  have ha := binEntropy_strictMonoOn.monotoneOn ⟨hq, hq'.trans hu⟩
    ⟨hq.trans hq', hu⟩ hq'
  have hv : 0 < (hammingBallCard 2 N r : ℝ) := by
    exact_mod_cast hammingBallCard_pos 2 N r
  have he := exp_qaryEntropy_le_succ_mul_hammingBallCard (q := 2) (by decide)
    (show r ≤ N by omega)
  rw [qaryEntropy_two] at he
  have hh := log_le_log (exp_pos _) he
  rw [log_exp, log_mul (by positivity) hv.ne'] at hh
  suffices (2 : ℝ) ^ (N + 1) ≤ hammingBallCard 2 N r * 2 ^ k by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hv.ne' (by positivity),
    log_pow, log_pow, Nat.cast_add, Nat.cast_one]
  linarith only [hk, hh, mul_le_mul_of_nonneg_left ha hn'.le]

private theorem blocks (N r : ℕ) (hw : 0 < w) (t : ℕ) (hr : r * (2 * w + 1) ≤ w * N) :
    ∃ b : ℕ, (r + b * (t + w)) * (2 * w + 1) ≤ w * N ∧
      w * N < (r + (b + 1) * (t + w)) * (2 * w + 1) := by
  let u := w * N / (2 * w + 1)
  let b := (u - r) / (t + w)
  have he : r ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr hr
  refine ⟨b, (Nat.le_div_iff_mul_le (by omega)).mp ?_, (Nat.div_lt_iff_lt_mul (by omega)).mp ?_⟩
  · have hh : b * (t + w) ≤ u - r := Nat.div_mul_le_self _ _
    change _ ≤ u
    omega
  have hh : u - r < (b + 1) * (t + w) := (Nat.div_lt_iff_lt_mul (by omega)).mp
    (Nat.lt_succ_self b)
  change u < _
  omega

/-- Rounding the radius costs less than one unit. Rounding the time
down to the end of a complete group costs less than t rounds. -/
theorem spacing_entropy (ht : 0 < t) (hw : 0 < w) (ha : activeSize t < n) (hp : 0 < k)
    (hq : 0 ≤ q)
    (hk : n * (log 2 - binEntropy q) + log (n + 1) + log 2 ≤ k * log 2) :
    ((w : ℝ) / (2 * w + 1) - q) * (n - (activeSize t : ℝ)) ≤
      (1 + (w : ℝ) / t) * (spacing n k + (t : ℝ)) + 1 := by
  let N := n - activeSize t
  let r := ⌈q * N⌉₊
  have hn : 0 < N := by unfold N; omega
  have he : (n : ℝ) - activeSize t = N := (Nat.cast_sub ha.le).symm
  have hr : (r : ℝ) < q * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hl : q * N ≤ r := Nat.le_ceil _
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hw' : 0 < (w : ℝ) := by exact_mod_cast hw
  rw [he, sub_mul, div_mul_eq_mul_div]
  rcases le_or_gt (r * (2 * w + 1)) (w * N) with hb | hb
  · have hsmall : 2 * r ≤ N := by
      apply Nat.le_of_mul_le_mul_left _ hw
      rw [show w * (2 * r) = r * (2 * w) by ring]
      exact (Nat.mul_le_mul_left r (Nat.le_succ _)).trans hb
    have hu : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n from Nat.sub_le _ _)
    have hv := sufficient hn hsmall hq hl (k := k)
      ((add_le_add_left (add_le_add
        (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr binEntropy_le_log_two))
        (log_le_log (by positivity) (by linarith))) _).trans hk)
    obtain ⟨b, h₁, h₂⟩ := blocks N r hw t hb
    have hs : (b : ℝ) * t ≤ spacing n k := by exact_mod_cast spacing_lower hw ha.le hp hv h₁
    have h₃ : (w : ℝ) * N / (2 * w + 1) < r + (b + 1) * ((t : ℝ) + w) := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast h₂
    have h₄ := mul_le_mul_of_nonneg_left (add_le_add_left hs (t : ℝ))
      (show 0 ≤ 1 + (w : ℝ) / t by positivity)
    have h₅ : (1 + (w : ℝ) / t) * (b * t + (t : ℝ)) = (b + 1) * ((t : ℝ) + w) := by
      field_simp
    rw [h₅] at h₄
    linarith only [hr, h₃, h₄]
  have h₃ : (w : ℝ) * N / (2 * w + 1) < r := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hb
  linarith only [h₃, hr, (show 0 ≤ (1 + (w : ℝ) / t) * (spacing n k + (t : ℝ)) by positivity)]

end Reliability.ExactMemory.LocalFaults.Supply
