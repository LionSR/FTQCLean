/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Detection
import FTQCLean.FT.Counting.Leakage.Optimum

/-!
# How reliable do the leak flags need to be?

For independent starts at rate `p` and miss probability `μ`, the relevant
rate is `max (mp) √(mpμ)`. Sizing with this rate gives an achievable
bit budget and a necessary budget with the same leading coefficient.
No extra detector bits are needed to handle missed starts.
-/

namespace Toric.Extraction.Leakage.Partial

variable {L T m ℓ k b : ℕ} {p μ : ℝ} {hL : 2 ≤ L}

/-- Effective physical rate with incomplete detection. -/
noncomputable def effective (m : ℕ) (p μ : ℝ) :=
  max (m * p) (Real.sqrt (m * p * μ))

theorem effective_nonneg (m : ℕ) (p μ : ℝ) : 0 ≤ effective m p μ :=
  le_max_of_le_right (Real.sqrt_nonneg _)

/-- If the miss probability is at most the leak probability accumulated
over a window, the second term costs no extra bits. -/
theorem effective_eq (hp : 0 ≤ p) (hu : μ ≤ m * p) : effective m p μ = m * p := by
  unfold effective
  apply max_eq_left
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, by rw [sq]; gcongr⟩

/-- Uniform dyadic envelope for the ratio. -/
theorem ratio_le_effective (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    (m : ℕ) :
    ratio m 0 (seen p μ) (unseen p μ) ≤ 2048 * effective m p μ := by
  let z := effective m p μ
  have hz : 0 ≤ z := effective_nonneg _ _ _
  have h₁ : m * seen p μ ≤ z :=
    (mul_le_mul_of_nonneg_left (seen_le hp hu) (Nat.cast_nonneg m)).trans (le_max_left _ _)
  have h₂ : m * p * μ ≤ z ^ 2 := (Real.sqrt_le_iff.mp
    (show Real.sqrt (m * p * μ) ≤ z from le_max_right _ _)).2
  have hh : unseen p μ ≤ 2 * (p * μ) := by
    have hv := (seen_le hp hu).trans hp'
    rw [unseen, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ p * μ by positivity)]
  have h₃ : m * unseen p μ ≤ 2 * z ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m), h₂]
  refine (ratio_le (seen_nonneg hp hu') (show 0 ≤ 3 * z by positivity)
    (by nlinarith only [h₃, sq_nonneg z])).trans ?_
  change _ ≤ 2048 * z
  linarith only [h₁,hz]

private theorem layer (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : x ≤ effective m p μ) :
    x / 2 ≤ m * seen p μ ∨ x ^ 2 / 2 ≤ m * unseen p μ := by
  have hm : m * p * μ ≤ m * unseen p μ := by
    have he := mul_le_of_le_one_left (unseen_nonneg hp (by linarith) hu)
      (sub_le_self 1 (seen_nonneg hp hu'))
    rw [miss_prob hp (by linarith) hu] at he
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  rcases le_max_iff.mp hz with he | he
  · by_cases h : μ ≤ 1 / 2
    · left
      unfold seen
      nlinarith only [he, mul_le_mul_of_nonneg_left h (show 0 ≤ (m : ℝ) * p by positivity)]
    · right
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ (m : ℝ) * p by positivity)]
  · right
    have hsq := (Real.le_sqrt hx (by positivity)).mp he
    linarith [sq_nonneg x]

/-- Necessary bit budget for **every** decoder at the true miss rate.
The decoder may see each successful report without grouping. -/
theorem Reliable.demand_le
    (hr : Reliable hL T ℓ (seen p μ) (unseen p μ) (1 / 2 ^ k))
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ)
    (hb : 1 / 2 ^ b ≤ effective m p μ) :
    2 * demand T m k ≤ (b + 3) * (L + 3) + 4 := by
  obtain ⟨hr₁,hr₂⟩ := hr.both (seen_nonneg hp hu') ((seen_le hp hu).trans (by linarith))
    (unseen_nonneg hp (by linarith) hu) (unseen_le hp (by linarith) hu) hk hm ht hl
  have hx' : (1 : ℝ) / 2 ^ b ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  rcases layer hp hp' hu hu' (by positivity) hx' hb with h | h
  · rw [div_div, ← pow_succ] at h
    have hc := hr₁ (b+1) h
    have he : 2 * exponent true L ≤ L + 3 := by simp [exponent, stride]; omega
    have h' := Nat.mul_le_mul_left (b+3) he
    nlinarith only [hc,h']
  · rw [one_div_pow, ← pow_mul, div_div, ← pow_succ] at h
    have hc := hr₂ (b*2+1) h
    have he : 4 * exponent false L ≤ L + 3 := by simp [exponent, stride]; omega
    have h' := Nat.mul_le_mul_left (b+3) he
    nlinarith only [hc,h', Nat.zero_le (exponent false L)]

/-- Feasible with physical starts and independent missed detections. -/
def Achievable (T ℓ : ℕ) (p μ : ℝ) (k L : ℕ) : Prop :=
  ∃ hL : 2 ≤ L, Reliable hL T ℓ (seen p μ) (unseen p μ) (1 / 2 ^ k)

/-- Least feasible side. The default zero is unused when a design works. -/
noncomputable def optimum (T ℓ : ℕ) (p μ : ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ L, Achievable T ℓ p μ k L then Nat.find h else 0

theorem Achievable.optimal (h : Achievable T ℓ p μ k L) :
    Achievable T ℓ p μ k (optimum T ℓ p μ k) ∧ optimum T ℓ p μ k ≤ L := by
  classical
  have he : ∃ j, Achievable T ℓ p μ k j := ⟨L,h⟩
  rw [optimum, dite_eq_left he]
  exact ⟨Nat.find_spec he,Nat.find_min' he h⟩

/-- Computable side from a lower bound on the number of effective bits. -/
def sized (T m k r : ℕ) : ℕ :=
  if hv : 2048 < 2 ^ r then design true 2048 (2 ^ r) (windows T m) k hv else 2

private theorem enough (hb : 11 < b) : 2048 < 2 ^ b :=
  lt_of_eq_of_lt (by decide : 2048 = 2 ^ 11) (Nat.pow_lt_pow_right (by decide) hb)

theorem sized_works (hm : m = min ℓ T) (hm' : 1 ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hu : 0 ≤ μ) (hu' : μ ≤ 1)
    (hb : 11 < b) (hi : effective m p μ ≤ 1 / 2 ^ b) (k : ℕ) :
    Achievable T ℓ p μ k (sized T m k b) := by
  rw [sized, dite_eq_left (enough hb)]
  have hf := design_sufficient true (enough hb) (windows T m) k
  refine ⟨_, reliable_of_fits hm hm' (seen_nonneg hp hu')
    ((seen_le hp hu).trans (by linarith)) (unseen_nonneg hp (by linarith) hu)
    (unseen_le hp (by linarith) hu) (enough hb) ?_ hf⟩
  push_cast
  refine (ratio_le_effective hp hp' hu hu' _).trans ?_
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 2048)

theorem sized_bound (hb : 11 < b) (T m k : ℕ) :
    (b - 11) * sized T m k b ≤
      2 * (demand T m k + Nat.clog 2 (demand T m k + 1) + (b - 11)) := by
  rw [sized, dite_eq_left (enough hb)]
  refine design_bound true (enough hb) T m k (by omega) ?_
  rw [show 2048 = 2 ^ 11 by decide, ← pow_add, Nat.add_sub_of_le hb.le]

end Toric.Extraction.Leakage.Partial
