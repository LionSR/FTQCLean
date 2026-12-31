/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ResetVolume
import FTQCLean.FT.Reliability.Storage.LocalFaults

/-!
# Charging for a reset

We count the number of fresh qubits and the number of occasions
on which any are supplied. A linear inequality for the decrease of
the radius will allow either constraint to be imposed on a whole
protocol. The coefficients can be chosen after the protocol is known.
-/

open Real

namespace Reliability.ExactMemory.LocalFaults.Supply

open Harper

/-- A positive supply of any size counts as one occasion. -/
def event (k : ℕ) : ℕ := if k = 0 then 0 else 1

/-- Charge a per qubit and b per occasion, with each step in radius
worth c. For a decrease by d+1, the volume has to satisfy the indicated
inequality for at least d complete shells. -/
structure Bound (n : ℕ) (c a b : ℝ) : Prop where
  value : 0 ≤ c
  cost : 0 ≤ a
  fixed : 0 ≤ b
  shells : ∀ {j d k : ℕ}, 0 < j → 2 * (j + d) < n →
    hammingBallCard 2 n (j + d) ≤ hammingBallCard 2 n j * 2 ^ k →
      c * (d + 1) ≤ a * k + b

variable {n g m t k : ℕ} {a b c p : ℝ}

/-- The radius can only drop from strictly below the midpoint. -/
theorem Bound.half (n : ℕ) : Bound n 1 0 (((n - 1) / 2 : ℕ) : ℝ) := by
  refine ⟨zero_le_one, le_rfl, Nat.cast_nonneg _, ?_⟩
  intro j d k hj hd _
  rw [zero_mul, zero_add, one_mul]
  exact_mod_cast (show d + 1 ≤ (n - 1) / 2 by omega)

/-- The tangent at any bias p gives a charge valid for every budget. -/
theorem Bound.entropy (n : ℕ) (hp : 0 < p) (hp' : p < 1 / 2) :
    Bound n (slope p) (log 2) (slope p + (n + 1) * intercept p) := by
  have hc := slope_pos hp hp'
  have hl := intercept_nonneg hp (by linarith)
  refine ⟨hc.le, log_nonneg (by norm_num), by positivity, ?_⟩
  intro j d k _ hj hk
  linarith only [price hj hk hp (by linarith)]

/-- A second family of charges from the quadratic estimate. -/
theorem Bound.quadratic (n : ℕ) (x : ℝ) (hx : 1 / 2 ≤ x) :
    Bound n (4 * x - 2) ((n + 1) * log 2) (2 * x ^ 2) := by
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨by linarith, by positivity, by positivity, ?_⟩
  intro j d k _ hj hk
  linarith only [square_price hj hk, sq_nonneg ((d : ℝ) + 1 - x)]

theorem Bound.charge (h : Bound n c a b) {y : ℕ}
    (hy : 2 * y < n) (hv : hammingBallCard 2 n y ≤ m * 2 ^ k)
    (hm : 0 < m) (hm' : 2 * m ≤ 2 ^ n) :
    c * y ≤ c * radius n m + a * k + b * event k := by
  rcases le_or_gt y (radius n m) with he | he
  · exact ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) h.value).trans
      (le_add_of_nonneg_right (mul_nonneg h.cost (Nat.cast_nonneg _)))).trans
      (le_add_of_nonneg_right (mul_nonneg h.fixed (Nat.cast_nonneg _)))
  have hk : k ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at hv
    exact (not_le_of_gt he) (le_radius (by omega) hv)
  let d := y - (radius n m + 1)
  have he' : radius n m + 1 + d = y := by unfold d; omega
  have hh := h.shells (j := radius n m + 1) (d := d) (k := k)
    (Nat.succ_pos _) (by omega) (by
      rw [he']
      exact hv.trans (Nat.mul_le_mul_right _ (lt_next hm hm').le))
  have hs : (radius n m : ℝ) + 1 + d = y := by exact_mod_cast he'
  simp only [event, hk, ite_false, Nat.cast_one, mul_one, ← hs]
  linarith only [hh]

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nontrivial A]

omit [DecidableEq A] in
theorem half_space (hf : Fits A (Word ι) m) : 2 * m ≤ 2 ^ Fintype.card ι := by
  refine (Nat.mul_le_mul_right _ (show 2 ≤ Fintype.card A from Fintype.one_lt_card)).trans ?_
  simpa [Word, ZMod.card] using hf.2

/-- Before discarding anything, the image of the input code has room
for the enlarged ball. After the reset its dimension can be smaller by
at most a factor 2^k. -/
theorem before_reset (hs : Step A g (fresh (tp ι t) k) m) :
    2 * (radius (Fintype.card ι) g + t) < Fintype.card ι ∧
    hammingBallCard 2 (Fintype.card ι) (radius (Fintype.card ι) g + t) ≤ m * 2 ^ k := by
  obtain ⟨_, hp, hk⟩ := fresh_step_iff.mp hs
  have hf := (imageSize_of_pos hp).output_fits
  have hh : Step A g (round ι t) (profile A (test ι t) g) :=
    fresh_step_iff.mpr ⟨hf, hp, by simp⟩
  have hv := step_ball hh (volume_radius _ hs.1)
  exact ⟨under_half hv (half_space hf), hv.trans hk⟩

theorem Bound.step (h : Bound (Fintype.card ι) c a b)
    (hs : Step A g (fresh (tp ι t) k) m) :
    c * (radius (Fintype.card ι) g + (t : ℝ)) ≤
      c * radius (Fintype.card ι) m + a * k + b * event k := by
  obtain ⟨hy, hv⟩ := before_reset hs
  simpa only [Nat.cast_add] using h.charge hy hv hs.2.1.1 (half_space hs.2.1)

end Reliability.ExactMemory.LocalFaults.Supply
