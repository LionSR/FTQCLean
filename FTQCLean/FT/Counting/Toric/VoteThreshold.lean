/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteRouting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tolerating data rates quadratic in the readout bias

New bound in the phenomenological toric model of Dennis, Kitaev, Landahl
and Preskill, §5.3, addressing R6 in `docs/new-results/leakage-surface.tex`.
For readout fault rate `q < 1/2`, let `δ = 1/2 - q`. Vote on windows of
length `B` and match on the graph with delayed endpoints. With
`B = ⌈4 / δ²⌉` a data rate up to `δ² / 10000` gives a uniform exponential
bound in the side length, even for joint local stochastic faults.

The proof uses the original time-resolved record including the perfect
terminal measurement. The recovery does not see the faults, the allocation
of vote errors or the resulting hidden graph chain.
-/

open Finset MatchingDecoder IsLocalStochastic

namespace Toric.Spacetime.Vote

variable {L T B : ℕ} {p q : ℝ} {w : Finset (Location L T) → ℝ}

/-- Record-only decoder with a fixed vote length. -/
noncomputable def correct (B : ℕ) (r : Fin (T + 2) → Site L → F2) : Edge L → F2 :=
  repair (detectors (votes B r))

/-- Upper bound on the local stochastic rate of each matching link. -/
noncomputable def rate (B : ℕ) (p q : ℝ) : ℝ := max (B * p) (voteFactor q ^ B)

theorem rate_nonneg (hp : 0 ≤ p) : 0 ≤ rate B p q :=
  le_max_of_le_left (by positivity)

private theorem src_le (hp : 0 ≤ p) (y : Link L (bins T B)) :
    ∑ i ∈ src T B y, Sum.elim (fun _ => p) (fun _ => voteFactor q ^ B) i ≤ rate B p q := by
  classical
  rcases y with ⟨j,e,a,b⟩ | y
  · rw [src, sum_image (by intro i _ k _ h; simpa using h)]
    simp only [Sum.elim_inl, sum_const, nsmul_eq_mul]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (times_card_le T B j.val)) hp)
  · rw [src, sum_singleton, Sum.elim_inr]
    exact le_max_right _ _

open Classical in
/-- **Finite-size voting bound at arbitrary window size.** No independence
of data and readout faults or of successive rounds is required. -/
theorem prob_failure_le (hL : 2 ≤ L) (hB : 1 ≤ B)
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hr : 1156 * rate B p q < 1) :
    ∑ F with project (ofSet F) + correct B (record (ofSet F)) ∉ (toricCode L hL).C_Z, w F ≤
      cutBound (8 * bins T B * L) 17 L (rate B p q) := by
  classical
  have nv := voteSet_noise noise hq hq' B (bits T B) (bits_card_le T B)
    (by
      intro y i hi
      obtain ⟨t, -, rfl⟩ := mem_image.mp hi
      rfl) (bits_disjoint hB)
  choose C f sub allowed det proj using routing (T := T) hL hB
  have nc := fiberWeight_of_adaptive noise.nonneg nv C f (src T B) sub allowed
  have h := prob_repair_le (rate_nonneg (q := q) (B := B) hp)
    (nc.mono (src_le hp)) hL hr
  rw [sum_fiberWeight_filter] at h
  refine le_trans (le_of_eq (sum_congr (filter_congr ?_) (fun _ _ => rfl))) h
  intro F _
  rw [det, proj, correct]

theorem cutBound_le (L M : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : 1156 * r < 1) :
    cutBound (8 * M * L) 17 L r ≤
      L * (M : ℝ) * (1156 * r) ^ ((L + 1) / 2) / (1 - 1156 * r) := by
  have h := cutBound_le_geometric (A := 8 * M * L) (D := 17) (c := L * (M : ℝ)) L
    (by decide) hr (by norm_num; exact hr') (by
      push_cast
      nlinarith [show 0 ≤ (M : ℝ) * L by positivity])
  norm_num at h
  exact h

/-- The vote length depends on the readout rate only. -/
noncomputable def window (q : ℝ) : ℕ := ⌈4 / (1 / 2 - q) ^ 2⌉₊

theorem window_pos (hq' : q < 1 / 2) : 1 ≤ window q := by
  have hd := sub_pos.mpr hq'
  exact Nat.ceil_pos.mpr (by positivity)

theorem window_le (hq : 0 ≤ q) (hq' : q < 1 / 2) :
    window q * (1 / 2 - q) ^ 2 ≤ (17 : ℝ) / 4 := by
  have hd := sub_pos.mpr hq'
  have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 / (1 / 2 - q) ^ 2 by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right h.le (sq_nonneg (1 / 2 - q))) ?_
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

private theorem exp_neg_eight : Real.exp (-8) ≤ 1 / 2500 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  calc
    (2500 : ℝ) ≤ (27 / 10 : ℝ) ^ 8 := by norm_num
    _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = Real.exp 8 := by rw [← Real.exp_natCast_mul]; norm_num

theorem voteFactor_window (hq : 0 ≤ q) (hq' : q < 1 / 2) :
    voteFactor q ^ window q ≤ 1 / 2500 := by
  have hd := sub_pos.mpr hq'
  have hb : 4 ≤ window q * (1 / 2 - q) ^ 2 :=
    (div_le_iff₀ (by positivity : 0 < (1 / 2 - q) ^ 2)).mp (Nat.le_ceil _)
  have he : voteFactor q ≤ Real.exp (-(2 * (1 / 2 - q) ^ 2)) := by
    unfold voteFactor
    linarith [Real.add_one_le_exp (-(2 * (1 / 2 - q) ^ 2))]
  refine (pow_le_pow_left₀ (voteFactor_nonneg hq hq'.le) he (window q)).trans ?_
  rw [← Real.exp_natCast_mul]
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_eight

/-- A sufficient open region, with the exact finite-size ratio given by `rate`. -/
theorem rate_lt (hq : 0 ≤ q) (hq' : q < 1 / 2)
    (hpq : p < (1 / 2 - q) ^ 2 / 4913) : 1156 * rate (window q) p q < 1 := by
  have h := Nat.cast_pos (α := ℝ) |>.mpr (window_pos hq')
  rw [rate, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1156), max_lt_iff]
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hpq h, window_le hq hq']
  · linarith [voteFactor_window hq hq']

theorem rate_le_half (hq : 0 ≤ q) (hq' : q < 1 / 2)
    (hpq : p ≤ (1 / 2 - q) ^ 2 / 10000) : 1156 * rate (window q) p q ≤ 1 / 2 := by
  rw [rate, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1156), max_le_iff]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg (α := ℝ) (window q)),
      window_le hq hq']
  · linarith [voteFactor_window hq hq']

open Classical in
/-- **Quadratic data tolerance near random readout.** A uniform exponential
bound in `L` with only a linear prefactor in the number of vote windows and
the side length. Applies to the actual correction computed from the record. -/
theorem prob_failure_le_quadratic (hL : 2 ≤ L)
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) fun _ => q))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q < 1 / 2)
    (hpq : p ≤ (1 / 2 - q) ^ 2 / 10000) :
    ∑ F with project (ofSet F) + correct (window q) (record (ofSet F)) ∉ (toricCode L hL).C_Z,
        w F ≤ 2 * L * bins T (window q) * (1 / 2 : ℝ) ^ ((L + 1) / 2) := by
  have hr := rate_le_half hq hq' hpq
  have hr' : 1156 * rate (window q) p q < 1 := by linarith
  have h₀ := rate_nonneg (q := q) (B := window q) hp
  refine (prob_failure_le hL (window_pos hq') noise hp hq hq'.le hr').trans
    ((cutBound_le _ _ h₀ hr').trans ?_)
  rw [div_le_iff₀ (sub_pos.mpr hr')]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _)
    (by positivity : 0 ≤ (L : ℝ) * bins T (window q))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (1 : ℝ) / 2 ≤ 1 - 1156 * rate (window q) p q by linarith) (by positivity))
  exact le_of_eq (by ring)

end Toric.Spacetime.Vote
