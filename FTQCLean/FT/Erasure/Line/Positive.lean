/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Repetition
import FTQCLean.FT.Erasure.Capacity.RestrictionCapacity
import FTQCLean.FT.Erasure.Hazard.Capacity
import FTQCLean.FT.Erasure.Line.Zero

/-!
# Exact positive-capacity threshold of an open chain

There is a strictly positive achievable quantum rate exactly for
(w+1)p < 1. Repetition inside each block followed by a random logical
restriction suffices. This can transmit even when the mean fraction of
atoms lost is above one half. The converse allows arbitrary encoders.
-/

open Finset Filter PatternLoss RunAvoidance
open scoped Topology

namespace HazardLoss.Line

section Varying

variable {w : ℕ → ℕ} {p : ℕ → ℝ} {R : ℝ}

/-- A sublinear boundary cost does not change an achievable rate.
Both trigger width and probability may depend on array length. -/
theorem achievable_of_interior (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ => b n / n) atTop (𝓝 0))
    (h : ∀ᶠ n : ℕ in atTop, ∃ S, R * n - b n ≤
      netLogical (lost (window n (w n))) S (faultWeight (fun _ => p n))) :
    StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R := by
  refine stabilizerAchievable_of_netLogical (H := fun n => window n (w n))
    (b := fun n _ => w n) (fun n _ => hp n) (fun n _ => hp' n)
    (Eventually.of_forall fun _ => lost_mono _)
    (hw.mono fun _ h => reads _ h fun j => (card_window j).le) ?_ ?_
  · refine hsize.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    field_simp
  intro δ hδ
  filter_upwards [h, hb.eventually_lt_const hδ, eventually_gt_atTop 0] with n hn hc hpos
  obtain ⟨S, hS⟩ := hn
  rw [div_lt_iff₀ (by positivity)] at hc
  exact ⟨S, le_trans (by linarith only [hc]) hS⟩

end Varying

variable {w m : ℕ} {p R : ℝ}

/-- Pay for at most one incomplete tile in addition to e unused sites. -/
theorem tiling_le (n e : ℕ) (hm : 0 < m) (hr : 0 ≤ R) {g : ℝ} (hg : R * m ≤ g) :
    R * n - R * (m + (e : ℝ)) ≤ ((n - e) / m : ℕ) * g := by
  have h : (n : ℝ) ≤ ((n - e) / m : ℕ) * (m : ℝ) + (m + (e : ℝ)) := by
    have hd := Nat.mod_add_div (n - e) m
    rw [Nat.mul_comm m] at hd
    have := Nat.mod_lt (n - e) hm
    exact_mod_cast (show n ≤ (n - e) / m * m + (m + e) by omega)
  linarith only [mul_le_mul_of_nonneg_left h hr,
    mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg ((n - e) / m))]

/-- Every choice of block length gives a computable lower bound. -/
theorem achievable_repetition (hw : 0 < w) (hm : 0 < m) (hp : 0 ≤ p) (hp' : p < 1)
    (hr : 0 ≤ R) (h : R * m ≤ repetitionGain w p m) :
    StabilizerAchievable (fun n => lost (window n w)) (fun _ => faultWeight (fun _ => p)) R := by
  refine achievable_of_interior (Eventually.of_forall fun _ => hw)
    (fun _ => hp) (fun _ => hp'.le) (tendsto_const_div_atTop_nhds_zero_nat _)
    (b := fun _ => R * (m + ((2 * (w - 1) : ℕ) : ℝ)))
    (tendsto_const_div_atTop_nhds_zero_nat _) (Eventually.of_forall fun n => ?_)
  refine ⟨(packed n w hm).code, ?_⟩
  rw [netLogical_packed n hw hm hp']
  exact tiling_le n _ hm hr h

theorem exists_gain_pos (hw : 0 < w) (hp : 0 ≤ p) (h : (w + 1 : ℝ) * p < 1) :
    ∃ m : ℕ, 0 < m ∧ 0 < repetitionGain w p m := by
  have hq : 0 < 1 - p := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hp]
  have ht : w * (p / (1 - p)) < 1 := by
    rw [← mul_div_assoc, div_lt_iff₀ hq]
    linarith
  obtain ⟨a, ha⟩ := eventually_atTop.1 (eventually_mass_lt_one hw (div_nonneg hp hq.le) ht)
  refine ⟨a + 1, by omega, mul_pos (sub_pos.2 (ha _ ?_)) (pow_pos hq _)⟩
  omega

/-- **Exact positive-rate threshold.** The code witnessing the
forward region can be chosen to be a stabilizer code. -/
theorem positive_capacity_iff (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∃ R : ℝ, 0 < R ∧ Achievable (fun n => lost (window n w))
      (fun _ => faultWeight (fun _ => p)) R) ↔ (w + 1 : ℝ) * p < 1 := by
  constructor
  · rintro ⟨R, hr, ha⟩
    exact lt_of_not_ge fun h => hr.not_ge ((capacity_zero hw hp hp' h).2 ha)
  intro h
  obtain ⟨m, hm, hg⟩ := exists_gain_pos hw hp h
  have h₁ : p < 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hp]
  refine ⟨repetitionGain w p m / m, by positivity,
    (achievable_repetition hw hm hp h₁ (by positivity) ?_).achievable⟩
  rw [div_mul_cancel₀ _ (by positivity)]

/-- For three sites under overlapping pair faults the four-trigger
renewal equation reduces to this polynomial. -/
theorem repetitionGain_three (hp : p < 1) :
    repetitionGain 2 p 3 = (1 - p) ^ 4 + 3 * (1 - p) ^ 2 - 2 * (1 - p) ^ 3 - 1 := by
  have step (t : ℝ) (i : ℕ) :
      mass 2 t (i + 2) = t * mass 2 t (i + 1) + t * mass 2 t i := by
    rw [recurrence (by omega : 2 ≤ (i + 1) + 1), sum_range_succ, sum_range_one,
      Nat.sub_zero, Nat.add_sub_cancel]
  unfold repetitionGain
  rw [show 3 + 2 - 1 = 4 by rfl, step _ 2, step _ 1, step _ 0,
    mass_initial (by decide : 1 < 2), mass_initial (by decide : 0 < 2)]
  have : 1 - p ≠ 0 := (sub_pos.2 hp).ne'
  field_simp
  ring

/-- Pair faults at p = 3/10 erase 51 percent of bulk sites. Three-site
blocks nevertheless give more than eight logical qubits per thousand. -/
theorem achievable_pair (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / 10) :
    StabilizerAchievable (fun n => lost (window n 2)) (fun _ => faultWeight (fun _ => p))
      (241 / 30000) := by
  refine achievable_repetition (m := 3) (by decide) (by decide) hp
    (by linarith) (by norm_num) ?_
  rw [repetitionGain_three (by linarith : p < 1)]
  have h : 0 ≤ 3 / 10 - p := by linarith
  have h₀ : 0 ≤ 1 - p := by linarith
  have h₁ : 0 ≤ (1 - p) ^ 4 - (7 / 10) ^ 4 :=
    sub_nonneg.2 (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  push_cast
  linarith only [h₁, mul_nonneg h (show 0 ≤ 18 / 25 + 2 / 5 * p + 2 * p * (1 - p) by positivity)]

end HazardLoss.Line
