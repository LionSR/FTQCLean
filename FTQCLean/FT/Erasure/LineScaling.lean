/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.LineInterleaving
import FTQCLean.FT.Erasure.LineCoarsening
import FTQCLean.FT.Erasure.LineUpper

/-!
# Sharp positive-rate criterion with growing erasure windows

Let w_n be any eventually positive, sublinear sequence of widths,
and let 0 ≤ p_n ≤ 1. Neither sequence needs to converge. There is a
positive achievable quantum rate if and only if (w_n+1)p_n eventually
stays uniformly below one. The direct proof interleaves repetition
blocks of bounded size and then chooses a random logical subcode.
The converse covers general trace-preserving quantum encoders.
-/

open Filter Real PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {D : ℕ}

/-- A uniform rate at margin 4/D. -/
noncomputable def uniformRate (D : ℕ) : ℝ := exp (-(D + 1 : ℝ)) / 2 / (D : ℝ) ^ 2

theorem uniformRate_pos (hD : 0 < D) : 0 < uniformRate D := by
  unfold uniformRate
  positivity

/-- Finite estimate. Only the boundary correction depends on the
burst width, and the dependence is linear. -/
theorem netLogical_uniform (n : ℕ) {w : ℕ} {p : ℝ} (hw : 0 < w) (hp : 0 ≤ p)
    (h : 4 ≤ D * (1 - (w + 1 : ℝ) * p)) :
    ∃ S, uniformRate D * n - uniformRate D * (D + 1 : ℝ) ^ 2 * (2 * w) ≤
      netLogical (lost (window n w)) S (faultWeight (fun _ => p)) := by
  have hD : 0 < D := Nat.pos_of_ne_zero (by intro he; simp [he] at h; linarith)
  have hδ : 0 < 1 - (w + 1 : ℝ) * p := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num) h) (Nat.cast_nonneg _)
  have hp' : p < 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hp]
  obtain ⟨d, ℓ, hd, hdD, hℓ, hwd, hg⟩ := exists_spacing hw hp h
  have hr := (uniformRate_pos hD).le
  have hm : ((D * d : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_left D hdD
  have hp₀ : 0 ≤ 1 - (1 - p) ^ ℓ :=
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp'.le) (sub_le_self _ hp))
  have hb : uniformRate D * (D * d : ℕ) ≤ repetitionGain d (1 - (1 - p) ^ ℓ) (D * d) := by
    refine (mul_le_mul_of_nonneg_left hm hr).trans ?_
    rw [uniformRate, div_mul_cancel₀ _ (by positivity)]
    exact gain_lower hd hp₀ hg
  obtain ⟨S, hS⟩ := interleaved_packing n hw hwd (Nat.mul_pos hD hd) hp hp' hr hb
  refine ⟨S, le_trans (sub_le_sub_left ?_ _) hS⟩
  have hc : ((D * d : ℕ) : ℝ) + 2 * d + 1 ≤ (D + 1 : ℝ) ^ 2 := by
    have : (d : ℝ) ≤ D := by exact_mod_cast hdD
    linarith only [this, hm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc hr) (by exact_mod_cast hℓ)
    (Nat.cast_nonneg _) (mul_nonneg hr (sq_nonneg _))

variable {w : ℕ → ℕ} {p : ℕ → ℝ}

/-- An explicit rate independent of array length and burst width,
including for nonstationary subsequences of growing arrays. -/
theorem achievable_uniform (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 4 ≤ D * (1 - (w n + 1 : ℝ) * p n)) :
    StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) (uniformRate D) := by
  refine achievable_of_interior hw hp hp' hsize
    (b := fun n => uniformRate D * (D + 1 : ℝ) ^ 2 * (2 * w n)) ?_
    ((hw.and h).mono fun n hn => netLogical_uniform n hn.1 (hp n) hn.2)
  have ht := hsize.const_mul (uniformRate D * (D + 1 : ℝ) ^ 2 * 2)
  rw [mul_zero] at ht
  exact ht.congr fun n => by ring

/-- **Exact criterion for varying p and sublinear widths.** A
uniform gap is necessary even with unrestricted quantum coding.
Interleaved stabilizer codes suffice for the reverse implication. -/
theorem positive_capacity_iff_margin (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    (∃ R : ℝ, 0 < R ∧ Achievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, (w n + 1 : ℝ) * p n ≤ 1 - δ := by
  constructor
  · rintro ⟨R, hr, ha⟩
    have h := margin_of_achievable hw hp hp' hsize ha
      (show 0 < R / 4 by positivity) (by linarith)
    exact ⟨R / 4, by positivity, h.mono fun _ ht => ht.le⟩
  rintro ⟨δ, hδ, h⟩
  obtain ⟨D, hD⟩ := exists_nat_gt (4 / δ)
  have hD' : 0 < D := Nat.cast_pos (α := ℝ) |>.1 (lt_trans (by positivity) hD)
  rw [div_lt_iff₀ hδ] at hD
  refine ⟨uniformRate D, uniformRate_pos hD',
    (achievable_uniform hw hp hp' hsize ?_).achievable⟩
  exact h.mono fun n hn => hD.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hn]) (Nat.cast_nonneg _))

end HazardLoss.Line
