/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Interleaving
import FTQCLean.FT.Erasure.Line.Coarsening
import FTQCLean.FT.Erasure.Line.Critical

/-!
# Sharp positive-rate criterion with growing erasure windows

Let w_n be any eventually positive, sublinear sequence of widths,
and let 0 ≤ p_n ≤ 1. Neither sequence needs to converge. There is a
positive achievable quantum rate if and only if (w_n+1)p_n eventually
stays uniformly below one. The direct proof interleaves repetition
blocks of bounded size and then chooses a random logical subcode.
The converse covers general trace-preserving quantum encoders.
For widths eventually at least two, the logarithm of inverse capacity
scales as the reciprocal of the limiting inferior margin.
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

/-- Clip the margin at zero before taking its lower limit. This
keeps the expression bounded even on subsequences above threshold. -/
noncomputable def asymptoticMargin (w : ℕ → ℕ) (p : ℕ → ℝ) : ℝ :=
  liminf (fun n => max (1 - (w n + 1 : ℝ) * p n) 0) atTop

private theorem near_upper {m R : ℝ}
    (hw : ∀ᶠ n in atTop, 2 ≤ w n) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hnear : ∃ᶠ n in atTop, 1 - (w n + 1 : ℝ) * p n < m)
    (ha : Achievable (fun n => lost (window n (w n))) (fun n => faultWeight (fun _ => p n)) R) :
    R ≤ 1008 * exp (-1 / (12288 * m)) := by
  let C := 1008 * exp (-1 / (12288 * m))
  have hc : 0 < C := by unfold C; positivity
  by_contra! hR
  let ε := (R - C) / 4
  have he : 0 < ε := by unfold ε C; linarith
  suffices R ≤ C + 2 * ε by unfold ε C at *; linarith
  refine ha.le_of_frequent_commonBound
    (fun n => faultWeight_nonneg (fun _ => hp n) (fun _ => hp' n))
    (fun _ => sum_faultWeight _) (by positivity) ?_
  refine (hnear.and_eventually
    (hw.and ((hsize.eventually_lt_const he).and (eventually_gt_atTop 0)))).mono ?_
  rintro n ⟨hm', hw', hn, hn'⟩
  rw [div_lt_iff₀ (by positivity)] at hn
  have hb : criticalBound (w n) (p n) ≤ C := by
    unfold criticalBound
    split_ifs with hh
    swap
    · exact hc.le
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)
    have hl : 1 / (3072 * m) ≤ 1 / (3072 * (1 - (w n + 1 : ℝ) * p n)) :=
      one_div_le_one_div_of_le (by have := sub_pos.2 hh; positivity) (by linarith)
    refine le_trans (b := -(1 / (3072 * m)) / 4) ?_ (le_of_eq (by ring))
    exact div_le_div_of_nonneg_right
      (neg_le_neg (hl.trans (le_max_right _ _))) (by norm_num)
  have h₀ : (((w n - 1) : ℕ) : ℝ) ≤ w n := by exact_mod_cast Nat.sub_le _ _
  exact (commonBound_critical n hw' (hp n) (hp' n)).mono
    (by linarith only [h₀, hn, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)])

private theorem rate_lower {m : ℝ} (hm : 0 < m) (hm' : m ≤ 1)
    (hD : (D : ℝ) ≤ 4 / m + 1) (hD' : 0 < D) :
    m ^ 2 / 50 * exp (-4 / m - 2) ≤ uniformRate D := by
  have hx : (D : ℝ) * m ≤ 5 := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hm] at hD
    linarith
  have hy : m ^ 2 / 50 * (D : ℝ) ^ 2 ≤ 1 / 2 := by
    linarith only [pow_le_pow_left₀ (by positivity) hx 2]
  rw [uniformRate, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hD') _), mul_right_comm]
  refine le_trans (b := 1 / 2 * exp (-(D + 1 : ℝ)))
    (mul_le_mul hy (exp_le_exp.2 ?_) (exp_pos _).le (by norm_num)) ?_
  · rw [neg_div]
    linarith
  exact le_of_eq (by ring)

/-- **Inverse-margin exponential scale, uniform in the array width.**
Let m be the lower limit of the positive parts of 1-(w+1)p. When
m > 0 and the widths are eventually at least two and sublinear,
an explicit stabilizer rate and an all-channel converse have matching
exponential order in 1/m. Neither the widths nor the rates need converge. -/
theorem capacity_at_margin {m : ℝ}
    (hw : ∀ᶠ n in atTop, 2 ≤ w n) (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hm : 0 < m) (he : asymptoticMargin w p = m) :
    (∃ R : ℝ, m ^ 2 / 50 * exp (-4 / m - 2) ≤ R ∧
      StabilizerAchievable (fun n => lost (window n (w n))) (fun n => faultWeight (fun _ => p n)) R)
    ∧ ∀ R : ℝ, Achievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R → R ≤ 1008 * exp (-1 / (12288 * m)) := by
  let a (n : ℕ) := max (1 - (w n + 1 : ℝ) * p n) 0
  change liminf a atTop = m at he
  have hl : IsBoundedUnder (· ≥ ·) atTop a :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => le_max_right _ 0)
  have hu (n) : a n ≤ 1 := max_le
    (sub_le_self _ (mul_nonneg (by positivity) (hp n))) zero_le_one
  constructor
  · have hm' : m ≤ 1 := by
      by_contra! h
      obtain ⟨n, hn⟩ := (eventually_lt_of_lt_liminf (h.trans_eq he.symm) hl).exists
      exact not_lt_of_ge (hu n) hn
    let d := ⌊4 / m⌋₊ + 1
    have hd : 0 < d := by unfold d; omega
    have h₁ : 4 / (d : ℝ) < m := by
      have : 4 / m < (d : ℝ) := by simpa [d] using Nat.lt_floor_add_one (4 / m)
      rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hm]
    have h₂ : (d : ℝ) ≤ 4 / m + 1 := by
      simpa [d] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 4 / m)) (1 : ℝ)
    refine ⟨uniformRate d, rate_lower hm hm' h₂ hd, achievable_uniform
      (hw.mono fun _ hh => by omega) hp hp' hsize ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf (h₁.trans_eq he.symm) hl] with n hn
    have h₃ := (lt_max_iff.1 hn).resolve_right (not_lt_of_ge (by positivity))
    rw [div_lt_iff₀ (by positivity), mul_comm] at h₃
    exact h₃.le
  intro R ha
  have hc : ContinuousAt (fun z : ℝ => 1008 * exp (-1 / (12288 * z))) m := by
    fun_prop (disch := positivity)
  apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi m)).tendsto
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hmb : m < b := hb
  have hf := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop hu)
    (he.trans_lt hmb)
  exact near_upper hw hp hp' hsize
    (hf.mono fun _ h => (le_max_left _ _).trans_lt h) ha

end HazardLoss.Line
