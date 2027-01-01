/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.FullWidth

/-!
# The leading constants for direct readout

Up to one control per site the price of a smaller width is inverse
in that width, on top of a logarithmic copying time. The theorems
here concern the minima over codes and circuits and permit the
control budget to change with every length.
-/

open Filter Real Topology

noncomputable section

namespace PauliReadout

/-- Requested payload, at most eight qubits below the maximum
allowed by the sphere bound in the large-block range. -/
def payload (n : ℕ) := n - (2 * level n + 6)

/-- Depth after subtracting the log copying time, multiplied by
the useful width, in units of `n ⌈log₂ n⌉`. -/
def adjusted (n A : ℕ) : ℝ :=
  ((leastDepth n (payload n) A : ℝ) - Nat.clog 2 n) * min A n / (n * (Nat.clog 2 n : ℝ))

namespace Scale

variable {n A : ℕ}

private theorem length_facts (hs : Scale n (level n)) :
    0 < n ∧ 0 < Nat.clog 2 n ∧ level n ≤ Nat.clog 2 n ∧
      ((level n).sqrt : ℝ) ≤ √(Nat.clog 2 n : ℝ) := by
  have := hs.rows_le
  have := hs.large
  have := hs.bits.2
  refine ⟨by omega, by omega, by omega, Real.le_sqrt_of_sq_le ?_⟩
  exact_mod_cast ((Nat.sqrt_le' (level n)).trans (show level n ≤ Nat.clog 2 n by omega))

private theorem small_saving {x b : ℕ} (hs : Scale n (level n)) (hb : b ≤ n)
    (hh : 2 * height n (level n) * b + 3 * level n * n ≤
      2 * x * b + (9 * (level n).sqrt + 12) * n) :
    3 * Nat.clog 2 n * n + 4 * Nat.clog 2 n * b ≤
      4 * x * b + (22 * (level n).sqrt + 52) * n := by
  have h₁ := Nat.mul_le_mul_right n hs.bits.1
  have h₂ := Nat.mul_le_mul_right b hs.bits.1
  have h₃ := Nat.mul_le_mul_right b hs.height_band.2
  linarith [Nat.mul_le_mul_left (level n).sqrt hb]

/-- The control-rounding cost is zero at whole groups. -/
def loss (n A : ℕ) : ℝ :=
  if min A n = (2 * level n + 6) * width n (level n) A then 0
  else 1 / (width n (level n) A : ℝ)

private theorem normalized_upper {b t c : ℕ} (hs : Scale n (level n)) (hb : b ≤ n)
    (hc : 0 < c) (e : ℕ)
    (hh : 2 * t * b * c ≤ 2 * height n (level n) * b * c +
      (3 * level n + 17) * n * (c + e)) :
    ((t : ℝ) - Nat.clog 2 n) * b / (n * (Nat.clog 2 n : ℝ)) ≤
      (3 / 4 + 16 / (Nat.clog 2 n : ℝ)) * (1 + e / (c : ℝ)) := by
  obtain ⟨hn, hl, _, _⟩ := hs.length_facts
  have he : 4 * t * b * c ≤ 4 * Nat.clog 2 n * b * c +
      (3 * Nat.clog 2 n + 64) * n * (c + e) := by
    have h₁ := Nat.mul_le_mul_right (n * (c + e)) hs.bits.2
    have h₂ := Nat.mul_le_mul_right (b * c) (hs.height_band.1.trans hs.bits.2)
    linarith [Nat.mul_le_mul_right c hb, Nat.zero_le (n * e), Nat.zero_le (n * c)]
  have he' : 4 * (t : ℝ) * b * c ≤ 4 * (Nat.clog 2 n : ℝ) * b * c +
      (3 * (Nat.clog 2 n : ℝ) + 64) * n * (c + (e : ℝ)) := by exact_mod_cast he
  field_simp
  linarith

/-- Bounds on the normalized minimum at a particular length. -/
theorem adjusted_bounds (hs : Scale n (level n)) (ha : 2 * level n + 6 ≤ A) :
    3 / 4 - (6 * √(Nat.clog 2 n : ℝ) + 13) / Nat.clog 2 n ≤ adjusted n A ∧
    adjusted n A ≤ (3 / 4 + 16 / (Nat.clog 2 n : ℝ)) * (1 + loss n A) := by
  let t := leastDepth n (payload n) A
  let c := width n (level n) A
  let b := min A n
  have hb : b ≤ n := min_le_right _ _
  have hc : 0 < c := hs.width_pos ha
  obtain ⟨G, T, h, _, hT⟩ := hs.upper ha
  obtain ⟨⟨G', h'⟩, ht⟩ := leastDepth_spec h
  constructor
  · obtain ⟨hn, hl, _, hu⟩ := hs.length_facts
    have hh := small_saving hs hb (hs.lower h'.relaxed).2
    have he : 3 * (Nat.clog 2 n : ℝ) * n + 4 * (Nat.clog 2 n : ℝ) * b ≤
        4 * (t : ℝ) * b + (22 * ((level n).sqrt : ℝ) + 52) * n := by exact_mod_cast hh
    change _ ≤ ((t : ℝ) - Nat.clog 2 n) * b / (n * (Nat.clog 2 n : ℝ))
    field_simp
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n),
      show (0 : ℝ) ≤ ((level n).sqrt : ℝ) * n by positivity]
  change ((t : ℝ) - Nat.clog 2 n) * b / (n * (Nat.clog 2 n : ℝ)) ≤ _
  unfold loss
  split
  next he =>
    have he' : b = (2 * level n + 6) * c := he
    have hi := (hs.whole_interval hc (he'.symm.trans_le hb)).2
    rw [← he'] at hi
    have hw : Nat.clog 2 c ≤ height n (level n) := Nat.clog_mono_right _
      (Nat.div_le_div_right hb)
    have hx := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hw)
    have hu : 2 * t * b ≤ 2 * height n (level n) * b + (3 * level n + 17) * n := by
      obtain ⟨_, _, hb', _⟩ := hs.upper (le_min ha hs.rows_le)
      obtain ⟨⟨_, hmin⟩, _⟩ := leastDepth_spec hb'
      have hmono : t ≤ leastDepth n (payload n) b :=
        (leastDepth_spec (hmin.mono le_rfl (min_le_left _ _) le_rfl le_rfl)).2
      have hmul := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 hmono)
      unfold payload at hmul
      omega
    simpa using hs.normalized_upper hb hc (t := t) 0 (by
      rw [add_zero, ← add_mul]
      exact Nat.mul_le_mul_right c hu)
  refine (hs.normalized_upper hb hc (t := t) 1 ?_).trans_eq ?_
  · exact (Nat.mul_le_mul_right c (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 2 ht))).trans
      ((Nat.le_add_right _ _).trans hT)
  rw [Nat.cast_one]

end Scale
open Scale

theorem log_length_tends : Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (f := Nat.clog 2) (tendsto_atTop.2 fun b => ?_)
  filter_upwards [eventually_gt_atTop (2 ^ b)] with n hn
  exact (Nat.lt_clog_iff_pow_lt (by decide) |>.mpr hn).le

private theorem sqrt_error (a b : ℝ) :
    Tendsto (fun n : ℕ => (a * √(Nat.clog 2 n : ℝ) + b) / Nat.clog 2 n) atTop (𝓝 0) := by
  have hl := log_length_tends
  have hh := ((Real.tendsto_sqrt_atTop.comp hl).const_div_atTop a).add (hl.const_div_atTop b)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hu : 0 < (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.clog_pos (by decide) hn
  simp only [Function.comp_apply]
  field_simp
  linarith [congrArg (a * ·) (Real.sq_sqrt hu.le)]

/-- **Width law.** Subtract the initial logarithmic time and scale
by the effective width. The optimal coefficient tends to three
quarters whenever equal-group rounding consumes a vanishing fraction
of the budget. This includes whole groups of any size. -/
theorem adjusted_limit {A : ℕ → ℕ}
    (ha : ∀ᶠ n in atTop, 2 * level n + 6 ≤ A n)
    (hl : Tendsto (fun n => loss n (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => adjusted n (A n)) atTop (𝓝 (3 / 4)) := by
  have lo := (sqrt_error 6 13).const_sub (3 / 4)
  have hi := ((log_length_tends.const_div_atTop 16).const_add (3 / 4)).mul (hl.const_add 1)
  rw [sub_zero] at lo
  rw [add_zero, add_zero, mul_one] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ha, eventually_gt_atTop (4 ^ 14)] with n h hn
    exact ((scale_of_large hn).adjusted_bounds h).1
  filter_upwards [ha, eventually_gt_atTop (4 ^ 14)] with n h hn
  exact ((scale_of_large hn).adjusted_bounds h).2

/-- A growing number of available controls per check suffices,
even if it grows more slowly than the square root of log length. -/
theorem adjusted_limit_growing {A : ℕ → ℕ}
    (hw : Tendsto (fun n => width n (level n) (A n)) atTop atTop) :
    Tendsto (fun n => adjusted n (A n)) atTop (𝓝 (3 / 4)) := by
  refine adjusted_limit ?_ ?_
  · filter_upwards [hw.eventually (eventually_gt_atTop 0)] with n hn
    exact (Nat.le_mul_of_pos_right _ hn).trans ((Nat.mul_div_le _ _).trans (min_le_left _ _))
  have h₁ := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hw).const_div_atTop 1
  refine tendsto_const_nhds.squeeze' h₁ ?_ ?_
  · exact Eventually.of_forall fun n => by unfold loss; split <;> positivity
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply]
    unfold loss
    split
    · positivity
    exact le_rfl

/-- **Full-width limit.** More than `n` controls cannot lower the
leading coefficient. The sharper two-sided square-root correction
is in `Scale.full_bits`. -/
theorem full_limit {A : ℕ → ℕ} (ha : ∀ᶠ n in atTop, n ≤ A n) :
    Tendsto (fun n => (leastDepth n (payload n) (A n) : ℝ) / Nat.clog 2 n)
      atTop (𝓝 (7 / 4)) := by
  have h₁ := (sqrt_error (11 / 2) 13).const_sub (7 / 4)
  have h₂ := (log_length_tends.const_div_atTop 17).const_add (7 / 4)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have hb : ∀ᶠ n in atTop,
      7 / 4 - ((11 / 2) * √(Nat.clog 2 n : ℝ) + 13) / Nat.clog 2 n ≤
        (leastDepth n (payload n) (A n) : ℝ) / Nat.clog 2 n ∧
      (leastDepth n (payload n) (A n) : ℝ) / Nat.clog 2 n ≤
        7 / 4 + 17 / (Nat.clog 2 n : ℝ) := by
    filter_upwards [ha, eventually_gt_atTop (4 ^ 14)] with n h hn
    let L := Nat.clog 2 n
    let t := leastDepth n (payload n) (A n)
    have hs := scale_of_large hn
    have hl : 0 < (L : ℝ) := by exact_mod_cast hs.length_facts.2.1
    have hu : (L.sqrt : ℝ) ≤ √(L : ℝ) :=
      le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' L)
    have h₃ : 14 * (L : ℝ) ≤ 8 * (t : ℝ) + 44 * L.sqrt + 104 := by
      exact_mod_cast (hs.full_bits h).1
    have h₄ : 16 * (t : ℝ) + L.sqrt ≤ 28 * (L : ℝ) + 257 := by
      exact_mod_cast (hs.full_bits h).2
    change 7 / 4 - ((11 / 2) * √(L : ℝ) + 13) / L ≤ (t : ℝ) / L ∧
      (t : ℝ) / L ≤ 7 / 4 + 17 / (L : ℝ)
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) L.sqrt]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- The minimum two-qubit gate count has leading coefficient
`3/4` in units of `n ⌈log₂ n⌉` down to one control per check. -/
theorem gate_limit {A : ℕ → ℕ} (ha : ∀ᶠ n in atTop, 2 * level n + 6 ≤ A n) :
    Tendsto (fun n => (leastGates n (payload n) (A n) : ℝ) / (n * (Nat.clog 2 n : ℝ)))
      atTop (𝓝 (3 / 4)) := by
  have h₁ := (sqrt_error (9 / 2) 4).const_sub (3 / 4)
  have h₂ := (log_length_tends.const_div_atTop 11).const_add (3 / 4)
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have hb : ∀ᶠ n in atTop,
      3 / 4 - ((9 / 2) * √(Nat.clog 2 n : ℝ) + 4) / Nat.clog 2 n ≤
        (leastGates n (payload n) (A n) : ℝ) / (n * (Nat.clog 2 n : ℝ)) ∧
      (leastGates n (payload n) (A n) : ℝ) / (n * (Nat.clog 2 n : ℝ)) ≤
        3 / 4 + 11 / (Nat.clog 2 n : ℝ) := by
    filter_upwards [ha, eventually_gt_atTop (4 ^ 14)] with n h hn
    let L := Nat.clog 2 n
    let g := leastGates n (payload n) (A n)
    have hs := scale_of_large hn
    obtain ⟨hn', hl, _, hu⟩ := hs.length_facts
    obtain ⟨h₃, h₄⟩ := hs.gate_interval h
    have hi : 3 * (L : ℝ) * n ≤ 4 * (g : ℝ) + (18 * ((level n).sqrt : ℝ) + 16) * n := by
      have hh : 3 * L * n ≤ 4 * g + (18 * (level n).sqrt + 16) * n := by
        unfold L g payload
        linarith [Nat.mul_le_mul_right n hs.bits.1]
      exact_mod_cast hh
    have hj : 4 * (g : ℝ) ≤ (3 * (L : ℝ) + 42) * n := by
      have hh : 4 * g ≤ (3 * L + 42) * n := by
        unfold L g payload
        linarith [Nat.mul_le_mul_right n hs.bits.2, Nat.zero_le ((level n).sqrt / 2 * n)]
      exact_mod_cast hh
    unfold L at hi hj
    change 3 / 4 - ((9 / 2) * √(Nat.clog 2 n : ℝ) + 4) / Nat.clog 2 n ≤
        (g : ℝ) / (n * (Nat.clog 2 n : ℝ)) ∧
      (g : ℝ) / (n * (Nat.clog 2 n : ℝ)) ≤ _
    constructor <;> field_simp <;> linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end PauliReadout
