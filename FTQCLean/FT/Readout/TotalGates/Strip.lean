/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Boundary
import FTQCLean.FT.Readout.TotalGates.Prefix

/-!
# A common boundary for joint and individual savings

For saving `ρ` the fraction below the cutoff in a square
interval is `(9c²-56-42ρ)/126`, clipped to the unit interval.
Even after allowing all the rounding errors, only a strip
of width `O(N^(9/32))` remains undecided in each interval
below `N`.
-/

open Real Symp.Checks.TripartiteLatin

namespace PauliReadout.Critical

/-- Fraction where a saving of at least `ρ` is affordable. -/
noncomputable def share (c : ℝ) (ρ : ℕ) := min 1 (max 0 (balance c ρ / 126))

theorem share_nonneg (c : ℝ) (ρ : ℕ) : 0 ≤ share c ρ :=
  le_min zero_le_one (le_max_left _ _)

theorem share_le (c : ℝ) (ρ : ℕ) : share c ρ ≤ 1 := min_le_left _ _

noncomputable def panelFactor (ρ : ℕ) :=
  60 * (1 + 3 * (ρ : ℝ)) ^ (1 / 16 : ℝ) + 181

/-- Uniform coefficient for the width of the undecided strip. -/
noncomputable def radius (c : ℝ) (ρ : ℕ) :=
  max (6 * c * panelFactor ρ) ((6 * c + loss c ρ) * loss c ρ) / 63

variable {c : ℝ} {k t ρ N : ℕ}

theorem radius_nonneg (hc : 0 ≤ c) (ρ : ℕ) : 0 ≤ radius c ρ := by
  unfold radius panelFactor
  positivity

private theorem panel_size (hn : 1 ≤ N) (hk : k ≤ N) (hρ : 1 ≤ ρ)
    (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    (rounding ρ k.sqrt : ℝ) ≤ panelFactor ρ * (N : ℝ) ^ (1 / 32 : ℝ) := by
  have he := (panel_scale hρ ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) (by norm_num)) (by positivity))
  have hp : 1 ≤ (N : ℝ) ^ (1 / 32 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  unfold rounding panelFactor
  push_cast
  linarith only [hp, he]

private theorem error_bounds (hc : 0 ≤ c) (hn : 1 ≤ N) (hk : k ≤ N) (hρ : 1 ≤ ρ)
    (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    let E := 63 * (radius c ρ * (N : ℝ) ^ (9 / 32 : ℝ))
    6 * c * √(k.sqrt : ℝ) * rounding ρ k.sqrt ≤ E ∧
      (6 * c * √(k.sqrt : ℝ) + loss c ρ) * loss c ρ ≤ E := by
  have ha : √(k.sqrt : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.sqrt_le_sqrt ((Real.nat_sqrt_le_real_sqrt (a := k)).trans
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hk)))
    rw [Real.sqrt_eq_rpow (√(N : ℝ)), Real.sqrt_eq_rpow (N : ℝ),
      ← Real.rpow_mul (by positivity)] at this
    norm_num at this
    exact this
  have hb := panel_size hn hk hρ ht
  have hl : 0 ≤ loss c ρ := by unfold loss; positivity
  have hp : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 32 : ℝ) =
      (N : ℝ) ^ (9 / 32 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hu : √(k.sqrt : ℝ) ≤ (N : ℝ) ^ (9 / 32 : ℝ) :=
    ha.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have hv : 1 ≤ (N : ℝ) ^ (9 / 32 : ℝ) := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hw := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
  dsimp only [radius]
  constructor
  · have hh := mul_le_mul_of_nonneg_right
      (le_max_left (6 * c * panelFactor ρ) ((6 * c + loss c ρ) * loss c ρ))
      (by positivity : 0 ≤ (N : ℝ) ^ (9 / 32 : ℝ))
    linarith only [hh, mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6 * c),
      congrArg (6 * c * panelFactor ρ * ·) hp]
  have hh := mul_le_mul_of_nonneg_right
    (le_max_right (6 * c * panelFactor ρ) ((6 * c + loss c ρ) * loss c ρ))
    (by positivity : 0 ≤ (N : ℝ) ^ (9 / 32 : ℝ))
  linarith only [hh, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 6 * c * loss c ρ),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (loss c ρ))]

private theorem cutoff_left {E : ℝ} {v : ℕ} (he : 0 ≤ E)
    (hv : (v : ℝ) + E < 2 * share c ρ * t) :
    63 * ((v : ℝ) + E) < balance c ρ * t := by
  have hp : 0 < balance c ρ := by
    by_contra! hh
    rw [share, max_eq_left (div_nonpos_of_nonpos_of_nonneg hh (by norm_num)),
      min_eq_right zero_le_one] at hv
    linarith only [hv, he, Nat.cast_nonneg (α := ℝ) v]
  have hb : share c ρ ≤ balance c ρ / 126 := by
    rw [share, max_eq_right (by positivity)]
    exact min_le_right _ _
  linarith only [hv, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg t)]

private theorem cutoff_right {E : ℝ} {v : ℕ} (he : 0 ≤ E) (hv : v ≤ 2 * t)
    (hh : 63 * (v : ℝ) ≤ balance c ρ * t + 63 * E) :
    (v : ℝ) ≤ 2 * share c ρ * t + E := by
  rcases le_total 1 (max 0 (balance c ρ / 126)) with hl | hl
  · rw [share, min_eq_left hl]
    linarith only [he, show (v : ℝ) ≤ 2 * t by exact_mod_cast hv]
  rw [share, min_eq_right hl]
  linarith only [hh, mul_le_mul_of_nonneg_right (le_max_right 0 (balance c ρ / 126))
    (Nat.cast_nonneg t)]

/-- The same bound works for every decision lying between
the actual joint construction and the relaxed test. -/
theorem strip {P : ℕ → Prop} (hc : 0 ≤ c) (hρ : 1 ≤ ρ)
    (lo : ∀ k, Joint c ρ k → P k) (hi : ∀ k, P k → Possible c ρ k)
    (hn : 1 ≤ N) (ht : max 172000 (65536 + 5500 * ρ) ≤ t) (hu : t < N.sqrt) :
    Prefix.Strip P (share c ρ) (radius c ρ * (N : ℝ) ^ (9 / 32 : ℝ)) t := by
  intro v hv
  let k := t ^ 2 + v
  have hs : k.sqrt = t := by
    have hl : t ≤ k.sqrt := Nat.le_sqrt'.mpr (Nat.le_add_right _ _)
    have hh : k.sqrt < t + 1 := Nat.sqrt_lt'.mpr (by unfold k; nlinarith)
    omega
  have hk : k ≤ N := by
    have ha := Nat.le_sqrt'.mp (show t + 1 ≤ N.sqrt from hu)
    unfold k
    nlinarith only [ha, hv]
  have ht' : 65536 + 5500 * ρ ≤ k.sqrt := by omega
  obtain ⟨ha, hb⟩ := error_bounds hc hn hk hρ ht'
  have he : 0 ≤ radius c ρ * (N : ℝ) ^ (9 / 32 : ℝ) :=
    mul_nonneg (radius_nonneg hc _) (by positivity)
  have hd : k - k.sqrt ^ 2 = v := by rw [hs]; exact Nat.add_sub_cancel_left _ _
  constructor
  · intro hp
    apply lo k
    apply joint_of_offset hc hρ ht' (by omega)
    have hh := cutoff_left he hp
    rw [hd, hs] at *
    linarith only [ha, hh]
  intro hp
  apply cutoff_right he hv
  have hh := ((hi k hp).offset hc ht').trans (add_le_add le_rfl hb)
  rwa [hd, hs] at hh

end PauliReadout.Critical
