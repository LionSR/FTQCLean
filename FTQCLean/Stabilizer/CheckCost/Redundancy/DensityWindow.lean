/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.DensityRounding

/-!
# Exact bands of constant optimal check count

If `3ar/2^r` tends to any number strictly between one half and one,
the optimum at rate `1-1/a` is eventually exactly `ar` sites. In these
bands the density constraint and the optimal rank both bind.
-/

open Filter Real
open scoped Topology

namespace StabCode.SingleDensity

variable {a r s : ℕ} {c : ℝ}

private theorem later (hs : 1 ≤ s) (hr : s ≤ r) (h : 3 * (s * a) + 1 ≤ 2 ^ s) :
    3 * (r * a) + 1 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ r hr ih =>
    have := Nat.mul_le_mul_right a (hs.trans hr)
    rw [pow_succ, Nat.succ_mul r a]
    omega

theorem window (ha : 2 ≤ a) (hr : 4 ≤ r)
    (hl : 2 ^ (r - 1) ≤ 3 * ((r - 1) * a)) (hu : 3 * (r * a) + 12 ≤ 2 ^ r) :
    densitySize a = r * a := by
  have h : SingleFits (r * a) r := .inr (.inr hu)
  refine le_antisymm ((h.rate ha (by have := Nat.mul_le_mul hr ha; omega) le_rfl).optimal ha) ?_
  obtain ⟨S, hk, hw, hd⟩ := densitySize_attained ha
  have hn := rains_odd_all (t := 1) hk hd
  rw [Fintype.card_fin] at hn
  have hh := hd.singleFits (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hh
  have hs := hh.necessary_rank (by omega)
  refine (Nat.mul_le_mul_right a ?_).trans hw
  by_contra! ht
  have := later (by omega : 1 ≤ S.rank) (by omega : S.rank ≤ r - 1)
    ((Nat.add_le_add_right (Nat.mul_le_mul_left 3 hw) _).trans hh.volume)
  omega

/-- Normalized leading demand on the available syndrome space. -/
noncomputable def fill (a r : ℕ) : ℝ := 3 * a * r / (2 : ℝ) ^ r

variable {A : ℕ → ℕ}

theorem window_eventually (ha : Tendsto A atTop atTop)
    (h : Tendsto (fun r => fill (A r) r) atTop (𝓝 c)) (hl : 1 / 2 < c) (hu : c < 1) :
    ∀ᶠ r in atTop, densitySize (A r) = r * A r := by
  have hp : Tendsto (fun r : ℕ => (2 : ℝ) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h₁ := (h.sub (h.div_atTop tendsto_natCast_atTop_atTop)).eventually
    (lt_mem_nhds (show 1 / 2 < c - 0 by linarith))
  have h₂ := (h.add (hp.const_div_atTop 12)).eventually
    (gt_mem_nhds (show c + 0 < 1 by linarith))
  filter_upwards [eventually_ge_atTop 4, ha.eventually (eventually_ge_atTop 2), h₁, h₂]
    with r hr hA hx hy
  apply window hA hr
  · have hr₀ : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    change 1 / 2 < fill (A r) r - fill (A r) r / r at hx
    have he : fill (A r) r - fill (A r) r / r =
        3 * (((r - 1 : ℕ) : ℝ) * A r) / (2 : ℝ) ^ r := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, fill]
      field_simp
    have hpow : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [he, lt_div_iff₀ (by positivity), hpow] at hx
    exact_mod_cast (by linarith : (2 : ℝ) ^ (r - 1) ≤ 3 * (((r - 1 : ℕ) : ℝ) * A r))
  change fill (A r) r + 12 / 2 ^ r < 1 at hy
  rw [fill, ← add_div, div_lt_iff₀ (by positivity), one_mul] at hy
  exact_mod_cast (by linarith : 3 * ((r : ℝ) * A r) + 12 ≤ (2 : ℝ) ^ r)

/-- Changing `a` by one changes `fill` by this much. -/
noncomputable def mesh (r : ℕ) := 3 * (r : ℝ) / (2 : ℝ) ^ r

noncomputable def sample (c : ℝ) (r : ℕ) := ⌊c / mesh r⌋₊

theorem mesh_limit : Tendsto mesh atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (by norm_num : (1 : ℝ) < 2)).const_mul 3
  unfold mesh
  simpa [← mul_div_assoc] using ht

theorem mesh_pos (hr : 1 ≤ r) : 0 < mesh r := by unfold mesh; positivity

theorem sample_grows (hc : 0 < c) : Tendsto (sample c) atTop atTop := by
  have hm : Tendsto mesh atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_limit,
      (eventually_ge_atTop 1).mono fun _ hr => mesh_pos hr⟩
  have ht := hm.inv_tendsto_nhdsGT_zero.const_mul_atTop hc
  unfold sample
  simpa [Function.comp_def, div_eq_mul_inv] using tendsto_nat_floor_atTop.comp ht

theorem sample_fill (hc : 0 < c) :
    Tendsto (fun r => fill (sample c r) r) atTop (𝓝 c) := by
  have he (r) : fill (sample c r) r = (sample c r : ℝ) * mesh r := by
    unfold fill mesh
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun r => c - mesh r) atTop (𝓝 c) by simpa using mesh_limit.const_sub c)
    tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have ht : c / mesh r < (sample c r : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (mesh_pos hr), add_mul, one_mul] at ht
    rw [he]
    linarith
  filter_upwards [eventually_ge_atTop 1] with r hr
  rw [he, ← le_div_iff₀ (mesh_pos hr)]
  exact Nat.floor_le (div_nonneg hc.le (mesh_pos hr).le)

end StabCode.SingleDensity
