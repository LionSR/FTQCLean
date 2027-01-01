/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.IntervalCases
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Profile

/-!
# The price of a cap on the peak load

Compare the full peak with the given cap, allowing the
off-peak charge to increase by eleven units per missing
vertex. The quadratic cost of the lost edges dominates this
increase. The result keeps the position between squares.
-/

namespace StabCode.Work

namespace CappedProfile

variable {k e r q L B z l J U c a b : ℕ} (h : CappedProfile k e r q L B z l J)
include h

/-- Numerical test at an arbitrary cap. The parameters `a,b`
give upper bounds on the two deficits in the moment and cut. -/
theorem at_cap {Y : ℕ} (hu : l ≤ U) (hb : B ^ 2 ≤ c * k.sqrt)
    (ha : 11 * (c + 192) ≤ 65 * a) (hv : 11 * (2 * c + 288) ≤ 32 * b)
    (hy : 6 * e + 18 + 3 * a + b ≤ 11 * U + 13 * k.sqrt + Y)
    (hs : 93 * U + 149 * a + 22 * Y + 2244 ≤ 447 * k.sqrt) :
    252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668 := by
  obtain ⟨h₁, h₂⟩ := h.offsets h.high hb ha hv
  let X := J + 6 * (r - l)
  let d := U - l
  have hd : d + l = U := Nat.sub_add_cancel hu
  have hl := h.load
  have hf := h.full
  have hr := h.rows
  have hp := h.charge
  have hx : X ≤ Y + 11 * d := by unfold X; omega
  have hz : 149 * d + 22 * Y + 2244 ≤ 56 * U := by omega
  have he := h.census
  change 252 * k + 1848 * l ≤ 28 * l ^ 2 + X ^ 2 + 36 * X + 672 * e + 8668 at he
  rw [← hd] at hz ⊢
  nlinarith only [he, hx, Nat.pow_le_pow_left hx 2, Nat.mul_le_mul_left d hz]

/-- Within this price window the off-peak mass is small
enough for constant moment and cut deficits. -/
theorem concentrated (hk : 65536 ≤ k.sqrt) (hd : slack k e ^ 2 ≤ 232 * k.sqrt) :
    B ^ 2 ≤ 289 * k.sqrt := by
  let t := k.sqrt
  let u := t.sqrt
  have ht : 256 ≤ u := Nat.le_sqrt.mpr hk
  have hu : u ^ 2 ≤ t := Nat.sqrt_le' t
  have hv : t < (u + 1) ^ 2 := Nat.lt_succ_sqrt' t
  have he := h.slack_eq
  have hr := h.slack_ge
  have hx : 4 * slack k e ≤ 61 * (u + 1) := by
    by_contra! hh
    nlinarith only [hd, hv, Nat.pow_le_pow_left hh.le 2]
  have hp : 12 * (e + 3) + 1343 ≤ 92 * t + 61 * u := by unfold t at *; omega
  have h₁ : e ≤ 8 * t := (h.concentrated_regime h.high).1
  have hb : B ≤ 3 * slack k e := (h.rigidity h.high).2.1
  by_cases hy : B ≤ 17 * u
  · nlinarith only [Nat.pow_le_pow_left hy 2, hu]
  have hf : 70 * (B + 17 * u) ≤ 6 * (e + 3) := by
    have := h.high
    unfold t at *
    omega
  have hw : 6 * (e + 3) * (17 * u) + 70 * B ^ 2 ≤
      6 * (e + 3) * B + 70 * (17 * u) ^ 2 := by
    have hn := Nat.mul_le_mul_right (B - 17 * u) hf
    have hh := Nat.sub_add_cancel (show 17 * u ≤ B by omega)
    nlinarith only [hn, congrArg (fun x => 6 * (e + 3) * x) hh,
      congrArg (fun x => 70 * (B + 17 * u) * x) hh]
  have hh : 3 * (e + 3) + 261 ≥ 23 * t := by unfold t; omega
  have hf' := Nat.pow_le_pow_left hp 2
  have h₃ : 256 * u ≤ t := by nlinarith only [ht, hu]
  exfalso
  nlinarith only [h.off_peak, hw, hf', hu, h₁, hk, hh, ht, h₃, Nat.sqrt_le' k,
    Nat.mul_le_mul_right u hh, Nat.mul_le_mul_left t ht]

/-- Keep the discontinuity between caps `3t` and `3t+1`.
At the first square the respective coefficients are 98 and 56. -/
theorem window {w : ℕ} (hk : 65536 ≤ k.sqrt) (hw : w ≤ 1) (hl : l ≤ 3 * k.sqrt + w)
    (hd : slack k e ^ 2 ≤ 232 * k.sqrt) :
    63 * (k - k.sqrt ^ 2) + (98 - 42 * w) * k.sqrt ≤ (slack k e - 40) ^ 2 := by
  let d := slack k e
  have ht : 11 * d ≤ k.sqrt := h.high
  have hp : 90 ≤ d := h.slack_ge
  have he : 23 * k.sqrt + d = 3 * e + 360 := h.slack_eq
  let Y := 2 * d - 158
  have hy : Y + 158 = 2 * d := Nat.sub_add_cancel (by omega)
  have hh := h.at_cap (Y := Y) (a := 82) (b := 298) hl (h.concentrated hk hd)
    (by decide) (by decide) (by omega) (by omega)
  have hx : d - 40 + 40 = d := Nat.sub_add_cancel (by omega)
  have hu := Nat.sub_add_cancel (Nat.sqrt_le' k)
  change _ ≤ (d - 40) ^ 2
  interval_cases w <;> norm_num at hh ⊢ <;>
    nlinarith only [hh, he, hy, hx, hu, congrArg (· ^ 2) hy, congrArg (· ^ 2) hx, hp]

end CappedProfile

variable {n k e w : ℕ}

/-- Squared fourth-root term forced by at most `3⌊√k⌋+w`
interactions at each site, for `w = 0` or `w = 1`. -/
def capDemand (k w : ℕ) := 63 * (k - k.sqrt ^ 2) + (98 - 42 * w) * k.sqrt

private theorem over_window (hw : w ≤ 1) (hk : 65536 ≤ k.sqrt)
    (hd : 232 * k.sqrt < slack k e ^ 2) : capDemand k w ≤ (slack k e - 40) ^ 2 := by
  have hh : 3800 ≤ slack k e := by
    by_contra! hn
    nlinarith only [Nat.pow_le_pow_left hn.le 2, hk, hd]
  have hu : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have he : k - k.sqrt ^ 2 ≤ 2 * k.sqrt := Nat.sub_le_iff_le_add.mpr (by nlinarith only [hu])
  have hx := Nat.sub_add_cancel (show 40 ≤ slack k e by omega)
  unfold capDemand
  interval_cases w <;> norm_num <;>
    nlinarith only [hd, Nat.mul_le_mul_right (slack k e) hh, he, Nat.zero_le k.sqrt,
      hx, congrArg (· ^ 2) hx]

/-- Any generating list with the specified peak cap pays the
position-dependent surcharge, regardless of degeneracy. -/
theorem demand_lower {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt + w)
    (hw : w ≤ 1) (hx : 65536 ≤ k.sqrt) :
    23 * k.sqrt + (capDemand k w - 1).sqrt + 1 ≤ 3 * e + 320 := by
  have hp : 0 < k := by have := Nat.sqrt_le_self k; omega
  have hh : capDemand k w ≤ (slack k e - 40) ^ 2 := by
    by_cases hs : slack k e ^ 2 ≤ 232 * k.sqrt
    · have hu : 11 * slack k e ≤ k.sqrt := by
        by_contra! hn
        nlinarith only [hs, Nat.pow_le_pow_left hn.le 2, Nat.mul_le_mul_right k.sqrt hx, hx]
      obtain ⟨_, _, _, _, _, _, _, h, hl, _⟩ := capped_profile hm hd hk hg ht hp hu
      exact h.window hx hw hl hs
    exact over_window hw hx (by omega)
  have he : 0 < capDemand k w := by
    unfold capDemand
    have hl : 0 < 98 - 42 * w := by omega
    have := Nat.mul_pos hl (show 0 < k.sqrt by omega)
    omega
  have hu : (capDemand k w - 1).sqrt < slack k e - 40 := Nat.sqrt_lt'.mpr (by omega)
  unfold slack at hu
  omega

end StabCode.Work
