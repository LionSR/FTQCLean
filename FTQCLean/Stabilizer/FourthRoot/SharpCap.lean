/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Precise
import FTQCLean.Stabilizer.FourthRoot.Shortfall

/-!
# A finite converse for savings from the peak

For a saving of `ρ` from `3t+1`, the missing-row test
reduces the additive loss in three times the premium
to `51 + 11ρ`, uniformly across the square interval.
-/

namespace StabCode.Work

/-- Demand when `ρ` fewer interactions than `3t+1`
are allowed at the busiest qubit. -/
def peakDemand (k ρ : ℕ) := 63 * (k - k.sqrt ^ 2) + (56 + 42 * ρ) * k.sqrt

variable {k e r q L B z l J ρ : ℕ}

private theorem residual (k : ℕ) : k - k.sqrt ^ 2 ≤ 2 * k.sqrt :=
  Nat.sub_le_iff_le_add.mpr (by nlinarith only [Nat.lt_succ_sqrt' k])

theorem peakDemand_upper (k ρ : ℕ) : peakDemand k ρ ≤ (182 + 42 * ρ) * k.sqrt := by
  unfold peakDemand
  rw [add_mul, add_mul]
  have := residual k
  omega

private theorem escape (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hs : (232 + 42 * ρ) * k.sqrt < slack k e ^ 2) :
    (peakDemand k ρ - 1).sqrt + 309 < slack k e := by
  let x := (peakDemand k ρ - 1).sqrt
  have hx : x ^ 2 ≤ (182 + 42 * ρ) * k.sqrt :=
    ((Nat.sqrt_le' _).trans (Nat.sub_le _ _)).trans (peakDemand_upper _ _)
  have hu : 16 * x ≤ k.sqrt := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [hx, Nat.mul_le_mul_right k.sqrt
      (show 256 * (182 + 42 * ρ) ≤ k.sqrt by omega)]
  change x + 309 < _
  apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
  nlinarith only [hs, hx, hu, hk, Nat.zero_le ρ]

namespace CappedProfile

private theorem scale_test (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hs : slack k e ^ 2 ≤ (232 + 42 * ρ) * k.sqrt) (ht : 11 * slack k e ≤ k.sqrt) :
    84 * (k - k.sqrt ^ 2) + 84 * (298 + 36 * ρ + 1) ^ 2 + 224 * k.sqrt +
        112 * slack k e + 840 * (82 + 9 * ρ) + (2 * slack k e + 880 + 162 * ρ) ^ 2 ≤
      168 * (11 + 2 * ρ) * (k.sqrt - (298 + 36 * ρ) - 2) := by
  have h₁ : (880 + 162 * ρ) ^ 2 ≤ (12 + ρ) * k.sqrt := by
    nlinarith only [Nat.mul_le_mul_left (12 + ρ) hk, Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]
  have h₂ : (298 + 36 * ρ + 1) ^ 2 ≤ (2 + ρ) * k.sqrt := by
    nlinarith only [Nat.mul_le_mul_left (2 + ρ) hk, Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]
  have h₃ : (2 * slack k e + 880 + 162 * ρ) ^ 2 ≤ (1152 + 198 * ρ) * k.sqrt := by
    nlinarith only [hs, h₁, sq_nonneg ((slack k e : ℤ) - 4 * (880 + 162 * (ρ : ℤ)))]
  have h₄ : 167 * k.sqrt ≤ 168 * (k.sqrt - (298 + 36 * ρ) - 2) := by omega
  linarith only [h₂, h₃, residual k, ht, Nat.mul_le_mul_left (11 + 2 * ρ) h₄, hk,
    Nat.zero_le ρ, Nat.zero_le (ρ * k.sqrt)]

variable (h : CappedProfile k e r q L B z l J)
include h

private theorem priced_mass (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hs : slack k e ^ 2 ≤ (232 + 42 * ρ) * k.sqrt) :
    B ^ 2 ≤ (289 + 52 * ρ) * k.sqrt := by
  rcases Nat.eq_zero_or_pos ρ with rfl | hp
  · exact h.concentrated (by omega) hs
  have hu : 20 * slack k e ≤ k.sqrt := by
    by_contra! hn
    have hl : 400 * (232 + 42 * ρ) ≤ k.sqrt := by omega
    nlinarith only [hs, Nat.mul_le_mul_right k.sqrt hl,
      Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)]
  have hm := h.shortfall_mass (by omega) hu
  nlinarith only [Nat.pow_le_pow_left hm 2, hs, Nat.zero_le k.sqrt, Nat.zero_le (ρ * k.sqrt)]

theorem sharp_test (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hl : l + ρ ≤ 3 * k.sqrt + 1)
    (hs : slack k e ^ 2 ≤ (232 + 42 * ρ) * k.sqrt) :
    peakDemand k ρ ≤ (slack k e + 11 * ρ - 309) ^ 2 := by
  let U := 3 * k.sqrt + 1 - ρ
  let Y := 2 * slack k e + 20 * ρ - 692
  let P := slack k e + 11 * ρ - 309
  have he := h.slack_eq
  have ht := h.high
  have hp : 360 ≤ slack k e := by
    have hw : 14 * k.sqrt ≤ (slack k e + 154) ^ 2 :=
      h.net_lower h.net (by have := h.full; have := h.charge; omega) (fun _ => h.imbalance)
    by_contra! hn
    nlinarith only [hw, hk, Nat.zero_le ρ,
      Nat.pow_lt_pow_left (Nat.add_lt_add_right hn 154) (by decide : 2 ≠ 0)]
  have hu : U + ρ = 3 * k.sqrt + 1 := Nat.sub_add_cancel (by omega)
  have hy : Y + 692 = 2 * slack k e + 20 * ρ := Nat.sub_add_cancel (by omega)
  have hv : P + 309 = slack k e + 11 * ρ := Nat.sub_add_cancel (by omega)
  have hb := h.priced_mass hk hs
  obtain ⟨ha, hb⟩ := h.offsets ht hb (a := 82 + 9 * ρ) (b := 298 + 36 * ρ)
    (by linarith only [Nat.zero_le ρ]) (by linarith only [Nat.zero_le ρ])
  have hh := h.precise (U := U) (Y := Y) (by omega) (by omega) ha hb (by omega)
    (by omega : 2 * slack k e + 14 * (82 + 9 * ρ) + (298 + 36 * ρ) ≤
      2 * slack k e + 880 + 162 * ρ + 566) (scale_test hk hs ht) (by omega) (by omega)
  change peakDemand k ρ ≤ P ^ 2
  unfold peakDemand
  nlinarith only [hh, he, hu, hy, hv, hp, Nat.sub_add_cancel (Nat.sqrt_le' k),
    congrArg (· ^ 2) hu, congrArg (· * ρ) hu, congrArg (· ^ 2) hy, congrArg (· ^ 2) hv,
    Nat.mul_le_mul_right ρ hp, Nat.zero_le (ρ ^ 2), Nat.zero_le ρ]

end CappedProfile

/-- A uniform necessary premium for `3t+1-ρ` or fewer touches,
including generating lists with redundant checks. -/
theorem peak_lower {n : ℕ} {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ 3 * k.sqrt + 1 - ρ)
    (hx : 65536 * (ρ + 1) ≤ k.sqrt) :
    23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤ 3 * e + 51 + 11 * ρ := by
  have hp : 0 < k := by have := Nat.sqrt_le_self k; omega
  have hfit : Fits k n e := ⟨n, by omega, of_rows hm hd hk hg⟩
  have := hfit.premium_le
  have := premium_parity_lower k
  by_cases hs : slack k e ^ 2 ≤ (232 + 42 * ρ) * k.sqrt
  · have hu : 11 * slack k e ≤ k.sqrt := by
      by_contra! hn
      have hl : 121 * (232 + 42 * ρ) ≤ k.sqrt := by omega
      nlinarith only [hs, Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0),
        Nat.mul_le_mul_right k.sqrt hl]
    obtain ⟨_, _, _, _, _, _, _, h, hl, _⟩ := capped_profile hm hd hk hg ht hp hu
    have hh := h.sharp_test hx (by omega) hs
    have he : 0 < peakDemand k ρ := Nat.add_pos_right _ (Nat.mul_pos
      (by omega : 0 < 56 + 42 * ρ) (by omega : 0 < k.sqrt))
    have hw : (peakDemand k ρ - 1).sqrt < slack k e + 11 * ρ - 309 := Nat.sqrt_lt'.mpr (by omega)
    unfold slack at hw
    omega
  have hw := escape (e := e) hx (by omega)
  unfold slack at hw
  omega

end StabCode.Work
