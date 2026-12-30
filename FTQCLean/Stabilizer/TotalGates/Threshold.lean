/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TotalGates.Length
import FTQCLean.Stabilizer.FourthRoot.SharpCap
import FTQCLean.Stabilizer.TripartiteLatin.Separation

/-!
# Removing the length dependence of the resource threshold

At the tight tripartite budget, allowing a shorter register
would increase the available premium. First show that at most
86 sites could be removed. The peak bound with this extra
allowance rules out removing even one.
-/

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {k n G : ℕ}

/-- The total number of gates in the tight construction. -/
def tightGates (k : ℕ) := 3 * k + (3 * k.sqrt + 1 + tight k)

namespace TotalTest

private theorem rough {t r : ℕ} (hr : 3600 ≤ r) (ht : r ^ 2 ≤ t) :
    3600 * r ≤ t ∧ 12960000 ≤ t := by
  constructor <;> nlinarith only [hr, ht, Nat.mul_le_mul_left r hr]

private theorem gate_square {t r d : ℕ} (hr : 3600 ≤ r) (ht : r ^ 2 ≤ t)
    (hl : 64 * t ≤ 6 * (d + 3)) (hu : 6 * d ≤ 64 * t + 31 * r) :
    9 * (d + 3) ^ 2 + 129 * (16 * r) ^ 2 + 2944 * d <
      1024 * t ^ 2 + 6 * (d + 3) * (16 * r) := by
  obtain ⟨ha, hb⟩ := rough hr ht
  have hd : 6 * (d + 3) ≤ 64 * t + 31 * r + 18 := by omega
  nlinarith only [ha, hb, ht, hu, Nat.pow_le_pow_left hd 2, Nat.mul_le_mul_right r hl,
    Nat.mul_le_mul_right t hr]

theorem uniform (hr : 3600 ≤ k.sqrt.sqrt) :
    TotalTest k ((64 * k.sqrt + 31 * k.sqrt.sqrt) / 6)
      (16 * k.sqrt.sqrt) (3 * k.sqrt - 86) := by
  let d := (64 * k.sqrt + 31 * k.sqrt.sqrt) / 6
  obtain ⟨ha, hb⟩ := rough hr (Nat.sqrt_le' _)
  have hd' : 6 * d ≤ 64 * k.sqrt + 31 * k.sqrt.sqrt := Nat.mul_div_le _ _
  have hl : 64 * k.sqrt ≤ 6 * (d + 3) := by unfold d; omega
  change TotalTest k d _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : totalSlack k d ≤ 16 * k.sqrt.sqrt := by
      apply Nat.sub_le_iff_le_add.mpr
      omega
    linarith only [hc, ha, hb]
  · omega
  · have hs := gate_square hr (Nat.sqrt_le' k.sqrt) hl hd'
    exact hs.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sqrt_le' k)) _)
  have hs := Nat.sub_add_cancel (show 86 ≤ 3 * k.sqrt by omega)
  have hd : 24 * d ≤ 258 * k.sqrt := by unfold d; omega
  change (3 * k.sqrt - 86) ^ 2 + (16 * k.sqrt.sqrt) ^ 2 + 24 * d < _
  nlinarith only [Nat.sqrt_le' k, Nat.sqrt_le' k.sqrt, congrArg (· ^ 2) hs, hs, hd, hb]

theorem covers_tight (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    3 * k.sqrt + 1 + tight k ≤ (64 * k.sqrt + 31 * k.sqrt.sqrt) / 6 := by
  have hr : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have hk := (rough hr (Nat.sqrt_le' _)).2
  have hu : 144 * k.sqrt.sqrt.sqrt + 780 ≤ 3 * k.sqrt.sqrt := by
    nlinarith only [hp, Nat.sqrt_le' k.sqrt.sqrt, Nat.mul_le_mul_left k.sqrt.sqrt.sqrt hp]
  have := tight_bound (by omega : 65536 ≤ k.sqrt)
  omega

end TotalTest

/-- No competing length can convert more than 86 saved sites
into extra premium under this absolute gate budget. -/
theorem tight_rough (h : Work n k 3 G) (hg : G ≤ tightGates k)
    (hp : 60 ≤ k.sqrt.sqrt.sqrt) : k + (3 * k.sqrt - 86) < n := by
  have hr : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 12960000 ≤ k.sqrt := Nat.le_sqrt.mp hr
  obtain ⟨_, _, _, _, _, _, f, he, hl⟩ := h.total_profile
    (hg.trans (Nat.add_le_add_left (TotalTest.covers_tight hp) _))
    (by have := Nat.sqrt_le_self k; omega)
  have := f.test he (TotalTest.uniform hr)
  omega

/-- Every competitor at the same total gate count needs at
least the length of the tight circuit. -/
theorem tight_length (h : Work n k 3 G) (hg : G ≤ tightGates k)
    (hp : 60 ≤ k.sqrt.sqrt.sqrt) : k + (3 * k.sqrt + 1) ≤ n := by
  have hr : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 12960000 ≤ k.sqrt := Nat.le_sqrt.mp hr
  have := h.tight_rough hg hp
  by_contra! hn
  obtain ⟨S, M, hm, hd, hk, hw⟩ := h
  have hdim := S.rank_add_numLogical
  rw [Fintype.card_fin] at hdim
  have hl (i) : Symp.Checks.siteLoad (fun j => (M j).toSymp) i ≤ S.rank :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hh := peak_lower (ρ := 1) (e := tight k + 86) hm.isGeneratedBy hd hk
    (hw.trans (by unfold tightGates at hg; omega)) (fun i => (hl i).trans (by omega)) (by omega)
  have he : peakDemand k 1 = capDemand k 0 := by simp [peakDemand, capDemand]
  rw [he] at hh
  have := tight_separation hp
  omega

end StabCode.Work
