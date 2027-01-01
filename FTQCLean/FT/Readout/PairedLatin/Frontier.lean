/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Obstruction
import FTQCLean.FT.Readout.Bounds.ShortPrices
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Rates

/-!
# Optimizing the clock and the hardware at a fixed gate premium

At the paired Latin price the minimum possible interaction depth
is within a constant of three times the square root of the payload.
The minimum number of extra wires, counting *both* spare sites
and controls, has leading coefficient six. Both minima are over
all lengths. One circuit attains all three leading terms.
-/

open StabCode.Work Symp.Checks.PairedLatin

noncomputable section

namespace PauliReadout

variable {n k A T e : ℕ}

/-- Least two-qubit depth with a gate premium of at most `e`. -/
def depthAtPremium (k e : ℕ) :=
  sInf {T | ∃ n A, Direct n k A (n + 2 * k + e) T}

/-- Least total number of data and control wires above the payload. -/
def wiresAtPremium (k e : ℕ) :=
  sInf {w | ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ n - k + A ≤ w}

/-- Sharp length cutoff for the exact unconstrained gate price. -/
theorem direct_onset (ha : n - k ≤ A) :
    (∃ T, Direct n k A (n + 2 * k + premium k) T) ↔ k + onset k ≤ n :=
  ⟨fun ⟨_, h⟩ => iff_onset.mp h.work_bound, fun hn => ⟨_, direct_of_work ha (iff_onset.mpr hn)⟩⟩

theorem Direct.of_premium (he : premium k ≤ e) :
    Direct (k + spare k e) k (spare k e)
      (k + spare k e + 2 * k + e) (k + spare k e + (k + spare k e - k) - 1) :=
  direct_of_work (by omega) ((spare_spec he).at_length le_rfl)

theorem Direct.depth_le (h : Direct n k A (n + 2 * k + e) T) :
    depthAtPremium k e ≤ T := Nat.sInf_le ⟨n, A, h⟩

theorem Direct.wires_le (h : Direct n k A (n + 2 * k + e) T) :
    wiresAtPremium k e ≤ n - k + A := Nat.sInf_le ⟨n, A, T, h, le_rfl⟩

theorem depthAtPremium_spec (he : premium k ≤ e) :
    ∃ n A, Direct n k A (n + 2 * k + e) (depthAtPremium k e) :=
  Nat.sInf_mem (s := {T | ∃ n A, Direct n k A (n + 2 * k + e) T})
    ⟨_, _, _, Direct.of_premium he⟩

theorem wiresAtPremium_spec (he : premium k ≤ e) :
    ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ n - k + A ≤ wiresAtPremium k e :=
  Nat.sInf_mem (s := {w | ∃ n A T, Direct n k A (n + 2 * k + e) T ∧ n - k + A ≤ w})
    ⟨_, _, _, _, Direct.of_premium he, le_rfl⟩

/-- A fixed fractional saving below the threshold costs a fixed
positive fraction of the square-root term in work. -/
theorem Relaxed.tradeoff (h : Relaxed n k A (n + 2 * k + e) T) :
    3 * k.sqrt ≤ min T (min A (n - k)) + 33 * slack k e := by
  by_cases hs : 11 * slack k e ≤ k.sqrt
  · have := (h.near_optimum hs).1
    omega
  omega

theorem wiresAtPremium_bounds (he : premium k ≤ e) :
    6 * k.sqrt ≤ wiresAtPremium k e + 66 * slack k e ∧
    wiresAtPremium k e ≤ 2 * spare k e := by
  obtain ⟨_, _, _, h, hw⟩ := wiresAtPremium_spec he
  have := h.relaxed.tradeoff
  have := (Direct.of_premium he).wires_le
  omega

theorem depthAtPremium_bounds (k : ℕ) :
    3 * k.sqrt ≤ depthAtPremium k (cost k) + 33 * slack k (cost k) ∧
    depthAtPremium k (cost k) ≤ ticks k := by
  obtain ⟨_, _, h⟩ := depthAtPremium_spec (Fits.paired k).premium_le
  have := h.relaxed.tradeoff
  exact ⟨by omega, (Direct.paired (n := k + room k) (A := room k) le_rfl (by omega)).depth_le⟩

/-- Allow any number of controls and any length under a given
excess gate budget. A fourth-root surcharge leaves only a
constant number of layers available to save. -/
theorem depthAtPremium_constant {c : ℕ} (he : premium k ≤ e)
    (hs : 11 * slack k e ≤ k.sqrt) (hc : slack k e ^ 2 ≤ c * k.sqrt) :
    15 * k.sqrt ≤ 5 * depthAtPremium k e + 9 * c + 192 := by
  obtain ⟨_, _, h⟩ := depthAtPremium_spec he
  have := h.constant_loss hs hc
  omega

/-- A finite gate-price interval for all deadlines at or above
the paired Latin clock. -/
theorem freeExcess_paired (ht : ticks k ≤ T) :
    premium k ≤ freeExcess k T ∧ freeExcess k T ≤ cost k := by
  have h := (Direct.paired (n := k + room k) (A := room k) le_rfl (by omega)).mono
    le_rfl le_rfl le_rfl ht
  have hg : cost k ∈ {e | ∃ n A, Direct n k A (n + 2 * k + e) T} := ⟨_, _, h⟩
  obtain ⟨_, _, hu⟩ : ∃ n A, Direct n k A (n + 2 * k + freeExcess k T) T :=
    Nat.sInf_mem ⟨_, hg⟩
  exact ⟨by have := hu.payload_bound; omega, Nat.sInf_le hg⟩

end PauliReadout
