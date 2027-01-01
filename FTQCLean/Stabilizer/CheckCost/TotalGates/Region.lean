/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Profile
import FTQCLean.Stabilizer.CheckCost.TotalGates.Length

/-!
# Certifying the full peak by the two-site count

The projected profile bounds the smallest class from below.
Together with the total price, this gives enough common
neighbors to recover the rank and the cut at the full peak.
No small-premium hypothesis is required.
-/

open Symp.Checks

namespace StabCode.Work

/-- The two-site test, supplemented by a lower bound `v`
on the smallest class. -/
structure PeakRegion (k d b u v : ℕ) : Prop extends TotalTest k d b u where
  tall : 3 ≤ u
  side : 3 * v ≤ u
  cut : 3 * v * (2 * (d + 3) - 7 * v) + 14 * b ^ 2 + 252 * d < 42 * k
  neighbors : 8 * d + 48 ≤ 28 * u + 2 * v

namespace PeakRegion

variable {k d b u v e r q L B z C X n U : ℕ}
  (p : PeakRegion k d b u v)
include p

theorem bounds (h : PairProfile k e q L B z X) (he : e + q ≤ d) :
    u < L ∧ v < z := by
  obtain ⟨hb, hl⟩ := h.test_bounds he p.toTotalTest
  refine ⟨hl, ?_⟩
  by_contra! hn
  have hu : 7 * L ≤ 2 * (d + 3) := by have := h.load; have := h.parity; omega
  have hs := p.side
  have hm : 3 * z * (L - z) ≤ 3 * v * (L - v) := by
    have ha := Nat.sub_add_cancel (by omega : v ≤ L)
    have hc := Nat.sub_add_cancel (by omega : z ≤ L)
    nlinarith only [mul_nonneg (show 0 ≤ (v : ℤ) - z by omega)
      (show 0 ≤ (L : ℤ) - v - z by omega), congrArg (v * ·) ha, congrArg (z * ·) hc]
  have ht := Nat.mul_le_mul_left (3 * v)
    (by omega : 7 * (L - v) ≤ 2 * (d + 3) - 7 * v)
  linarith only [ht, hm, h.cut, p.cut, Nat.pow_le_pow_left hb.le 2, he, Nat.zero_le q]

theorem room (h : CoreProfile k e r q L C z) (f : PairProfile k e q L B z X)
    (he : e + r ≤ d) : PeakRoom k e r L C z := by
  have := h.visible
  have := h.load
  obtain ⟨hl, hz⟩ := p.bounds f (by omega)
  have := p.tall
  have := p.neighbors
  have := h.space
  have := h.balance
  exact Or.inr (by omega)

/-- The peak after closing the short rows still respects
the supplied cap, and its narrow class exceeds `v`. -/
theorem profile {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U)
    (he : e + (n - k) ≤ d) :
    ∃ r q L B z l J, PeakProfile k e r q L B z l J ∧
      u < L ∧ v < z ∧ l ≤ U ∧ e + r ≤ d := by
  have hp : 0 < k := by have := p.size; have := Nat.sqrt_le_self k; omega
  obtain ⟨_, _, _, _, _, _, _, a, _, hl, _, hr, _, _, f⟩ :=
    peak_profile_of_room hm hd hk hw ht hp (fun hr h h' => p.room h h' (by omega))
  obtain ⟨hu, hv⟩ := p.bounds f (by have := a.visible; omega)
  exact ⟨_, _, _, _, _, _, _, a, hu, hv, hl, by omega⟩

end PeakRegion

end StabCode.Work
