/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.LayerCost
import FTQCLean.Stabilizer.CheckCost.Incidence.SparseIncidence

/-!
# Finite certificates for the optimal site load and gate cost

The converse uses an arbitrary integer test price for a syndrome.
A packet packing certificate gives upper bounds on both minima.
-/

open Symp.Checks F2.WeightFloor

namespace PauliReadout

variable {n k r d w s u A : ℕ}

/-- Coordinate the three minima when any feasible caps are known.
The inequalities use the *optimal* peak degrees, which can be
attained on different codes. -/
theorem Caps.coord (h : Caps n k d w) (ha : n - k ≤ A) :
    (∃ T, Direct n k A (leastGates n k A) T) ∧
    leastGates n k A ≤ leastDegree n k * n ∧
    leastGates n k A ≤ leastWeight n k * (n - k) := by
  obtain ⟨b, hb⟩ := h.degree.1
  obtain ⟨c, hc⟩ := h.weight.1
  have h₁ := leastGates_spec (hb.direct.mono le_rfl ha (min_le_left _ _) le_rfl)
  have h₂ := leastGates_spec (hc.direct.mono le_rfl ha (min_le_right _ _) le_rfl)
  exact ⟨h₁.1, h₁.2, h₂.2⟩

theorem Caps.of_budget {W : ℕ} (h : Packet.Budget n r d W) :
    Caps n (n - r) d n := by
  obtain ⟨S, M, hM, hd, _, hi, _, hk⟩ := h
  exact ⟨_, S, M, hM, hd, by omega, hi, fun j => by simpa using (M j).weight_le_card⟩

/-- **A finite certificate.** The final inequality is a lower
bound against every code, including degenerate ones. -/
theorem Caps.pricing (h : Caps n (n - r) d w) (ha : r ≤ A) (s : ℕ) :
    leastDegree n (n - r) ≤ d ∧
    leastGates n (n - r) A ≤ leastDegree n (n - r) * n ∧
    (3 * (n - r) + 1) * s ≤ 2 * leastGates n (n - r) A + saving r s := by
  obtain ⟨he, hg, _⟩ := h.coord (A := A) (by omega)
  obtain ⟨S, M, hM, hd, hk, _, hw⟩ := no_deadline_iff.mp he
  have hr : S.rank ≤ r := by
    have := S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  refine ⟨h.degree.2, hg, le_trans ?_ ((hM.isGeneratedBy.free_incidence hd hr s).trans ?_)⟩
  · gcongr
  gcongr

/-- Both costs from one comparison of binomial coefficients.
There is no restriction on the prime factors of the block size. -/
theorem finite_pricing (hn : 6 ≤ n) (hu : 2 ≤ u) (hr : 3 * u ≤ r)
    (hh : (if u = 2 then 45 else 54) * n ≤ r.choose (2 * u)) (ha : r ≤ A) (s : ℕ) :
    leastDegree n (n - r) ≤ 3 * u ∧
    leastGates n (n - r) A ≤ leastDegree n (n - r) * n ∧
    (3 * (n - r) + 1) * s ≤ 2 * leastGates n (n - r) A + saving r s :=
  (Caps.of_budget (Packet.site_budget hn hu hr hh)).pricing ha s

end PauliReadout
