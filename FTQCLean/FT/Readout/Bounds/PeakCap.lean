/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.FourthRoot
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Cap

/-!
# A premium forced by a cap on any one of three resources

The cap can be on spare sites, control wires or circuit depth.
The other resources can be arbitrarily large. Even a circuit
that interleaves copying with interactions and receives all
sign repairs for free satisfies the bound.
-/

open StabCode.Work

namespace PauliReadout

variable {n k A G T e w : ℕ}

theorem Relaxed.capped_profile (h : Relaxed n k A (n + 2 * k + e) T)
    (hk : 0 < k) (hs : 11 * slack k e ≤ k.sqrt) :
    ∃ r q L B z l J, CappedProfile k e r q L B z l J ∧ l ≤ min T (min A (n - k)) := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis hk
  obtain ⟨_, _, _, _, _, _, _, hp, hu, _⟩ :=
    StabCode.Work.capped_profile hm.isGeneratedBy hd hl hg ht hk hs
  exact ⟨_, _, _, _, _, _, _, hp, hu⟩

/-- The lower term squared is `63(k-t²) + (98-42w)t`
with `t = ⌊√k⌋` and `w = 0` or `1`. -/
theorem Relaxed.cap_lower (h : Relaxed n k A G T) (hk : 65536 ≤ k.sqrt) (hw : w ≤ 1)
    (hu : min T (min A (n - k)) ≤ 3 * k.sqrt + w) :
    3 * (n + 2 * k) + 23 * k.sqrt + (capDemand k w - 1).sqrt + 1 ≤ 3 * G + 320 := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis (by have := Nat.sqrt_le_self k; omega)
  have := h.payload_bound
  have := demand_lower (e := G - (n + 2 * k)) hm.isGeneratedBy hd hl
    (hg.trans (by omega)) (fun i => (ht i).trans hu) hw hk
  omega

/-- A sufficient price test to rule out all three resource
reductions, even if attempted one at a time. -/
theorem Relaxed.resource_floor (h : Relaxed n k A (n + 2 * k + e) T)
    (hk : 65536 ≤ k.sqrt) (hw : w ≤ 1)
    (he : 3 * e + 320 < 23 * k.sqrt + (capDemand k w - 1).sqrt + 1) :
    3 * k.sqrt + w < T ∧ 3 * k.sqrt + w < A ∧ 3 * k.sqrt + w < n - k := by
  by_cases hu : min T (min A (n - k)) ≤ 3 * k.sqrt + w
  · have := h.cap_lower hk hw hu
    omega
  omega

/-- It suffices to exhibit a simultaneous circuit and to
lower-bound any of the three resources in a relaxed circuit. -/
theorem minima_of_match {s : ℕ}
    (h : Direct (k + s) k s (k + s + 2 * k + e) s)
    (hl : ∀ {n A T : ℕ}, Relaxed n k A (n + 2 * k + e) T → s ≤ min T (min A (n - k))) :
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s := by
  have hm := iff_spare.mp h.work_bound
  have hs := hl (Direct.of_premium hm.1).relaxed
  obtain ⟨_, _, hd⟩ := depthAtPremium_spec hm.1
  have ht := hl hd.relaxed
  obtain ⟨_, _, _, hw, hb⟩ := wiresAtPremium_spec hm.1
  have hw' := hl hw.relaxed
  have := h.depth_le
  have := h.wires_le
  omega

/-- A matching direct circuit proves all three minima exactly.
Depth and wire minima are optimized separately over all lengths. -/
theorem exact_minima (h : Direct (k + (3 * k.sqrt + 1)) k (3 * k.sqrt + 1)
    (k + (3 * k.sqrt + 1) + 2 * k + e) (3 * k.sqrt + 1))
    (hk : 65536 ≤ k.sqrt)
    (he : 3 * e + 320 < 23 * k.sqrt + (capDemand k 0 - 1).sqrt + 1) :
    spare k e = 3 * k.sqrt + 1 ∧ depthAtPremium k e = 3 * k.sqrt + 1 ∧
      wiresAtPremium k e = 6 * k.sqrt + 2 := by
  rw [show 6 * k.sqrt + 2 = 2 * (3 * k.sqrt + 1) by omega]
  apply minima_of_match h
  intro n A T hh
  have := hh.resource_floor hk (by decide : 0 ≤ 1) he
  omega

end PauliReadout
