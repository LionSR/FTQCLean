/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Unequal
import FTQCLean.FT.Readout.TripartiteLatin.Resources
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PanelStep

/-!
# Exact minima at unequal-panel prices

At a separated pair of caps, even spending one gate beyond
the panel's premium cannot shorten any one of the resources.
The next deadline raises the optimal premium by at least two.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k ρ n A G T e w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}
  (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * (ρ + 1) ≤ k.sqrt) (ht : 172000 ≤ k.sqrt)
  (hs : (peakDemand k ρ).sqrt + PanelStep.loss k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt)

include hρ hk ht hs

/-- Require just one resource to improve by one. -/
theorem Relaxed.panel_step (h : Relaxed n k A G T)
    (hu : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - (ρ + 1)) :
    n + 2 * k + panelPrice k ρ + 2 ≤ G := by
  obtain ⟨he, hl⟩ := h.peak_square hk hu
  have := ReducedWindow.floor_price (by omega) hk he hl
  have := PanelStep.test hρ (by omega) ht hs
  have := h.payload_bound
  omega

theorem freeExcess_panel_step :
    let s := 3 * k.sqrt + 1 - ρ
    freeExcess k s ≤ panelPrice k ρ ∧ panelPrice k ρ + 2 ≤ freeExcess k (s - 1) := by
  intro s
  have hu := (Direct.panel hρ (k := k) (by omega) (A := s) le_rfl (by omega)).free_price.1
  obtain ⟨_, _, hd⟩ := (Direct.panel (by omega) hk (A := 3 * k.sqrt + 1 - (ρ + 1))
    le_rfl (by omega)).free_price.2
  have := hd.relaxed.panel_step hρ hk ht hs (min_le_left _ _)
  refine ⟨hu, ?_⟩
  unfold s
  rw [Nat.sub_sub]
  omega

/-- A weighted sum, a single resource or a simultaneous cap.
The equality also holds with one extra gate. -/
theorem ResourceCost.panel_exact (r : ResourceCost R w) (hl : panelPrice k ρ ≤ e)
    (hu : e ≤ panelPrice k ρ + 1) : resourceAtPremium k e R = w * (3 * k.sqrt + 1 - ρ) := by
  have hd := Direct.panel hρ (k := k) (by omega) (A := 3 * k.sqrt + 1 - ρ) le_rfl (by omega)
  apply r.exact_of_match (hd.mono le_rfl le_rfl (Nat.add_le_add_left hl _) le_rfl)
  intro n A T h
  by_contra! hn
  have := h.panel_step hρ hk ht hs (by omega)
  omega

theorem panel_exact_at :
    let p := panelPrice k ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k p = s ∧ depthAtPremium k p = s ∧ wiresAtPremium k p = 2 * s := by
  apply minima_of_match (Direct.panel hρ (by omega) le_rfl (by omega))
  intro n A T h
  by_contra! hn
  have := h.panel_step hρ hk ht hs (by omega)
  omega

omit hk hs in
/-- A sufficient condition involving only the floor square root
and the desired saving. -/
theorem panel_exact (hp : 8192 ^ 7 * (ρ + 5) ^ 9 ≤ k.sqrt ^ 7)
    (hl : (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ 204 ^ 2 * k.sqrt) :
    let p := panelPrice k ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k p = s ∧ depthAtPremium k p = s ∧ wiresAtPremium k p = 2 * s :=
  panel_exact_at hρ (PanelStep.room hρ hl) ht (PanelStep.root_step (PanelStep.uniform hρ hp hl))

end PauliReadout
