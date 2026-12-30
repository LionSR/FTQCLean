/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Step
import FTQCLean.FT.Readout.TripartiteLatin.PanelStep

/-!
# Total work at the unequal-panel price

Charge the actual register used by each competitor. The same
thirty-second-root error holds for the absolute gate optimum
under a resource cap. Separation also certifies strict steps
in this optimum.
-/

open Filter Asymptotics StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

/-- Complete price at the minimum length used by the construction. -/
def panelGates (k ρ : ℕ) :=
  3 * k + (3 * k.sqrt + 1 - ρ) + panelPrice k ρ

variable {k ρ n A T G w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem Direct.panel_total (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    let s := 3 * k.sqrt + 1 - ρ
    Direct (k + s) k s (panelGates k ρ) s :=
  (Direct.panel hρ hk le_rfl (by omega)).mono le_rfl le_rfl
    (by unfold panelGates; omega) le_rfl

/-- Any length, even with free sign repairs. -/
theorem Relaxed.total_panel_gap (h : Relaxed n k A G T)
    (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hu : 172000 ≤ k.sqrt)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    panelGates k ρ ≤ G + 20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 77 + 23 * ρ / 40 := by
  have hl : 65536 + 4200 * ρ ≤ k.sqrt := by omega
  obtain ⟨he, hh⟩ := h.total_peak_square (e := G - (3 * k + (3 * k.sqrt + 1 - ρ))) hl ht
    (by omega)
  have := ReducedWindow.comparison hρ hk (ReducedWindow.floor_price hρ hk he hh)
  have := panelPrice_saving hρ hk hu
  unfold panelGates
  omega

/-- The full price at the next cap must exceed this one. -/
theorem GateStep.of_panel (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * (ρ + 1) ≤ k.sqrt)
    (ht : 172000 ≤ k.sqrt)
    (hs : (peakDemand k ρ).sqrt + PanelStep.loss k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt) :
    GateStep k ρ (panelPrice k ρ) :=
  ⟨hk, PanelStep.test hρ (by omega) ht hs⟩

theorem GateStep.panel_uniform (hρ : 1 ≤ ρ) (ht : 172000 ≤ k.sqrt)
    (hp : 8192 ^ 7 * (ρ + 5) ^ 9 ≤ k.sqrt ^ 7)
    (hl : (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ 204 ^ 2 * k.sqrt) :
    GateStep k ρ (panelPrice k ρ) :=
  .of_panel hρ (PanelStep.room hρ hl) ht (PanelStep.root_step (PanelStep.uniform hρ hp hl))

namespace ResourceCost

variable (r : ResourceCost R w)
include r

theorem panel_total (hρ : 1 ≤ ρ) (h : GateStep k ρ (panelPrice k ρ)) :
    resourceAtGates k (panelGates k ρ) R = w * (3 * k.sqrt + 1 - ρ) :=
  (h.optimal rfl (Direct.panel hρ (by have := h.room; omega) le_rfl (by omega)) r).1

variable (hw : 0 < w)
include hw

theorem panel_step (hρ : 1 ≤ ρ) (h : GateStep k ρ (panelPrice k ρ)) :
    let s := 3 * k.sqrt + 1 - ρ
    gatesAtCost k (w * s) R ≤ panelGates k ρ ∧
      panelGates k ρ < gatesAtCost k (w * (s - 1)) R :=
  h.gates rfl (Direct.panel hρ (by have := h.room; omega) le_rfl (by omega)) r hw

/-- A single interval for every qualifying cost. -/
theorem panel_bounds (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hu : 172000 ≤ k.sqrt) :
    let s := 3 * k.sqrt + 1 - ρ
    gatesAtCost k (w * s) R ≤ panelGates k ρ ∧ panelGates k ρ ≤
      gatesAtCost k (w * s) R +
        20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 77 + 23 * ρ / 40 := by
  have hd := Direct.panel_total hρ hk
  obtain ⟨_, _, _, hc, hl⟩ := r.cap_spec hw hd
  exact ⟨r.cap_upper hd, hc.relaxed.total_panel_gap hρ hk hu hl⟩

/-- The total gate gap to the optimum under a resource cap.
This applies to any of the three resources in isolation, their
maximum and every nonzero sum with nonnegative integer weights. -/
theorem panel_rate (hρ : 1 ≤ ρ) :
    (fun k => (panelGates k ρ : ℝ) - gatesAtCost k (w * (3 * k.sqrt + 1 - ρ)) R)
      =O[atTop] fun k => (k : ℝ) ^ (1 / 32 : ℝ) := by
  let f := fun k => capExcess k (3 * k.sqrt + 1 - ρ) R w
  have ht : ∀ᶠ k : ℕ in atTop, 65536 + 5500 * ρ ≤ k.sqrt :=
    (eventually_ge_atTop ((65536 + 5500 * ρ) ^ 2)).mono fun _ => Nat.le_sqrt'.mpr
  have hp : ∀ᶠ k in atTop, ReducedWindow k ρ (f k) ∧ f k ≤ panelPrice k ρ := by
    filter_upwards [ht] with k hk
    have := r.cap_upper (Direct.panel_total hρ hk)
    refine ⟨r.reduced_window hw hρ hk, ?_⟩
    unfold f capExcess
    unfold panelGates at this
    omega
  apply (panel_gap_rate hρ hp).congr' _ EventuallyEq.rfl
  filter_upwards [ht] with k hk
  have hh := (r.cap_price hw (ρ := ρ) (k := k) (by omega) (Direct.panel_total hρ hk)).1
  rw [hh, panelGates]
  simp only [f, Nat.cast_add]
  ring

/-- Switching from one resource to all three, or changing any
of the weights, costs at most thirty-second-root order in gates. -/
theorem cap_spread {Q : ℕ → ℕ → ℕ → ℕ} {u : ℕ} (p : ResourceCost Q u)
    (hu : 0 < u) (hρ : 1 ≤ ρ) :
    (fun k => (gatesAtCost k (w * (3 * k.sqrt + 1 - ρ)) R : ℝ) -
      gatesAtCost k (u * (3 * k.sqrt + 1 - ρ)) Q)
      =O[atTop] fun k => (k : ℝ) ^ (1 / 32 : ℝ) := by
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_left] using
    (p.panel_rate hu hρ).sub (r.panel_rate hw hρ)

end ResourceCost

end PauliReadout
