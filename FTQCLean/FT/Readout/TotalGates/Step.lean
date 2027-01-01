/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cap
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.ReducedStep

/-!
# Exact minima and a strict increase in the total gate count

The next peak cap has one fewer spare site in its reference
register. Its obstruction must therefore exclude a premium
one gate larger. One test certifies a step for both notions of
cost, even with a different length for every competitor.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

/-- The next floor price excludes even one extra interaction. -/
structure GateStep (k ρ e : ℕ) : Prop where
  room : 65536 + 5500 * (ρ + 1) ≤ k.sqrt
  strict : 3 * (e + 1) + 48 + 9 * (ρ + 1) + (ρ + 1) / 132 <
    23 * k.sqrt + (peakDemand k (ρ + 1)).sqrt

namespace GateStep

variable {k ρ n A G T s e w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- An integer test using only the size of the panel and the
two demands. -/
theorem reduced (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * (ρ + 1) ≤ k.sqrt)
    (hs : (peakDemand k ρ).sqrt + ReducedWindow.stepCost k.sqrt ρ ≤
      (peakDemand k (ρ + 1)).sqrt) :
    GateStep k ρ (reducedPrice k ρ) :=
  ⟨hk, ReducedWindow.step_test hρ (by omega) hs⟩

/-- A sufficient condition uniform in the position between squares. -/
theorem uniform (hρ : 1 ≤ ρ) (ht : 32768 ^ 3 * (ρ + 6) ^ 5 ≤ k.sqrt ^ 3)
    (hr : (ρ + 6) ^ 3 ≤ k.sqrt) : GateStep k ρ (reducedPrice k ρ) :=
  reduced hρ (ReducedWindow.step_room hρ ht) (ReducedWindow.root_step
    (ReducedWindow.step hρ ht hr))

variable (p : GateStep k ρ e) (hs : s = 3 * k.sqrt + 1 - ρ)
include p hs

theorem total_floor (h : Relaxed n k A G T) (hg : G ≤ 3 * k + s + e) :
    s ≤ min T (min A (n - k)) := by
  by_contra! hn
  have hk := p.room
  obtain ⟨he, hl⟩ := h.total_peak_square (ρ := ρ + 1) (e := e + 1)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 4200 ≤ 5500)) _).trans hk)
    (by omega) (by omega)
  have := ReducedWindow.floor_price (by omega) hk he hl
  exact (not_lt_of_ge this) p.strict

theorem premium_floor (h : Relaxed n k A (n + 2 * k + e) T) :
    s ≤ min T (min A (n - k)) := by
  by_contra! hn
  obtain ⟨he, hl⟩ := h.peak_square p.room (by omega)
  have := ReducedWindow.floor_price (by omega) p.room he hl
  have := p.strict
  omega

variable (h : Direct (k + s) k s (k + s + 2 * k + e) s)
include h

/-- A single circuit attains the weighted optima, whether the
competitors share its total budget or its premium. -/
theorem optimal (r : ResourceCost R w) :
    resourceAtGates k (3 * k + s + e) R = w * s ∧ resourceAtPremium k e R = w * s :=
  ⟨r.total_match (h.mono le_rfl le_rfl (by omega) le_rfl) (fun hd => p.total_floor hs hd le_rfl),
    r.exact_of_match h (fun hd => p.premium_floor hs hd)⟩

/-- At the corresponding total budget, one fewer unit of any
positive-weight cost is infeasible. The two optima compared
here can use different register lengths. -/
theorem gates (r : ResourceCost R w) (hw : 0 < w) :
    gatesAtCost k (w * s) R ≤ 3 * k + s + e ∧
      3 * k + s + e < gatesAtCost k (w * (s - 1)) R := by
  have hh := Direct.reduced (by omega) p.room (A := 3 * k.sqrt + 1 - (ρ + 1)) le_rfl
    (by omega)
  obtain ⟨_, _, _, hd, hl⟩ := r.cap_spec hw hh
  have he : 3 * k.sqrt + 1 - (ρ + 1) = s - 1 := by omega
  rw [he] at hd hl
  refine ⟨(r.cap_upper h).trans (by omega), ?_⟩
  by_contra! hn
  have := p.total_floor hs hd.relaxed hn
  have := p.room
  omega

end GateStep

end PauliReadout
