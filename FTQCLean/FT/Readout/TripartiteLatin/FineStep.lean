/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.FinePrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FineStep

/-!
# Exact readout resources with partial cyclic shifts

At the new budget the circuit simultaneously minimizes the
number of spare sites, controls, layers and total wires. For
the same lengths the optimal gate count increases strictly
when reducing the deadline by one. This remains true for the
optimal premium when the length and control budget may change.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k ρ n A : ℕ}

theorem fine_exact_at (h : Balanced k k.sqrt ρ) (hk : 65536 * (ρ + 1 + 1) ≤ k.sqrt)
    (he : 3 * finePrice k k.sqrt ρ + 48 + 10 * (ρ + 1) <
      23 * k.sqrt + (peakDemand k (ρ + 1) - 1).sqrt + 1) :
    let e := finePrice k k.sqrt ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s :=
  exact_at_price (Direct.fine h le_rfl (by omega)) (peak_size hk) (by omega) he

variable (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt) (hr : 49 * (ρ + 2) ^ 3 ≤ k.sqrt)
  (hq : ρ = 0 → 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt)

include ht hq in
private theorem here : Balanced k k.sqrt ρ :=
  Balanced.at_floor (by have := FineWindow.room ht; omega) hq

include ht hr hq

/-- The four resource minima are attained by one circuit. -/
theorem fine_exact :
    let e := finePrice k k.sqrt ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s :=
  fine_exact_at (here ht hq) (FineWindow.room ht) (FineWindow.step ht hr)

/-- Reducing just the deadline forces a higher minimum premium
even when both physical length and control count are free. -/
theorem freeExcess_fine_step :
    let s := 3 * k.sqrt + 1 - ρ
    freeExcess k s ≤ finePrice k k.sqrt ρ ∧ finePrice k k.sqrt ρ < freeExcess k (s - 1) := by
  intro s
  have hh := FineWindow.room ht
  have hl := (freeExcess_fine (Balanced.at_floor hh (by omega))).lower
  have := FineWindow.step ht hr
  exact ⟨(freeExcess_fine (here ht hq)).upper, by unfold s; rw [Nat.sub_sub]; omega⟩

/-- At a common fixed length this compares actual gate counts. -/
theorem deadlineGates_fine_step (hn : k + (3 * k.sqrt + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    let s := 3 * k.sqrt + 1 - ρ
    deadlineGates n k A s ≤ n + 2 * k + finePrice k k.sqrt ρ ∧
    n + 2 * k + finePrice k k.sqrt ρ < deadlineGates n k A (s - 1) := by
  intro s
  have hh := FineWindow.room ht
  obtain ⟨hd, _⟩ := deadlineGates_spec
    (Direct.fine (Balanced.at_floor hh (by omega)) (by omega : k + _ ≤ n) ha)
  have := hd.relaxed.peak_price (peak_size hh) (min_le_left _ _)
  have := FineWindow.step ht hr
  refine ⟨(deadlineGates_spec (Direct.fine (here ht hq) hn ha)).2, ?_⟩
  unfold s
  rw [Nat.sub_sub]
  omega

end PauliReadout
