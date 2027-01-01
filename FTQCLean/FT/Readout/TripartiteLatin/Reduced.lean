/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.FineStep
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.ReducedWindow

/-!
# Trading batches for board lines

Use the reduced price across the entire range of the peak
obstruction at positive savings. The readout has exactly the
same resource budgets as the construction with one batch
per unit saved. For sufficiently large payloads these are
the four individual minima at its new, lower gate budget.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k ρ n A T G : ℕ}

theorem Direct.reduced (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hn : k + (3 * k.sqrt + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + reducedPrice k ρ) (3 * k.sqrt + 1 - ρ) := by
  have h := Offset.choose hρ hk
  rw [← h.checks] at hn ⊢
  exact .of_latin_batches (h.design (Nat.sqrt_le' k) (by nlinarith only [Nat.lt_succ_sqrt' k]))
    hn ha

/-- Minimum premium at any length and any control budget. -/
theorem freeExcess_reduced (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    ReducedWindow k ρ (freeExcess k (3 * k.sqrt + 1 - ρ)) := by
  obtain ⟨he, _, _, hu⟩ :=
    (Direct.reduced hρ hk (A := 3 * k.sqrt + 1 - ρ) le_rfl (by omega)).free_price
  obtain ⟨hv, hl⟩ := hu.relaxed.peak_square hk (min_le_left _ _)
  rw [Nat.add_sub_cancel_left] at hv hl
  exact ⟨hρ, hk, hv, hl, he⟩

/-- Optimal gate count at a fixed physical length. -/
theorem deadlineGates_reduced (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ha : n - k ≤ A) (ht : min T (min A (n - k)) = 3 * k.sqrt + 1 - ρ) :
    ReducedWindow k ρ (deadlineGates n k A T - (n + 2 * k)) := by
  obtain ⟨hd, hu⟩ := deadlineGates_spec
    ((Direct.reduced hρ hk (by omega : k + (3 * k.sqrt + 1 - ρ) ≤ n) ha).mono
      le_rfl le_rfl le_rfl (by omega : 3 * k.sqrt + 1 - ρ ≤ T))
  obtain ⟨hv, hl⟩ := hd.relaxed.peak_square hk ht.le
  exact ⟨hρ, hk, hv, hl, by omega⟩

/-- Gap to a competitor constrained on just one resource,
including a relaxed circuit of any length. -/
theorem Relaxed.reduced_gap (h : Relaxed n k A G T)
    (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    n + 2 * k + reducedPrice k ρ ≤
      G + 20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 81 + 23 * ρ / 40 := by
  obtain ⟨hv, hl⟩ := h.peak_square hk ht
  have := ReducedWindow.comparison hρ hk (ReducedWindow.floor_price hρ hk hv hl)
  have := h.payload_bound
  omega

theorem reduced_exact_at (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * (ρ + 1) ≤ k.sqrt)
    (he : 3 * reducedPrice k ρ + 48 + 10 * (ρ + 1) <
      23 * k.sqrt + (peakDemand k (ρ + 1) - 1).sqrt + 1) :
    let e := reducedPrice k ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s :=
  exact_at_price (Direct.reduced hρ (by omega) le_rfl (by omega)) hk (by omega) he

/-- The same individual resource minima at the reduced price. -/
theorem reduced_exact (hρ : 1 ≤ ρ) (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt)
    (hr : 49 * (ρ + 2) ^ 3 ≤ k.sqrt) :
    let e := reducedPrice k ρ
    let s := 3 * k.sqrt + 1 - ρ
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s := by
  have hk := peak_size (FineWindow.room ht)
  have := Offset.improves hρ (by omega : 65536 + 5500 * ρ ≤ k.sqrt)
  have := FineWindow.step ht hr
  exact reduced_exact_at hρ hk (by omega)

end PauliReadout
