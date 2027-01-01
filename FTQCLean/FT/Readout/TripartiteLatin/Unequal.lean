/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Reduced
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PanelRates

/-!
# Direct circuits with a thirty-second-root premium gap

The comparison allows an arbitrary length and width at each
payload. For the converse a single resource cap suffices.
The circuit simultaneously satisfies all three resource caps.
-/

open Asymptotics Filter StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k t ρ n A T G : ℕ}

theorem Direct.unequal (s : Balanced k t ρ) (hn : k + (3 * t + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + unequalPrice k t ρ) (3 * t + 1 - ρ) := by
  rw [← s.checks] at hn ⊢
  exact .of_latin_batches s.unequal hn ha

/-- The reduced board with an unequal panel when the demand
allows it. This budget is never larger than `reducedPrice`. -/
theorem Direct.panel (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hn : k + (3 * k.sqrt + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + panelPrice k ρ) (3 * k.sqrt + 1 - ρ) := by
  have h := Offset.choose hρ hk
  rw [← h.checks] at hn ⊢
  exact .of_latin_batches h.unequal hn ha

theorem Relaxed.panel_gap (h : Relaxed n k A G T)
    (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hu : 172000 ≤ k.sqrt)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    n + 2 * k + panelPrice k ρ ≤
      G + 20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 77 + 23 * ρ / 40 := by
  have := h.reduced_gap hρ hk ht
  have := panelPrice_saving hρ hk hu
  omega

/-- Tight cap in the first third of a square interval. -/
theorem Relaxed.unequal_gap (h : Relaxed n k A G T)
    (hk : 300000 ≤ k.sqrt) (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1) :
    n + 2 * k + unequalPrice k k.sqrt 0 ≤ G + 20 * k.sqrt.sqrt.sqrt.sqrt.sqrt + 73 := by
  have hu : 4096 ≤ (batchArea k k.sqrt 0).sqrt := by
    rw [FineWindow.area, Nat.le_sqrt']
    unfold peakDemand
    omega
  have hp := unequalPrice_saving (Nat.zero_le _) hu
  have hf := h.fine_gap (ρ := 0) (by simpa using (show 65536 ≤ k.sqrt by omega)) ht
  simp only [span, mul_zero, add_zero, tsub_zero, one_mul] at hp hf
  omega

/-- The gap to the minimum premium, allowing a new register
length and control count at each payload. -/
theorem freeExcess_panel_rate (hρ : 1 ≤ ρ) :
    (fun k => (panelPrice k ρ : ℝ) - freeExcess k (3 * k.sqrt + 1 - ρ)) =O[atTop]
      fun k => (k : ℝ) ^ (1 / 32 : ℝ) := by
  apply panel_gap_rate hρ
  filter_upwards [eventually_ge_atTop ((65536 + 5500 * ρ) ^ 2)] with k hk
  have ht := Nat.le_sqrt'.mpr hk
  exact ⟨freeExcess_reduced hρ ht,
    (Direct.panel hρ ht (A := 3 * k.sqrt + 1 - ρ) le_rfl (by omega)).free_price.1⟩

/-- Fixed physical lengths, with any one of the resource constraints binding. -/
theorem deadlineGates_panel_rate {n A T : ℕ → ℕ} (hρ : 1 ≤ ρ)
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧
      min (T k) (min (A k) (n k - k)) = 3 * k.sqrt + 1 - ρ) :
    (fun k => (panelPrice k ρ : ℝ) - (deadlineGates (n k) k (A k) (T k) - (n k + 2 * k) : ℕ))
      =O[atTop] fun k => (k : ℝ) ^ (1 / 32 : ℝ) := by
  apply panel_gap_rate hρ
  filter_upwards [h, eventually_ge_atTop ((65536 + 5500 * ρ) ^ 2)] with k ⟨ha, ht⟩ hk
  have hu := Nat.le_sqrt'.mpr hk
  have hd := Direct.panel hρ hu (by omega : k + (3 * k.sqrt + 1 - ρ) ≤ n k) ha
  have := (deadlineGates_spec (hd.mono le_rfl le_rfl le_rfl
    (by omega : 3 * k.sqrt + 1 - ρ ≤ T k))).2
  exact ⟨deadlineGates_reduced hρ hu ha ht, by omega⟩

end PauliReadout
