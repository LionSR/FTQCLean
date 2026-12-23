/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic

/-!
# The probability of an event of fault paths

The library writes the probability of an event `R` of a random fault path as the sum
`∑ Φ with R Φ, w Φ`, which refers to an instance that decides `R`. For the events of counting
arguments (`some path of links has half of its cost on faults`) different instances appear in
different steps. `eventProb w R` is the same sum with a fixed classical instance;
`sum_filter_eq_eventProb` translates.

## Main statements

* `eventProb_le_sum`: the union bound.
-/

open Finset

variable {Loc : Type*} [Fintype Loc]

open Classical in
/-- The probability of the event `R` for a random fault path with distribution `w`. -/
noncomputable def eventProb (w : Finset Loc → ℝ) (R : Finset Loc → Prop) : ℝ :=
  ∑ Φ with R Φ, w Φ

theorem sum_filter_eq_eventProb (w : Finset Loc → ℝ) (R : Finset Loc → Prop) [DecidablePred R] :
    ∑ Φ with R Φ, w Φ = eventProb w R := by
  unfold eventProb
  congr!

theorem eventProb_nonneg {w : Finset Loc → ℝ} (hw : ∀ Φ, 0 ≤ w Φ) (R : Finset Loc → Prop) :
    0 ≤ eventProb w R :=
  sum_nonneg fun Φ _ => hw Φ

theorem eventProb_mono {w : Finset Loc → ℝ} (hw : ∀ Φ, 0 ≤ w Φ) {R R' : Finset Loc → Prop}
    (h : ∀ Φ, R Φ → R' Φ) : eventProb w R ≤ eventProb w R' := by
  classical
  exact sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ => h Φ)
    fun Φ _ _ => hw Φ

theorem eventProb_eq_zero {w : Finset Loc → ℝ} {R : Finset Loc → Prop} (h : ∀ Φ, ¬ R Φ) :
    eventProb w R = 0 := by
  classical
  unfold eventProb
  rw [filter_false_of_mem fun Φ _ => h Φ, sum_empty]

/-- **Union bound** over finitely many events with bounded probabilities. -/
theorem eventProb_le_sum {κ : Type*} {w : Finset Loc → ℝ} (hw : ∀ Φ, 0 ≤ w Φ) (I : Finset κ)
    (Q : κ → Finset Loc → Prop) {R : Finset Loc → Prop} (hR : ∀ Φ, R Φ → ∃ i ∈ I, Q i Φ)
    {b : κ → ℝ} (hb : ∀ i ∈ I, eventProb w (Q i) ≤ b i) :
    eventProb w R ≤ ∑ i ∈ I, b i := by
  classical
  refine le_trans ?_ (sum_le_sum hb)
  unfold eventProb
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun Φ _ => ?_
  have h0 : ∀ i ∈ I, 0 ≤ if Q i Φ then w Φ else 0 := fun i _ => by split_ifs <;> simp [hw Φ]
  split_ifs with h
  · obtain ⟨i, hi, hQ⟩ := hR Φ h
    refine le_trans ?_ (single_le_sum h0 hi)
    simp [hQ]
  · exact sum_nonneg h0
