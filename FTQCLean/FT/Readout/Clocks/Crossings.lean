/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Letters
import Mathlib.Tactic.LinearCombination

/-!
# The ordering phase of a direct Pauli schedule

The difference from measuring the whole checks in serial order is
a quadratic sign on the controls. Its coefficient on each pair of
checks is the parity of their crossings at sites where the letters
anticommute. There is also one local phase per row, accounting for
the sign convention of the requested generator.
-/

open Finset GenPauli

namespace PauliReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d : ℕ}
  {M : Fin r → Pauli ι} {a : Fin r → ℕ}

/-- Single-row phase in units of `i`. -/
def rowPhase (P : Pauli ι) := P.phase - ∑ i, (letter P i).phase

/-- The selected checks' local phases. -/
def localPhase (M : Fin r → Pauli ι) (b : Fin r → F2) :=
  ∑ j, if b j = 1 then rowPhase (M j) else 0

private theorem phase_select (M : Fin r → Pauli ι) (b : Fin r → F2) :
    localPhase M b + ∑ j, ∑ i, (letter (select (M j) (b j)) i).phase =
      ∑ j, (select (M j) (b j)).phase := by
  rw [localPhase, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [select]
  split
  · exact sub_add_cancel _ _
  simp [letter]

private theorem triangular (f : Fin r → Fin r → F2) (hd : ∀ j, f j j = 0) :
    ∑ j, ∑ k, f j k = ∑ j, ∑ k, if j < k then f j k + f k j else 0 := by
  have h (j k : Fin r) : f j k =
      (if j < k then f j k else 0) + (if k < j then f j k else 0) := by
    rcases lt_trichotomy j k with hl | rfl | hl
    · simp [hl, hl.not_gt]
    · simp [hd]
    simp [hl, hl.not_gt]
  calc
    _ = ∑ j, ∑ k, ((if j < k then f j k else 0) + (if k < j then f j k else 0)) :=
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => h j k
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun j k => if k < j then f j k else 0), ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      split <;> simp

namespace Schedule

/-- A relative ordering sign. Row `j` is left of `k` in the
ideal product. A gate of `j` at an earlier tick is to the right
of that of `k` in the actual operator product. -/
def crossing (s : Schedule M a d) (j k : Fin r) : F2 :=
  ∑ i, if s.tick (j, i) < s.tick (k, i) then
    (M j).z i * (M k).x i + (M k).z i * (M j).x i else 0

/-- All pair signs vanish. This is a property of the clock, with
no quantification over input states or control words. -/
def Even (s : Schedule M a d) : Prop := ∀ j k, j < k → s.crossing j k = 0

/-- A diagonal graph of controlled signs acting before fanout. -/
def graph (s : Schedule M a d) (b : Fin r → F2) :=
  ∑ j, ∑ k, if j < k then s.crossing j k * b j * b k else 0

theorem Even.graph_zero {s : Schedule M a d} (h : s.Even) (b : Fin r → F2) :
    s.graph b = 0 := by
  refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
  split
  · simp [h j k (by assumption)]
  rfl

/-- Binary triangular part of the actual phase from row `j` to `k`. -/
def ordered (s : Schedule M a d) (b : Fin r → F2) (j k : Fin r) : F2 :=
  ∑ i, if s.tick (k, i) < s.tick (j, i) then
    (select (M j) (b j)).z i * (select (M k) (b k)).x i else 0

private theorem tied (s : Schedule M a d) (b : Fin r → F2) (e f : Fin r × ι)
    (hne : e ≠ f) (ht : s.tick e = s.tick f) :
    (letter (select (M e.1) (b e.1)) e.2).z ⬝ᵥ
      (letter (select (M f.1) (b f.1)) f.2).x = 0 := by
  rcases e with ⟨j, i⟩
  rcases f with ⟨k, l⟩
  rw [letter_dot]
  by_cases h : l = i
  · subst l
    have hj : j ≠ k := fun he => hne (Prod.ext he rfl)
    rcases s.no_tie hj ht with hu | hu
    · simp only [mem_support, not_or, not_not] at hu
      simp [selected_z, hu.2]
    simp only [mem_support, not_or, not_not] at hu
    simp [selected_x, hu.1]
  exact ite_eq_right h

/-- Phase calculation for a clock in reverse time order. -/
theorem run_phase (s : Schedule M a d) (b : Fin r → F2) :
    (s.run (copies a b)).phase = (∑ j, ∑ i, (letter (select (M j) (b j)) i).phase) +
      F2.toPhase (∑ j, ∑ k, s.ordered b j k) := by
  rw [run_copies, clock_phase _ _ (s.tied b), Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type, letter_dot]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp
  · intro l _ hne
    simp [hne]
  simp

private theorem interchange (s : Schedule M a d) (b : Fin r → F2) {j k : Fin r} (hj : j < k) :
    s.crossing j k * b j * b k + (s.ordered b j k + s.ordered b k j) =
      (select (M j) (b j)).z ⬝ᵥ (select (M k) (b k)).x := by
  rw [crossing, ordered, ordered, dotProduct, sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [selected_x, selected_z]
  rcases lt_trichotomy (s.tick (j, i)) (s.tick (k, i)) with hl | he | hl
  · simp only [hl, hl.not_gt, ↓reduceIte, zero_add]
    have h₂ := F2.add_self ((M k).z i * (M j).x i * b j * b k)
    linear_combination h₂
  · rcases s.no_tie hj.ne he with hu | hu
    · simp only [mem_support, not_or, not_not] at hu
      simp [he, hu.2]
    simp only [mem_support, not_or, not_not] at hu
    simp [he, hu.1]
  simp [hl, hl.not_gt]

theorem graph_add (s : Schedule M a d) (b : Fin r → F2) :
    s.graph b + (∑ j, ∑ k, s.ordered b j k) =
      ∑ j, ∑ k, if j < k then (select (M j) (b j)).z ⬝ᵥ (select (M k) (b k)).x else 0 := by
  rw [graph, triangular (s.ordered b) (by intro; simp [ordered]), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split
  · exact s.interchange b (by assumption)
  simp

/-- The entire adjustment, determined before the data arrive. -/
def adjust (s : Schedule M a d) (b : Fin r → F2) :=
  localPhase M b + F2.toPhase (s.graph b)

/-- **Exact branch identity for any proper clock.** One diagonal
phase per row and controlled signs on crossing pairs suffice.
For an even clock no pair operations are required. -/
theorem corrected (s : Schedule M a d) (b : Fin r → F2) :
    scalar (s.adjust b) * s.run (copies a b) = serial (fun j => select (M j) (b j)) := by
  rw [scalar_mul_eq]
  refine GenPauli.ext (s.run_coordinates b).1 (s.run_coordinates b).2 ?_
  change s.adjust b + (s.run (copies a b)).phase = _
  rw [adjust, run_phase, serial_phase, ← s.graph_add b, map_add, ← phase_select]
  abel

end Schedule

end PauliReadout
