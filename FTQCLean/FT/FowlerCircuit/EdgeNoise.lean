/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The noise on the lines of a matching graph induced by faults of a circuit

A single fault of a syndrome-extraction circuit triggers at most two detection events, that is,
at most one *line* of the matching graph (Fowler `1206.0800`, p. 3). This file transports a noise
model along such an assignment `f : Fault → Option Line`. If the faults are local stochastic with
rates `q`, then the set of lines hit by at least one fault is local stochastic, and the rate of a
line is the sum of the rates of the faults assigned to it. Faults on different lines may exclude
one another (as the fifteen Pauli errors after one `CNOT` gate do); no independence of the lines is
needed.

## Main definitions

* `Fowler.hitLines f Φ`: the lines hit by the faults in `Φ`.
* `Fowler.lineWeight f w`: the distribution of the set of hit lines.

## Main results

* `Fowler.isLocalStochastic_lineWeight`: the lines are local stochastic with the summed rates.
* `Fowler.sum_filter_lineWeight`: probabilities of events on lines are probabilities on faults.
-/

open Finset

namespace Fowler

variable {Fault Line : Type*} [Fintype Fault] [DecidableEq Fault] [Fintype Line] [DecidableEq Line]

/-- The lines hit by at least one of the faults in `Φ`. -/
def hitLines (f : Fault → Option Line) (Φ : Finset Fault) : Finset Line :=
  univ.filter fun e => ∃ μ ∈ Φ, f μ = some e

omit [Fintype Fault] [DecidableEq Fault] in
theorem mem_hitLines {f : Fault → Option Line} {Φ : Finset Fault} {e : Line} :
    e ∈ hitLines f Φ ↔ ∃ μ ∈ Φ, f μ = some e := by
  simp [hitLines]

/-- The distribution of the set of hit lines when the faults have distribution `w`. -/
noncomputable def lineWeight (f : Fault → Option Line) (w : Finset Fault → ℝ)
    (E : Finset Line) : ℝ :=
  ∑ Φ with hitLines f Φ = E, w Φ

omit [DecidableEq Fault] in
/-- The probability of an event on the set of hit lines, computed on the faults. -/
theorem sum_filter_lineWeight (f : Fault → Option Line) (w : Finset Fault → ℝ)
    (A : Finset Line → Prop) [DecidablePred A] :
    ∑ E with A E, lineWeight f w E = ∑ Φ with A (hitLines f Φ), w Φ := by
  unfold lineWeight
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => A (hitLines f Φ))
    (t := univ.filter A) (g := hitLines f) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun E hE => sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp only [mem_filter, mem_univ, true_and] at hE ⊢
  exact ⟨fun h => ⟨h ▸ hE, h⟩, fun h => h.2⟩

/-- **The lines hit by local stochastic faults are local stochastic**: the rate of a line is the
sum of the rates of the faults that are assigned to it. -/
theorem isLocalStochastic_lineWeight {w : Finset Fault → ℝ} {q : Fault → ℝ}
    (h : IsLocalStochastic w q) (f : Fault → Option Line) :
    IsLocalStochastic (lineWeight f w) fun e => ∑ μ with f μ = some e, q μ where
  nonneg E := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := by
    have h1 := sum_filter_lineWeight f w fun _ => True
    simpa [h.sum_eq_one] using h1
  sum_superset_le S := by
    rw [sum_filter_lineWeight, Finset.prod_sum]
    calc ∑ Φ with S ⊆ hitLines f Φ, w Φ
        ≤ ∑ g ∈ S.pi fun e => univ.filter fun μ => f μ = some e,
            ∑ Φ with (S.attach.image fun e => g e.val e.property) ⊆ Φ, w Φ := by
          simp only [sum_filter]
          rw [sum_comm]
          refine sum_le_sum fun Φ _ => ?_
          have hnn : ∀ g ∈ S.pi fun e => univ.filter fun μ => f μ = some e,
              0 ≤ if (S.attach.image fun e => g e.val e.property) ⊆ Φ then w Φ else 0 :=
            fun g _ => by split_ifs; exacts [h.nonneg Φ, le_rfl]
          split_ifs with hS
          · choose g hgΦ hgf using fun e (he : e ∈ S) => mem_hitLines.1 (hS he)
            refine le_trans (le_of_eq ?_) (single_le_sum hnn (a := g) (mem_pi.2 fun e he => ?_))
            · rw [ite_eq_left]
              intro μ hμ
              obtain ⟨e, -, rfl⟩ := mem_image.1 hμ
              exact hgΦ _ _
            · simpa using hgf e he
          · exact sum_nonneg hnn
      _ ≤ _ := by
          refine sum_le_sum fun g hg => ?_
          have hg' := Finset.mem_pi.1 hg
          refine (h.sum_superset_le _).trans (le_of_eq ?_)
          rw [prod_image]
          intro a _ b _ hab
          have ha := (mem_filter.1 (hg' a.val a.property)).2
          have hb := (mem_filter.1 (hg' b.val b.property)).2
          rw [show g a.val a.property = g b.val b.property from hab, hb] at ha
          exact Subtype.ext (Option.some_injective _ ha).symm

end Fowler
