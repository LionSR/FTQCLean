/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Noise

/-! # Distinct-column witnesses when lower preparation is clean

There are 129 outer locations per inner coordinate, shared pair gates
included. Arbitrarily many outer faults at one coordinate remain correctable.
The count sums over pairs of distinct columns in the original joint law. -/

open Finset ConcatThreshold Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

def columnAt : Address → Option Wire
  | .lower .. => none
  | .encoder _ s => some (innerWire s)
  | .check _ i | .last _ _ i => some i

def region (i : Wire) : Finset Address := univ.filter fun l => columnAt l = some i

set_option maxRecDepth 100000 in
theorem region_count : ∀ i : Wire, (region i).card = 129 := by decide +kernel

def pairs : BadFamily Address :=
  (exRecBad (univ : Finset Wire) 1).comp fun i => exRecBad (region i) 0

def LowerClean (h : History) := ∀ b j, (h.lower b j).path = ∅

theorem pair_witness (h : History) (a : Axis) {Φ : Finset Address} (ins : Confined h Φ)
    (clean : LowerClean h) (bad : OuterBad h a) : ¬ pairs.Avoiding Φ := by
  intro avoids
  let B := univ.filter fun i => ¬ (exRecBad (region i) 0).Avoiding Φ
  have sub : affected h Φ ⊆ B := by
    intro i hi
    obtain ⟨l,hl,hi⟩ := mem_biUnion.mp hi
    have col : columnAt l = some i := by
      cases l with
      | lower b j u =>
        simp [columns,inputFrames,empty_seed (clean b j),clean_frame,GenPauli.mem_support] at hi
      | encoder b u => simpa [columns,columnAt,eq_comm] using hi
      | check j k => simpa [columns,columnAt,eq_comm] using hi
      | last b j k => simpa [columns,columnAt,eq_comm] using hi
    change i ∈ univ.filter (fun j => ¬ (exRecBad (region j) 0).Avoiding Φ)
    rw [mem_filter]
    refine ⟨mem_univ _,(not_avoiding_exRecBad_iff (region i) 0 Φ).mpr ?_⟩
    exact card_pos.mpr ⟨l,mem_inter.mpr ⟨hl,mem_filter.mpr ⟨mem_univ _,col⟩⟩⟩
  have two := (bad_needs_two h a ins bad).trans (card_le_card sub)
  exact (not_avoiding_exRecBad_iff univ 1 B).mpr (by simpa using two)
    ((BadFamily.avoiding_comp_iff _ _ _).mp avoids)

private theorem disjoint_sites (i j : Wire) (ne : i ≠ j) (s : Finset Address)
    (hs : s ∈ exRecBad (region i) 0) (t : Finset Address) (ht : t ∈ exRecBad (region j) 0) :
    Disjoint s t := by
  apply disjoint_left.mpr
  intro l h k
  have eq := (mem_filter.mp ((mem_powersetCard.mp hs).1 h)).2
  have eq' := (mem_filter.mp ((mem_powersetCard.mp ht).1 k)).2
  exact ne (Option.some.inj (eq.symm.trans eq'))

theorem pair_enumerator {p : Address → ℝ} {q : ℝ} (pos : ∀ l, 0 ≤ p l) (le : ∀ l, p l ≤ q) :
    pairs.enumerator p ≤ 349461*q^2 := by
  have hq := (pos (.check 0 0)).trans (le _)
  have inner (i : Wire) : (exRecBad (region i) 0).enumerator p ≤ 129*q := by
    simpa using enumerator_exRecBad_le (A := 129) (t := 0) (region i) (region_count i).le
      (fun s _ => pos s) (fun s _ => le s) hq
  have outer := enumerator_exRecBad_le (A := 7) (t := 1) (univ : Finset Wire)
    (q := fun i => (exRecBad (region i) 0).enumerator p) (by simp [Wire])
    (fun i _ => BadFamily.enumerator_nonneg _ pos) (fun i _ => inner i) (by positivity)
  exact ((BadFamily.enumerator_comp_le _ _ pos disjoint_sites).trans outer).trans_eq (by
    rw [show Nat.choose 7 (1+1) = 21 from rfl]
    ring)

open Classical in
theorem clean_lower_bound {I : Type*} [Fintype I] (h : I → History) (a : Axis)
    (path : I → Finset Address) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ins : ∀ i, Confined (h i) (path i)) {p : Address → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (le : ∀ s, p s ≤ q) :
    ∑ i with LowerClean (h i) ∧ OuterBad (h i) a, w i ≤ 349461*q^2 := by
  have bound := (BadFamily.prob_not_avoiding_le law pairs).trans
    (pair_enumerator law.rate_nonneg le)
  rw [sum_fiberwise_eq_sum_filter] at bound
  apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)) bound
  intro i hi
  obtain ⟨hc,hb⟩ := (mem_filter.mp hi).2
  simpa only [mem_filter,mem_univ,true_and] using
    And.intro (mem_univ (path i)) (pair_witness _ _ (ins i) hc hb)

end Steane713.Ancilla.Preparation.Outer
