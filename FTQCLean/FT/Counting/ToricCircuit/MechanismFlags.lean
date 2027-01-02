/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Threshold
import FTQCLean.FT.Counting.Peierls

/-!
# Minimum explanation with a partial list of flagged mechanisms

A flag identifies a possible footprint, without revealing its Pauli labels.
The decoder minimizes the number of additional footprints needed to explain
the observed record. A logical failure requires a connected component
with at least half of its unflagged mechanisms actually present. This is
the heralded-erasure Peierls argument of `Peierls` applied to the mechanism
graph of the physical circuit.

The flags need only cover the flagged errors. False positives are allowed
and count toward the flag rate. Missed flags can be charged as unflagged
mechanisms. Only a joint local stochastic bound is required.
-/

open Finset

namespace Toric.Extraction.Mechanism.Flagged

variable {L T : ℕ} {X : Type*} [DecidableEq X]

/-- Minimum cost counts only unflagged footprints. -/
theorem exists_minimum (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (E : Finset X) {rs : List (Anc L → F2)}
    (h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs) :
    ∃ (B : FaultAssignment L T) (MB : Finset X), Explains fp B MB ∧
      records hL (assignedRounds B) 1 = rs ∧
      ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
        records hL (assignedRounds F) 1 = rs → (MB \ E).card ≤ (M \ E).card := by
  classical
  let P (n : ℕ) := ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
    records hL (assignedRounds F) 1 = rs ∧ (M \ E).card = n
  have hex : ∃ n, P n := by
    obtain ⟨F, M, hF, hr⟩ := h
    exact ⟨_, F, M, hF, hr, rfl⟩
  obtain ⟨B, MB, hB, hr, hc⟩ := Nat.find_spec hex
  exact ⟨B, MB, hB, hr, fun F M hF hrF => hc ▸ Nat.find_min' hex ⟨F, M, hF, hrF, rfl⟩⟩

/-- The input consists of the flagged mechanisms and the ordinary record.
No knowledge of the unflagged faults is used. -/
noncomputable def estimate (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (E : Finset X) (rs : List (Anc L → F2)) : FaultAssignment L T := by
  classical
  exact if h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs then
    (exists_minimum hL fp E h).choose else emptyAssignment L T

theorem estimate_spec (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A : FaultAssignment L T) (MA E : Finset X) (hA : Explains fp A MA) :
    let B := estimate hL fp E (records hL (assignedRounds A) 1)
    ∃ MB, Explains fp B MB ∧ records hL (assignedRounds B) 1 = records hL (assignedRounds A) 1 ∧
      ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
        records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 →
        (MB \ E).card ≤ (M \ E).card := by
  classical
  have h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 := ⟨A, MA, hA, rfl⟩
  dsimp only
  rw [estimate, dite_eq_left h]
  exact (exists_minimum hL fp E h).choose_spec

private theorem half {K E P B : Finset X} (sub : K ⊆ E ∪ P ∪ B)
    (cost : (B \ E).card ≤ (((B \ K) ∪ ((E ∪ P) ∩ K)) \ E).card) :
    K.card ≤ (K ∩ E).card + 2 * ((K \ E) ∩ P).card := by
  let V := K \ E
  have eq : ((B \ K) ∪ ((E ∪ P) ∩ K)) \ E = ((B \ E) \ V) ∪ (V ∩ P) := by
    ext i
    simp only [V, mem_sdiff, mem_inter, mem_union]
    tauto
  rw [eq] at cost
  have h₁ := cost.trans (card_union_le _ _)
  have h₂ := card_sdiff_add_card_inter (B \ E) V
  have h₃ : V ⊆ (V ∩ P) ∪ ((B \ E) ∩ V) := by
    intro i hi
    obtain ⟨hk, he⟩ := mem_sdiff.mp hi
    rcases mem_union.mp (sub hk) with h | hb
    · exact mem_union_left _ (mem_inter.mpr ⟨hi, (mem_union.mp h).resolve_left he⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hb, he⟩, hi⟩)
  have h₄ := (card_le_card h₃).trans (card_union_le _ _)
  have h₅ := card_sdiff_add_card_inter K E
  unfold V at *
  omega

/-- **A flagged mechanism witness.** Any failure produces a connected set
explaining an undetected logical history. Among its unflagged elements at
least half are actual faults. -/
theorem exists_witness (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A : FaultAssignment L T) (E P : Finset X) (ha : Explains fp A (E ∪ P))
    (bad : CircuitLogicalFailure hL A (estimate hL fp E (records hL (assignedRounds A) 1))) :
    ∃ K : Finset X, (graph (detectorOverlap hL T) fp).IsConnectedFinset K ∧
      K.card ≤ (K ∩ E).card + 2 * ((K \ E) ∩ P).card ∧
      ∃ F, Explains fp F K ∧
        records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 ∧
        CircuitLogicalFailure hL F (emptyAssignment L T) := by
  obtain ⟨MB, hB, fit, minimum⟩ := estimate_spec hL fp A _ E ha
  obtain ⟨K, hK, conn, ⟨B', hB', hr⟩, silent⟩ :=
    exists_switch_witness hL fp A _ (E ∪ P) MB ha hB fit.symm bad
  exact ⟨K, conn, half hK (minimum B' _ hB' (hr.trans fit)), silent⟩

variable [Fintype X] {Ω : Type*} [Fintype Ω]

/-- Failure of the estimate computed from flags and the physical record. -/
noncomputable def failureMass (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A : Ω → FaultAssignment L T) (flags : Ω → Finset X) (w : Ω → ℝ) : ℝ := by
  classical
  exact ∑ ω with CircuitLogicalFailure hL (A ω)
    (estimate hL fp (flags ω) (records hL (assignedRounds (A ω)) 1)), w ω

/-- **Flagged mechanism Peierls bound.** The flag rate enters linearly
and the residual fault rate under a square root. We retain the factor
`1 / d` from counting each component at all its possible roots. -/
theorem failureMass_le (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A : Ω → FaultAssignment L T) (M : Ω → Finset (Bool × X)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Explains fp (A ω) (erasureSet (M ω) ∪ pauliSet (M ω)))
    {pE pP : ℝ} (he : 0 ≤ pE) (hp : 0 ≤ pP) (hp' : pP ≤ 1)
    (noise : IsLocalStochastic (fiberWeight M w) (erasurePauliRate pE pP))
    {d Δ : ℕ} (hd : 1 ≤ d) (dist : ∀ F K, Explains fp F K →
      records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 →
      CircuitLogicalFailure hL F (emptyAssignment L T) → d ≤ K.card)
    (hΔ : ∀ x, ((graph (detectorOverlap hL T) fp).neighborFinset x).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hr : Real.exp 1 * Δ * (pE + 2 * Real.sqrt pP) < 1) :
    failureMass hL fp A (fun ω => erasureSet (M ω)) w ≤
      (Fintype.card X : ℝ) / d / (Real.exp 1 * Δ) *
        (Real.exp 1 * Δ * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * Δ * (pE + 2 * Real.sqrt pP)) := by
  classical
  let G := graph (detectorOverlap hL T) fp
  let bad (Φ : Finset (Bool × X)) := ∃ K ∈ G.connectedClustersGE d,
    K.card ≤ (K ∩ erasureSet Φ).card + 2 * ((K \ erasureSet Φ) ∩ pauliSet Φ).card
  calc
    _ ≤ ∑ ω with bad (M ω), w ω := by
      unfold failureMass
      refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
      intro ω hω
      obtain ⟨K, conn, hh, F, hF, silent, logical⟩ := exists_witness hL fp _ _ _
        (hexp ω) (mem_filter.mp hω).2
      exact mem_filter.mpr ⟨mem_univ _, K, SimpleGraph.mem_connectedClustersGE.mpr
        ⟨dist F K hF silent logical, conn⟩, hh⟩
    _ = ∑ Φ with bad Φ, fiberWeight M w Φ := by
      unfold fiberWeight
      rw [sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := BadFamily.prob_exists_erasureHalfFaulty_le noise (G.connectedClustersGE d)
      he hp hp' (by positivity) (by positivity) hr
      (fun _ h => G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd h)
      (fun _ h => (SimpleGraph.mem_connectedClustersGE.mp h).1)

end Toric.Extraction.Mechanism.Flagged
