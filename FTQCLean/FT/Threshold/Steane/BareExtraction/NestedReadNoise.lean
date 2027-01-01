/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.NestedReadLaw
import FTQCLean.FT.Gadget.ThresholdTheorem
import FTQCLean.FT.Threshold.Reduction.ExRecCounting

/-! # Local-stochastic bound for the concrete 49-wire read

A logical report flip requires two different outer coordinates, each with two
distinct charged leaves. Substituting these actual disjoint seven-wire
regions into the pair enumerator bounds the probability under the original
joint label law. -/

open Finset ConcatThreshold Steane713.Ancilla
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.Extraction

namespace Steane713.Syndrome.BareRead.Nested

abbrev Site := Wire × Wire

def block (j : Wire) : Finset Site := univ.map (Function.Embedding.sectR j Wire)

private theorem in_block (s : Site) (j : Wire) : s ∈ block j ↔ s.1 = j := by
  rcases s with ⟨i,k⟩
  constructor
  · intro h
    obtain ⟨_,_,eq⟩ := mem_map.mp h
    exact (congrArg Prod.fst eq).symm
  · rintro rfl
    exact mem_map.mpr ⟨k,mem_univ _,rfl⟩

def witnesses : BadFamily Site := (exRecBad (univ : Finset Wire) 1).comp
  fun j => exRecBad (block j) 1

/-- Nonidentity labels must occur at charged leaves. Charging extra identity
locations is permitted, including when different histories share a path. -/
def Confined (v : Seed) (Φ : Finset Site) :=
  ∀ j k, v j k ≠ 1 → (j,k) ∈ Φ

private theorem block_weight {v : Seed} {Φ : Finset Site} (h : Confined v Φ) (j : Wire) :
    (whole (v j)).weight ≤ (Φ ∩ block j).card := by
  let e := Function.Embedding.sectR j Wire
  change (whole (v j)).support.card ≤ _
  rw [← card_map (f := e)]
  apply card_le_card
  intro p hp
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hp
  have nonid : v j k ≠ 1 := by
    intro eq
    simp [whole, signed, exponents, pauli, xz, GenPauli.mem_support, eq] at hk
  exact mem_inter.mpr ⟨h j k nonid, (in_block _ _).mpr rfl⟩

theorem flip_witness {v : Seed} {Φ : Finset Site} (h : Confined v Φ) (a : Axis)
    (wrong : reported (flips a v) ≠ 0) : ¬ witnesses.Avoiding Φ := by
  intro avoids
  let B := univ.filter fun j => ¬ (exRecBad (block j) 1).Avoiding Φ
  have outer := (BadFamily.avoiding_comp_iff _ _ _).mp avoids
  have size : B.card ≤ 1 := by
    have no : ¬ (2 ≤ B.card) := by
      intro bad
      exact (not_avoiding_exRecBad_iff univ 1 B).mpr (by simpa using bad) outer
    omega
  have clean (j : Wire) (hj : j ∉ B) : flips a v j = 0 := by
    have few : (Φ ∩ block j).card ≤ 1 := by
      by_contra! two
      exact hj (mem_filter.mpr ⟨mem_univ _, (not_avoiding_exRecBad_iff _ _ _).mpr two⟩)
    exact flip_of_one a (v j) 1 (by simpa using (block_weight h j).trans few)
  have wt := (hammingNorm_le_card_of_forall_notMem clean).trans size
  have exactBit := Hamming743.isSyndromeDecoder_decoder (flips a v) wt
  apply wrong
  simp [reported, WaitHistory.correctWord, report, exactBit, parity]

private theorem separated (i j : Wire) (ne : i ≠ j) (g : Finset Site)
    (hg : g ∈ exRecBad (block i) 1)
    (f : Finset Site) (hf : f ∈ exRecBad (block j) 1) : Disjoint g f := by
  apply disjoint_left.mpr
  intro s hs ht
  exact ne (((in_block s i).mp ((mem_powersetCard.mp hg).1 hs)).symm.trans
    ((in_block s j).mp ((mem_powersetCard.mp hf).1 ht)))

theorem four_le {v : Seed} {Φ : Finset Site} (h : Confined v Φ) (a : Axis)
    (wrong : reported (flips a v) ≠ 0) : 4 ≤ Φ.card := by
  obtain ⟨S,mem,sub⟩ := (BadFamily.not_avoiding_iff _ _).mp (flip_witness h a wrong)
  obtain ⟨T,outer,g,pairs,union⟩ := BadFamily.mem_comp.mp mem
  have size := (mem_powersetCard.mp outer).2
  have lower := ExRecCounting.fault_count Φ T g
    (fun i hi => (mem_powersetCard.mp (pairs i hi)).2)
    (fun i hi => (subset_biUnion_of_mem g hi).trans (union ▸ sub))
    (fun i hi j hj ne => separated i j ne _ (pairs i hi) _ (pairs j hj))
  simpa only [size] using lower

theorem enumerator {p : Site → ℝ} {q : ℝ} (hp : ∀ s, 0 ≤ p s) (bound : ∀ s, p s ≤ q) :
    witnesses.enumerator p ≤ 9261 * q ^ 4 := by
  have hq := (hp (0,0)).trans (bound _)
  have innerBound (j : Wire) : (exRecBad (block j) 1).enumerator p ≤ 21 * q ^ 2 := by
    exact enumerator_exRecBad_le (A := 7) _ (by simp [block, Wire]) (fun s _ => hp s)
      (fun s _ => bound s) hq
  have out := enumerator_exRecBad_le (A := 7) (t := 1) (univ : Finset Wire)
    (q := fun j => (exRecBad (block j) 1).enumerator p) (by simp [Wire])
    (fun j _ => BadFamily.enumerator_nonneg _ hp) (fun j _ => innerBound j) (by positivity)
  exact ((BadFamily.enumerator_comp_le _ _ hp separated).trans out).trans_eq (by
    rw [show Nat.choose 7 (1 + 1) = 21 from rfl]
    ring)

/-- The original seed probabilities, with local stochastic domination on their
physical paths. The displayed bit is wrong only on the measured witness event. -/
theorem flip_probability {I : Type*} [Fintype I] (a : Axis) (v : I → Seed)
    (path : I → Finset Site) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (inside : ∀ i, Confined (v i) (path i)) {p : Site → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (bound : ∀ s, p s ≤ q) :
    ∑ i with reported (flips a (v i)) ≠ 0, w i ≤ 9261 * q ^ 4 := by
  have h := (BadFamily.prob_not_avoiding_le law witnesses).trans (enumerator law.rate_nonneg bound)
  rw [sum_fiberwise_eq_sum_filter] at h
  apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)) h
  intro i hi
  simpa only [mem_filter, mem_univ, true_and] using
    And.intro (mem_univ (path i)) (flip_witness (inside i) a (mem_filter.mp hi).2)

end Steane713.Syndrome.BareRead.Nested
