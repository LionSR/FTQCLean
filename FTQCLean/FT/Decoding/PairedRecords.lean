/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.GadgetRecords
import FTQCLean.FT.Counting.Peierls.ClusterExpansion

/-!
# Two histories of the same physical measurement record

A ket and a bra may see different fault sets while sharing one measurement
record and hence one decoder output. Compare their costs on any isolated
part of a common graph. The graph may contain extra edges and extra active
sites from another decoder.

If either side differs logically from the chosen correction, *the two sides
together* cost at least the distance on one connected component. This form
keeps the full exponent in an amplitude estimate.
-/

open Finset SimpleGraph

namespace GadgetRecords

noncomputable section

variable {I K O Q D Ω V : Type} [Fintype K] [Fintype O] [Fintype Q] [DecidableEq Ω]
  {P : DistProblem K O Q} {A : I → Type} (R : GadgetRecords P A D Ω)
  [Fintype I] [Fintype V]

/-- Attainability on a specified fault set. -/
def Compatible (F : Finset Ω) (z : D → F2) : Prop :=
  ∃ x, R.Fits x F ∧ R.record x = z

/-- Disagreement with the *fixed* minimum-cost decoder for this record. -/
def Mismatch (F : Finset Ω) (z : D → F2) : Prop :=
  ∃ x, R.Fits x F ∧ ∃ h : R.record x = z, R.label x ≠ R.label (R.decode z ⟨x, h⟩)

theorem Mismatch.failure {R : GadgetRecords P A D Ω} {F : Finset Ω} {z : D → F2}
    (h : R.Mismatch F z) : R.Failure F := by
  obtain ⟨x,hx,hz,hne⟩ := h
  obtain ⟨hy,hm⟩ := R.decode_spec z ⟨x,hz⟩
  exact ⟨x,_,hx,hm,hz.trans hy.symm,hne⟩

/-- Put gadget indices into a common graph. -/
def exposed (e : I ≃ V) (F : Finset Ω) : Finset V :=
  univ.filter fun v => (R.bank (e.symm v) ∩ F).Nonempty

/-- The support of the decoder's explanation, in the common graph.
This is a function of the public record alone. -/
def selected (e : I ≃ V) (z : D → F2) : Finset V := by
  classical
  exact if h : ∃ x, R.record x = z then
    univ.filter fun v => (R.faults (e.symm v) (R.decode z h (e.symm v))).Nonempty
  else ∅

/-- The number of physical charges in a set of vertices. -/
def load (e : I ≃ V) (F : Finset Ω) (C : Finset V) : ℕ :=
  ∑ v ∈ C, #(R.bank (e.symm v) ∩ F)

variable {e : I ≃ V} {G : SimpleGraph V} {F F' : Finset Ω} {C S : Finset V}
  {z : D → F2} {x y : ∀ i, A i}

private theorem dark (hx : R.Fits x F) (he : R.exposed e F ⊆ S)
    (hz : ∃ y, R.record y = z) (hs : R.selected e z ⊆ S) {i : I} (hi : e i ∉ S) :
    R.faults i (x i) = ∅ ∧ R.faults i (R.decode z hz i) = ∅ := by
  classical
  constructor
  · apply not_nonempty_iff_eq_empty.mp
    rintro ⟨l,hl⟩
    exact hi (he (mem_filter.mpr ⟨mem_univ _, by
      rw [Equiv.symm_apply_apply]
      exact ⟨l,mem_inter.mpr ⟨R.inside i _ hl, hx i hl⟩⟩⟩))
  · apply not_nonempty_iff_eq_empty.mp
    intro h
    rw [selected, dite_eq_left hz] at hs
    exact hi (hs (mem_filter.mpr ⟨mem_univ _, by rw [Equiv.symm_apply_apply]; exact h⟩))

omit [Fintype I] [Fintype V] in
theorem actual_cost (hx : R.Fits x F) (e : I ≃ V) (C : Finset V) :
    ∑ i ∈ C.map e.symm.toEmbedding, #(R.faults i (x i)) ≤ R.load e F C := by
  rw [sum_map]
  exact sum_le_sum fun v _ => card_le_card (subset_inter (R.inside _ _) (hx _))

variable [Fintype D] {M : Matrix D I F2}

private theorem isolated (hm : R.Local M)
    (hg : ∀ ⦃i j⦄, (links M).Adj i j → G.Adj (e i) (e j))
    (hx : R.Fits x F) (hxz : R.record x = z) (he : R.exposed e F ⊆ S)
    (hs : R.selected e z ⊆ S) (hc : G.IsComponentUnion S C) (hz : ∃ y, R.record y = z) :
    ∑ i ∈ C.map e.symm.toEmbedding,
      (R.detect i (x i) + R.detect i (R.decode z hz i)) = 0 := by
  apply R.detector_sum_zero hm (hxz.trans (R.decode_spec z hz).1.symm)
  intro i hi j hj hij
  rw [mem_map_equiv] at hi hj
  exact R.dark hx he hz hs (fun h => hj (hc.2 hi h (hg hij)))

/-- Splice *either* side into the chosen explanation, on any isolated
union of components. No information about the other side is needed. -/
theorem decoder_cost (hm : R.Local M)
    (hg : ∀ ⦃i j⦄, (links M).Adj i j → G.Adj (e i) (e j))
    (h : R.Compatible F z) (he : R.exposed e F ⊆ S)
    (hs : R.selected e z ⊆ S) (hc : G.IsComponentUnion S C) (hz : ∃ y, R.record y = z) :
    ∑ i ∈ C.map e.symm.toEmbedding, #(R.faults i (R.decode z hz i)) ≤ R.load e F C := by
  obtain ⟨x,hx,hxz⟩ := h
  exact (R.minimum_on (R.decode_spec z hz).2 x _
    (R.isolated hm hg hx hxz he hs hc hz)).trans (R.actual_cost hx e C)

/-- The number of vertices used by the decoder is at most the number
of true physical faults, locally on each union of active components. -/
theorem selected_le [DecidableEq V] (hm : R.Local M)
    (hg : ∀ ⦃i j⦄, (links M).Adj i j → G.Adj (e i) (e j))
    (h : R.Compatible F z) (he : R.exposed e F ⊆ S)
    (hs : R.selected e z ⊆ S) (hc : G.IsComponentUnion S C) :
    #(C ∩ R.selected e z) ≤ R.load e F C := by
  classical
  have hz : ∃ y, R.record y = z := by obtain ⟨x,_,hx⟩ := h; exact ⟨x,hx⟩
  refine le_trans ?_ (R.decoder_cost hm hg h he hs hc hz)
  rw [sum_map, ← filter_mem_eq_inter, card_filter]
  refine sum_le_sum fun v _ => ?_
  split
  · next hv =>
      rw [selected, dite_eq_left hz] at hv
      exact (mem_filter.mp hv).2.card_pos
  · exact Nat.zero_le _

/-- **Full paired distance.** The actual history charged to `F` need
not be minimum. To pay for its correction one can use a different
history, charged to `F'`, provided the physical records agree. -/
theorem paired_distance [DecidableEq V] (hm : R.Local M)
    (hg : ∀ ⦃i j⦄, (links M).Adj i j → G.Adj (e i) (e j))
    {d : ℕ} (hd : P.DistGE d)
    (h : R.Mismatch F z) (h' : R.Compatible F' z)
    (he : R.exposed e F ⊆ S) (he' : R.exposed e F' ⊆ S)
    (hs : R.selected e z ⊆ S) :
    ∃ C ∈ G.componentsIn S, d ≤ R.load e F C + R.load e F' C := by
  classical
  obtain ⟨x,hx,hxz,hl⟩ := h
  let y := R.decode z ⟨x,hxz⟩
  let b (i : I) := R.logical i (x i) + R.logical i (y i)
  have hb : ∑ v ∈ S, b (e.symm v) ≠ 0 := by
    have hout (v : V) (_ : v ∈ univ) (hv : v ∉ S) : b (e.symm v) = 0 := by
      obtain ⟨h1,h2⟩ := R.dark hx he ⟨x,hxz⟩ hs (i := e.symm v) (by simpa using hv)
      exact R.logical_clean _ _ _ h1 h2
    rw [sum_subset (subset_univ S) hout, Equiv.sum_comp e.symm b]
    unfold b
    rw [sum_add_distrib, Ne, F2.vec_add_eq_zero_iff]
    exact hl
  obtain ⟨C, hCS, hC, hiso, hbC⟩ := G.exists_isolated_connected_sum_ne_zero S
    (fun v => b (e.symm v)) hb
  have hc : G.IsComponentUnion S C := ⟨hCS, fun i j hi hj hij => by
    by_contra hj'
    exact hiso i hi j (mem_sdiff.mpr ⟨hj,hj'⟩) hij⟩
  refine ⟨C, mem_componentsIn.mpr ⟨hC,hc⟩, ?_⟩
  have haC := R.isolated hm hg hx hxz he hs hc ⟨x,hxz⟩
  refine (R.distance_on hd x y _ haC (by rw [sum_map]; exact hbC)).trans ?_
  refine (sum_le_sum fun i _ => card_union_le _ _).trans ?_
  rw [sum_add_distrib]
  exact Nat.add_le_add (R.actual_cost hx e C) (R.decoder_cost hm hg h' he' hs hc ⟨x,hxz⟩)

end

end GadgetRecords
