/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ToricPercolation
import FTQCLean.FT.Counting.Toric.VoteRecord

/-!
# Lifting a winding path into an erased spacetime block

For a block of noisy times, retain every spatial edge with at least
one erased occurrence in the block and with every readout at both its
endpoints erased throughout the block. A winding cycle in the retained
plane lifts to an erased fault pattern with identically zero record.
The time chosen for each data error can be different.
-/

open Finset LabelledCycles Toric.Percolation

namespace Toric.Spacetime.Erased

variable {L T B j : ℕ}

abbrev Column (L : ℕ) := Edge L ⊕ Site L

def loc (t : Fin T) : Column L → Location L T
  | .inl e => .inl (t,e)
  | .inr v => .inr (t,v)

theorem loc_inj {x y : Column L} {t u : Fin T} (h : loc t x = loc u y) : t = u ∧ x = y := by
  cases x <;> cases y <;> simp_all [loc]

/-- The physical locations in one column during the block. -/
def column (T B j : ℕ) (x : Column L) : Finset (Location L T) :=
  (Vote.times T B j).image fun t => loc t x

open Classical in
/-- Obstructions stated in terms of surviving (unerased) bits. A data
edge needs all its bits to survive, a check needs only one. -/
noncomputable def witnesses (T B j : ℕ) : Column L → Finset (Finset (Location L T))
  | .inl e => {column T B j (.inl e)}
  | .inr v => (column T B j (.inr v)).image fun i => {i}

open Classical in
noncomputable def blocked (B j : ℕ) (F : Finset (Location L T)) :=
  univ.filter fun x => ∃ C ∈ witnesses T B j x, C ⊆ F

def causes (e : Edge L) : Finset (Column L) :=
  {.inl e, .inr (edgeEnds e).1, .inr (edgeEnds e).2}

noncomputable def missing (B j : ℕ) (F : Finset (Location L T)) : Finset (Edge L) :=
  univ.filter fun e => ∃ x ∈ causes e, x ∈ blocked B j F

/-- The retained plane in block `j` of length `B`, given the erasures `E`. -/
noncomputable def plane (B j : ℕ) (E : Finset (Location L T)) := (missing B j Eᶜ)ᶜ

private theorem available {E : Finset (Location L T)} {e : Edge L} (he : e ∈ plane B j E)
    {x : Column L} (hx : x ∈ causes e) : x ∉ blocked B j Eᶜ := by
  intro hb
  exact mem_compl.mp he (mem_filter.mpr ⟨mem_univ _,x,hx,hb⟩)

theorem data_mem {E : Finset (Location L T)} {e : Edge L} (he : e ∈ plane B j E) :
    ∃ t ∈ Vote.times T B j, Sum.inl (t,e) ∈ E := by
  classical
  by_contra! hn
  apply available he (show Sum.inl e ∈ causes e by simp [causes])
  refine mem_filter.mpr ⟨mem_univ _,_,mem_singleton_self _,?_⟩
  intro i hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
  exact mem_compl.mpr (hn t ht)

theorem readout_mem {E : Finset (Location L T)} {e : Edge L} (he : e ∈ plane B j E)
    {v : Site L} (hv : Incident edgeEnds e v) {t : Fin T} (ht : t ∈ Vote.times T B j) :
    Sum.inr (t,v) ∈ E := by
  classical
  by_contra hn
  have h : Sum.inr v ∈ causes e := by
    rcases hv with h | h <;> subst v <;> simp [causes]
  apply available he h
  exact mem_filter.mpr ⟨mem_univ _,{Sum.inr (t,v)},mem_image.mpr
    ⟨Sum.inr (t,v),mem_image.mpr ⟨t,ht,rfl⟩,rfl⟩,singleton_subset_iff.mpr (mem_compl.mpr hn)⟩

/-- Lift a spatial set by giving every data edge its own time. -/
def lifted (C : Finset (Edge L)) (x : Edge L → Fin T) := C.image fun e => (x e,e)

def hide (D : Finset (Fin T × Edge L)) : Finset (Location L T) :=
  D.disjSum (univ.filter fun y => boundary (Vote.prefixData D (y.1.val + 1)) y.2 ≠ 0)

private theorem lifted_proj (C : Finset (Edge L)) (x : Edge L → Fin T) :
    project (ofSet (hide (lifted C x))) = F2.indicator C := by
  rw [Vote.project_eq, hide, toLeft_disjSum, lifted,
    sum_image (fun _ _ _ _ e => congrArg Prod.snd e)]
  funext e
  simp [Finset.sum_apply, Pi.single_apply]

private theorem lifted_prefix (C : Finset (Edge L)) (x : Edge L → Fin T) (k : ℕ) :
    Vote.prefixData (lifted C x) k = ∑ e ∈ C, if (x e).val < k then Pi.single e 1 else 0 := by
  rw [Vote.prefixData, lifted, sum_image (fun _ _ _ _ e => congrArg Prod.snd e)]

private theorem hidden (C : Finset (Edge L)) (x : Edge L → Fin T)
    (closed : boundary (F2.indicator C) = 0) :
    record (ofSet (hide (lifted C x))) = 0 := by
  funext t
  cases t using Fin.cases with
  | zero => simp
  | succ t =>
    cases t using Fin.lastCases with
    | last => rw [Fin.succ_last, record_final, lifted_proj, closed]; rfl
    | cast t =>
      funext v
      change record _ (Vote.sample t) v = 0
      rw [Vote.sample_eq]
      simp only [hide, toLeft_disjSum, ofSet, F2.indicator_apply, inr_mem_disjSum,
        mem_filter, mem_univ, true_and]
      rcases F2.eq_zero_or_eq_one (boundary (Vote.prefixData (lifted C x) (t.val + 1)) v) with
        e | e <;> simp [e, F2.add_self]

private theorem prefix_support {C : Finset (Edge L)} {x : Edge L → Fin T}
    (closed : boundary (F2.indicator C) = 0) (hx : ∀ e ∈ C, x e ∈ Vote.times T B j)
    {t : Fin T} {v : Site L} (hv : boundary (Vote.prefixData (lifted C x) (t.val + 1)) v ≠ 0) :
    t ∈ Vote.times T B j ∧ ∃ e ∈ C, Incident edgeEnds e v := by
  rw [lifted_prefix] at hv
  have ht : t.val < (j + 1) * B := by
    by_contra! late
    have eq : (∑ e ∈ C, if (x e).val < t.val + 1 then Pi.single e 1 else 0) =
        F2.indicator C := by
      rw [← lifted_proj C x, Vote.project_eq, hide, toLeft_disjSum, lifted,
        sum_image (fun _ _ _ _ e => congrArg Prod.snd e)]
      exact sum_congr rfl fun e he => ite_eq_left
        (lt_of_lt_of_le (Vote.mem_times.mp (hx e he)).2 (by omega))
    rw [eq,closed] at hv
    exact hv rfl
  rw [map_sum, Finset.sum_apply] at hv
  obtain ⟨e,he,ne⟩ := exists_ne_zero_of_sum_ne_zero hv
  split at ne
  · next h =>
    refine ⟨Vote.mem_times.mpr ⟨(Vote.mem_times.mp (hx e he)).1.trans (by omega),ht⟩,e,he,?_⟩
    by_contra hn
    apply ne
    rw [boundary_single_edge]
    simp only [Incident, not_or] at hn
    simp [pairSyndrome, Ne.symm hn.1, Ne.symm hn.2]
  · exact (ne (by simp)).elim

/-- An arbitrary closed chain in the retained plane lifts to a full
erased history with zero detectors, including at the perfect final readout. -/
theorem logical_of_closed (hT : 1 ≤ T) {E : Finset (Location L T)} {C : Finset (Edge L)}
    (sub : C ⊆ plane B j E) (closed : boundary (F2.indicator C) = 0) :
    ∃ A ⊆ E, chainBoundary (ofSet A) = 0 ∧ project (ofSet A) = F2.indicator C := by
  classical
  have : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  choose! x hx er using fun e he => data_mem (sub (show e ∈ C from he))
  refine ⟨hide (lifted C x),?_,?_,lifted_proj _ _⟩
  · rintro (i | ⟨t,v⟩) hi
    · obtain ⟨e,he,rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hi)
      exact er e he
    · obtain ⟨ht,e,he,hv⟩ := prefix_support closed hx
        (t := t) (v := v) (mem_filter.mp (inr_mem_disjSum.mp hi)).2
      exact readout_mem (sub he) hv ht
  · funext t
    rw [← record_diff, hidden _ _ closed]
    simp

/-- Absence of a dual obstruction gives a silent erased error flipping
the chosen parity of the logical bits. -/
theorem logical_of_no_dual (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (c : F2 × F2)
    {o : Bool} (hc : (if o then c.1 else c.2) ≠ 0) {E : Finset (Location L T)}
    (h : ¬ Wraps o (dualEdges (plane B j E)ᶜ)) :
    ∃ A ⊆ E, chainBoundary (ofSet A) = 0 ∧ project (ofSet A) ⬝ᵥ dualLoops cut c = 1 := by
  by_contra hn
  apply h
  refine wraps_dualEdges_of_no_pairing hL cut c hc ?_
  intro e he hclosed
  have hs : F2.support e ⊆ plane B j E := fun i hi => he i (F2.mem_support.mp hi)
  obtain ⟨A,hA,hb,hp⟩ := logical_of_closed hT hs (by rwa [F2.indicator_support])
  rw [F2.indicator_support] at hp
  exact (F2.eq_zero_or_eq_one _).resolve_right fun h1 =>
    hn ⟨A,hA,hb,by rw [hp,h1]⟩

end Toric.Spacetime.Erased
