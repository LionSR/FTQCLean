/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Squares

/-!
# Partitions into correctable cells

Cells are finite spatial regions. Only their data sites have to
be disjoint. A lower bound for every partition into cells smaller
than the distance can be used for both exact and approximate tests.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {pos : ι → Point} {d k m n : ℕ} {E : List Link}
  {A B : Finset ι} {F G : Finset (Finset Point)}

/-- Each part of the site partition has size strictly below `d`. -/
structure Light (pos : ι → Point) (d : ℕ) (F : Finset (Finset Point)) (A : Finset ι) :
    Prop where
  cover : F.biUnion (sites pos) = A
  disjoint : (F : Set (Finset Point)).PairwiseDisjoint (sites pos)
  small : ∀ U ∈ F, (sites pos U).card < d

/-- The total boundary cost of any such partition is at least `k`. -/
def CutDemand (pos : ι → Point) (E : List Link) (d k : ℕ) : Prop :=
  ∀ F, Light pos d F univ → k ≤ ∑ U ∈ F, crossings E U

theorem Light.single {U : Finset Point} (hU : (sites pos U).card < d) :
    Light pos d {U} (sites pos U) := by
  refine ⟨by simp, ?_, by simpa⟩
  simp

theorem Light.union (h : Light pos d F A) (g : Light pos d G B) (hd : Disjoint A B) :
    Light pos d (F ∪ G) (A ∪ B) := by
  have cross {U V} (hu : U ∈ F) (hv : V ∈ G) : Disjoint (sites pos U) (sites pos V) :=
    hd.mono ((subset_biUnion_of_mem (sites pos) hu).trans_eq h.cover)
      ((subset_biUnion_of_mem (sites pos) hv).trans_eq g.cover)
  refine ⟨by rw [union_biUnion, h.cover, g.cover], ?_, ?_⟩
  · intro U hu V hv hne
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact h.disjoint hu hv hne
    · exact cross hu hv
    · exact (cross hv hu).symm
    · exact g.disjoint hu hv hne
  intro U hu
  exact (mem_union.mp hu).elim (h.small U) (g.small U)

/-- Witness that a site set can be partitioned at a given cost.
The factor `d` keeps all dyadic estimates integral. -/
def TileCost (pos : ι → Point) (E : List Link) (d : ℕ) (A : Finset ι) (m : ℕ) : Prop :=
  ∃ F, Light pos d F A ∧ d * (∑ U ∈ F, crossings E U) ≤ m

theorem TileCost.single {U : Finset Point} (hu : (sites pos U).card < d)
    (hh : d * crossings E U ≤ m) : TileCost pos E d (sites pos U) m :=
  ⟨{U}, Light.single hu, by simpa⟩

theorem TileCost.mono (h : TileCost pos E d A m) (hle : m ≤ n) :
    TileCost pos E d A n :=
  let ⟨F, hf, hc⟩ := h
  ⟨F, hf, hc.trans hle⟩

theorem TileCost.biUnion {α : Type*} (I : Finset α) (C : α → Finset ι) (w : α → ℕ)
    (hd : (I : Set α).PairwiseDisjoint C)
    (h : ∀ i ∈ I, TileCost pos E d (C i) (w i)) :
    TileCost pos E d (I.biUnion C) (∑ i ∈ I, w i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨F, hf, hm⟩ := h i (mem_insert_self ..)
    obtain ⟨G, hg, hn⟩ := ih (fun _ hu _ hv => hd (mem_insert_of_mem hu) (mem_insert_of_mem hv))
      (fun j hj => h j (mem_insert_of_mem hj))
    have hs : Disjoint (C i) (I.biUnion C) := (disjoint_biUnion_right ..).mpr fun j hj =>
      hd (mem_insert_self ..) (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [biUnion_insert, sum_insert hi]
    refine ⟨F ∪ G, hf.union hg hs, le_trans ?_ (Nat.add_le_add hm hn)⟩
    rw [← Nat.mul_add, ← sum_union_inter]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem CutDemand.le (h : CutDemand pos E d k) (hc : TileCost pos E d univ m) : d * k ≤ m :=
  let ⟨_, hf, hm⟩ := hc
  (Nat.mul_le_mul_left _ (h _ hf)).trans hm

end AtomArray.Transport
