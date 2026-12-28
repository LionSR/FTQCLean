/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EndpointPairing
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Decomposing an even labelled edge set into simple cycles

Edges carry independent labels, including parallel copies with identical ends.
Delete one edge and route a simple path between its endpoints in the remainder.
Lifting that path to its actual labels gives a simple cycle. Removing its edges
leaves an even graph, so the construction partitions the entire edge set.
-/

namespace LabelledCycles

open Finset
open scoped Sym2

variable {ι V : Type*} [DecidableEq V]

def footprint (ends : ι → V × V) (i : ι) : Sym2 V := s((ends i).1,(ends i).2)

def graph (ends : ι → V × V) (S : Finset ι) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i ∈ S, footprint ends i = s(u,v)
  symm := ⟨fun _ _ ⟨ne,i,hi,h⟩ => ⟨ne.symm,i,hi,h.trans (Sym2.eq_swap ..)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev edgeMark (ends : ι → V × V) (i : ι) := EndpointPairing.mark (ends i).1 (ends i).2

/-- A distinguished closing edge and a vertex-simple return path in the
remaining graph. The list in path order and closing edge use every label in
`C` exactly once. Two parallel edges give a path of length one. -/
def IsSimpleCycle [DecidableEq ι] (ends : ι → V × V) (C : Finset ι) : Prop :=
  ∃ r ∈ C, (ends r).1 ≠ (ends r).2 ∧
    ∃ p : (⊤ : SimpleGraph V).Walk (ends r).1 (ends r).2, p.IsPath ∧
    ∃ ls : List ι, ls.map (footprint ends) = p.edges ∧ (r :: ls).Nodup ∧ (r :: ls).toFinset = C

/-- An edge set of odd degree at `u` joins `u` to another vertex of odd degree. -/
theorem reachable_of_odd [Finite V] (ends : ι → V × V) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (u : V)
    (hu : (∑ i ∈ S, edgeMark ends i) u ≠ 0) :
    ∃ v ≠ u, (∑ i ∈ S, edgeMark ends i) v ≠ 0 ∧
      (graph ends S).Reachable u v := by
  classical
  let := Fintype.ofFinite V
  let G := graph ends S
  let K := univ.filter (G.Reachable u)
  set s := ∑ i ∈ S, edgeMark ends i with hs
  have mass (a b : V) : ∑ k ∈ K, EndpointPairing.mark a b k =
      (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0) := by
    simp [EndpointPairing.mark, Pi.single_apply, sum_add_distrib]
  have zero (i) (hi : i ∈ S) : ∑ k ∈ K, edgeMark ends i k = 0 := by
    have adj : G.Adj (ends i).1 (ends i).2 := ⟨good i hi, i, hi, rfl⟩
    have iff : (ends i).1 ∈ K ↔ (ends i).2 ∈ K := by
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
    simp only [edgeMark, mass, iff, F2.add_self]
  have parity : ∑ k ∈ K, s k = 0 := by
    simp only [hs, Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero zero
  have huK : u ∈ K := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
  by_contra hno
  push Not at hno
  have hrest : ∀ k ∈ K.erase u, s k = 0 := by
    intro k hk
    obtain ⟨hku, hkK⟩ := mem_erase.1 hk
    by_contra hk0
    exact hno k hku hk0 (mem_filter.1 hkK).2 |>.elim
  rw [← Finset.add_sum_erase K s huK, Finset.sum_eq_zero hrest, add_zero] at parity
  exact hu parity

private theorem reachable [Finite V] (ends : ι → V × V) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2)
    {u v : V} (odd : ∑ i ∈ S, edgeMark ends i = EndpointPairing.mark u v) :
    (graph ends S).Reachable u v := by
  by_cases huv : u = v
  · exact huv ▸ .rfl
  obtain ⟨w, hwu, hw, h⟩ := reachable_of_odd ends S good u (by
    rw [odd]; simp [EndpointPairing.mark, huv])
  obtain rfl : w = v := by
    by_contra hwv
    rw [odd] at hw
    simp [EndpointPairing.mark, hwu, hwv] at hw
  exact h

/-- A walk in the graph of `S` is a list of labels in `S`. -/
theorem lift_walk (ends : ι → V × V) (S : Finset ι) {u v : V}
    (p : (graph ends S).Walk u v) :
    ∃ ls : List ι, (∀ i ∈ ls, i ∈ S) ∧ ls.map (footprint ends) = p.edges ∧
      (ls.map (edgeMark ends)).sum = EndpointPairing.mark u v := by
  induction p with
  | nil => exact ⟨[],by simp, rfl,by simp [EndpointPairing.mark,F2.vec_add_self]⟩
  | @cons u v w adj p ih =>
    obtain ⟨_,i,hi,eq⟩ := adj
    obtain ⟨ls,mem,hp,odd⟩ := ih
    have hmark : edgeMark ends i = EndpointPairing.mark u v := by
      rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩ <;>
        simp [edgeMark,EndpointPairing.mark,a,b,add_comm]
    refine ⟨i :: ls,?_,?_,?_⟩
    · simpa using And.intro hi mem
    · change footprint ends i :: ls.map (footprint ends) = s(u,v) :: p.edges
      rw [eq,hp]
    · simp only [List.map_cons,List.sum_cons,odd,hmark,EndpointPairing.mark]
      rw [add_assoc,← add_assoc (Pi.single v 1) (Pi.single v 1),F2.vec_add_self,zero_add]

omit [DecidableEq V] in
private theorem sum_labels [DecidableEq ι] (f : ι → V → F2) (ls : List ι) (h : ls.Nodup) :
    ∑ i ∈ ls.toFinset, f i = (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih =>
    obtain ⟨ne,hn⟩ := List.nodup_cons.mp h
    simp [ne,ih hn]

/-- An even set contains a simple cycle through any specified label in it.
Keeping the root lets a counting argument start only at edges on a chosen cut. -/
theorem exists_cycle_from [Finite V] [DecidableEq ι] (ends : ι → V × V) (S : Finset ι)
    {r : ι} (hr : r ∈ S)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (even : ∑ i ∈ S, edgeMark ends i = 0) :
    ∃ C ⊆ S, r ∈ C ∧ (∑ i ∈ C, edgeMark ends i = 0) ∧
      ∃ p : (⊤ : SimpleGraph V).Walk (ends r).1 (ends r).2, p.IsPath ∧
      ∃ ls : List ι, ls.map (footprint ends) = p.edges ∧ (r :: ls).Nodup ∧
        (r :: ls).toFinset = C := by
  classical
  have odd : ∑ j ∈ S.erase r, edgeMark ends j = edgeMark ends r := by
    have eq := Finset.add_sum_erase S (edgeMark ends) hr
    rw [even] at eq
    exact add_left_cancel (eq.trans (F2.vec_add_self _).symm)
  obtain ⟨p,path⟩ := (reachable ends (S.erase r) (fun j hj => good j (mem_of_mem_erase hj))
    odd).exists_isPath
  obtain ⟨ls,mem,walk,total⟩ := lift_walk ends _ p
  have nr : r ∉ ls := fun h => (mem_erase.mp (mem r h)).1 rfl
  have nd : ls.Nodup := List.Nodup.of_map _ (walk ▸ path.edges_nodup)
  let C := insert r ls.toFinset
  have sub : C ⊆ S := insert_subset hr fun _ h => mem_of_mem_erase (mem _ (List.mem_toFinset.mp h))
  let route := p.transfer (⊤ : SimpleGraph V) (fun e he =>
    SimpleGraph.edgeSet_mono le_top (p.edges_subset_edgeSet he))
  refine ⟨C, sub, mem_insert_self .., ?_, route, ?_, ls, ?_,
    List.nodup_cons.mpr ⟨nr,nd⟩, by simp [C]⟩
  · rw [show C = insert r ls.toFinset from rfl,sum_insert (by simpa using nr),
      sum_labels _ _ nd,total]
    exact F2.vec_add_self _
  · exact SimpleGraph.Walk.IsPath.mk' (by simpa [route] using path.support_nodup)
  · simpa [route] using walk

/-- An even nonempty set contains a simple cycle of distinct edge labels. -/
theorem exists_cycle [Finite V] [DecidableEq ι] (ends : ι → V × V) (S : Finset ι)
    (nonempty : S.Nonempty)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (even : ∑ i ∈ S, edgeMark ends i = 0) :
    ∃ C ⊆ S, C.Nonempty ∧ IsSimpleCycle ends C ∧ ∑ i ∈ C, edgeMark ends i = 0 := by
  obtain ⟨r, hr⟩ := nonempty
  obtain ⟨C, sub, hC, hzero, path⟩ := exists_cycle_from ends S hr good even
  exact ⟨C, sub, ⟨r, hC⟩, ⟨r, hC, good _ hr, path⟩, hzero⟩

/-- Euler decomposition into pairwise edge-disjoint vertex-simple cycles.
The labels in the cycles partition the entire input set. -/
theorem decompose [Finite V] [DecidableEq ι] (ends : ι → V × V) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (even : ∑ i ∈ S, edgeMark ends i = 0) :
    ∃ cs : List (Finset ι), cs.Pairwise Disjoint ∧ (∀ C ∈ cs, IsSimpleCycle ends C) ∧
      ∀ i, i ∈ S ↔ ∃ C ∈ cs, i ∈ C := by
  classical
  by_cases empty : S = ∅
  · exact ⟨[],by simp,by simp,by simp [empty]⟩
  obtain ⟨C,sub,nonempty,cyc,zero⟩ :=
    exists_cycle ends S (ne_empty_iff_nonempty.mp empty) good even
  have rest := sum_sdiff (f := edgeMark ends) sub
  rw [zero,add_zero,even] at rest
  obtain ⟨cs,disj,cycles,cover⟩ := decompose ends (S \ C)
    (fun i hi => good i (mem_sdiff.mp hi).1) rest
  refine ⟨C :: cs,List.pairwise_cons.mpr ⟨?_,disj⟩,?_,?_⟩
  · intro K hk
    exact disjoint_left.mpr fun i hi hK => (mem_sdiff.mp ((cover i).mpr ⟨K,hk,hK⟩)).2 hi
  · intro K hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact cyc
    · exact cycles K hk
  · intro i
    simp only [List.mem_cons,exists_eq_or_imp,← cover,mem_sdiff]
    exact ⟨fun hi => or_iff_not_imp_left.mpr fun no => ⟨hi,no⟩,
      fun h => h.elim (fun hc => sub hc) And.left⟩
termination_by S.card
decreasing_by
  rw [card_sdiff_of_subset sub]
  have := nonempty.card_pos
  have := card_le_card sub
  omega

end LabelledCycles
