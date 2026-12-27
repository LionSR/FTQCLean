/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic

/-!
# A relative cycle joins the two parts of its boundary

Let `R` be a finite set of edges on a vertex set `V`, and let `A` and `B` be two sets of
vertices, the two parts of the *boundary*. Suppose every vertex outside `A ∪ B` lies on an even
number of edges of `R` (so `R` is a cycle relative to the boundary) and that `R` has an odd number
of edge ends in `A`. Then some path in `R` joins `A` to `B`, because every connected component has
an even number of edge ends. A shortest such path meets `A ∪ B` only in its two end vertices.

This is the topological step in the analysis of matching decoders for the surface code: the
difference of the error and the correction is a relative cycle, and it is a logical error if it
crosses an odd number of times (Dennis–Kitaev–Landahl–Preskill `quant-ph/0110143`, Section IV).

## Main definitions

* `Sym2.incidence S e`: the number of ends of `e` in `S`, modulo two.

## Main statements

* `exists_isPath_of_relativeCycle`: the path, with no interior vertex in `A ∪ B`.
-/

open Finset

variable {V : Type*}

open Classical in
/-- The number of ends of the edge `e` in the set `S`, modulo two. -/
noncomputable def Sym2.incidence (S : Set V) (e : Sym2 V) : ZMod 2 :=
  Sym2.lift ⟨fun u v => (if u ∈ S then 1 else 0) + if v ∈ S then 1 else 0,
    fun _ _ => add_comm _ _⟩ e

open Classical in
theorem Sym2.incidence_mk (S : Set V) (u v : V) :
    s(u, v).incidence S = (if u ∈ S then 1 else 0) + if v ∈ S then 1 else 0 := rfl

theorem Sym2.incidence_eq_sum (K : Finset V) (e : Sym2 V) :
    e.incidence (K : Set V) = ∑ v ∈ K, e.incidence {v} := by
  classical
  induction e with
  | _ u v =>
    simp only [Sym2.incidence_mk, sum_add_distrib, Set.mem_singleton_iff, mem_coe]
    simp [Finset.sum_ite_eq]

theorem Sym2.incidence_congr {S T : Set V} {e : Sym2 V} (h : ∀ v ∈ e, v ∈ S ↔ v ∈ T) :
    e.incidence S = e.incidence T := by
  classical
  induction e with
  | _ u v =>
    simp only [Sym2.incidence_mk, h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)]

theorem Sym2.incidence_eq_zero_of_iff {S : Set V} {u v : V} (h : u ∈ S ↔ v ∈ S) :
    s(u, v).incidence S = 0 := by
  classical
  rw [Sym2.incidence_mk]
  by_cases hu : u ∈ S
  · simp [hu, h.1 hu, CharTwo.add_self_eq_zero]
  · simp [hu, mt h.2 hu]

theorem Sym2.incidence_eq_zero_of_forall_notMem {S : Set V} {e : Sym2 V} (h : ∀ v ∈ e, v ∉ S) :
    e.incidence S = 0 := by
  induction e with
  | _ u v =>
    exact Sym2.incidence_eq_zero_of_iff
      (iff_of_false (h u (Sym2.mem_mk_left u v)) (h v (Sym2.mem_mk_right u v)))

/-- A relative cycle with an odd number of edge ends in `A` joins `A` to `B`. -/
theorem exists_reachable_of_relativeCycle {R : Finset (Sym2 V)} {A B : Set V}
    (heven : ∀ v, v ∉ A → v ∉ B → ∑ e ∈ R, e.incidence {v} = 0)
    (hodd : ∑ e ∈ R, e.incidence A ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ B, (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Reachable a b := by
  classical
  by_contra! hno
  set G := SimpleGraph.fromEdgeSet (R : Set (Sym2 V))
  set W : Finset V := R.biUnion fun e => e.toFinset
  have hW : ∀ e ∈ R, ∀ v ∈ e, v ∈ W := fun e he v hv =>
    mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩
  set K : Finset V := W.filter fun v => ∃ a ∈ A, G.Reachable a v
  have hK : ∀ e ∈ R, e.incidence (K : Set V) = 0 := by
    intro e he
    induction e with
    | _ u v =>
      refine Sym2.incidence_eq_zero_of_iff ?_
      have hu := hW _ he u (Sym2.mem_mk_left u v)
      have hv := hW _ he v (Sym2.mem_mk_right u v)
      simp only [K, coe_filter, Set.mem_ofPred_eq, hu, hv, true_and]
      by_cases huv : u = v
      · rw [huv]
      have hadj : G.Adj u v := (SimpleGraph.fromEdgeSet_adj _).2 ⟨mem_coe.2 he, huv⟩
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.trans hadj.reachable⟩,
        fun ⟨a, ha, h⟩ => ⟨a, ha, h.trans hadj.symm.reachable⟩⟩
  have hKA : ∀ e ∈ R, e.incidence A = ∑ v ∈ K with v ∈ A, e.incidence {v} := by
    intro e he
    rw [← Sym2.incidence_eq_sum]
    refine Sym2.incidence_congr fun v hv => ?_
    simp only [coe_filter, Set.mem_ofPred_eq, K, mem_filter]
    exact ⟨fun h => ⟨⟨hW e he v hv, v, h, SimpleGraph.Reachable.refl v⟩, h⟩, fun h => h.2⟩
  apply hodd
  calc ∑ e ∈ R, e.incidence A
      = ∑ v ∈ K with v ∈ A, ∑ e ∈ R, e.incidence {v} := by
        rw [sum_congr rfl hKA, sum_comm]
    _ = ∑ v ∈ K, ∑ e ∈ R, e.incidence {v} := by
        refine sum_filter_of_ne fun v hv hne => ?_
        by_contra hvA
        obtain ⟨a, ha, har⟩ := (mem_filter.1 hv).2
        exact hne (heven v hvA fun hvB => hno a ha v hvB har)
    _ = ∑ e ∈ R, e.incidence (K : Set V) := by
        rw [sum_comm]
        exact sum_congr rfl fun e _ => (Sym2.incidence_eq_sum K e).symm
    _ = 0 := sum_eq_zero hK

/-- **A relative cycle with an odd number of edge ends in `A` contains a path from `A` to `B`**
that meets `A ∪ B` only in its end vertices. -/
theorem exists_isPath_of_relativeCycle {R : Finset (Sym2 V)} {A B : Set V}
    (heven : ∀ v, v ∉ A → v ∉ B → ∑ e ∈ R, e.incidence {v} = 0)
    (hodd : ∑ e ∈ R, e.incidence A ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ p : (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Walk a b,
      p.IsPath ∧ ∀ v ∈ p.support, v ∈ A ∪ B → v = a ∨ v = b := by
  classical
  obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := exists_reachable_of_relativeCycle heven hodd
  let Q : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B,
    ∃ p : (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Walk a b, p.length = n
  have hQ : ∃ n, Q n := ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hp⟩ := Nat.find_spec hQ
  have hmin : ∀ a' ∈ A, ∀ b' ∈ B,
      ∀ q : (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Walk a' b', p.length ≤ q.length :=
    fun a' ha' b' hb' q => hp ▸ Nat.find_min' hQ ⟨a', ha', b', hb', q, rfl⟩
  refine ⟨a, ha, b, hb, p, ?_, fun v hv hvAB => ?_⟩
  · have h1 : p.bypass.length = p.length :=
      le_antisymm p.length_bypass_le_length (hmin a ha b hb p.bypass)
    exact (p.length_le_bypass_length_iff.1 h1.ge) ▸ p.bypass_isPath
  · have hlen : (p.takeUntil v hv).length + (p.dropUntil v hv).length = p.length := by
      rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
    rcases hvAB with hvA | hvB
    · left
      have := hmin v hvA b hb (p.dropUntil v hv)
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (p := p.takeUntil v hv) (by omega)).symm
    · right
      have := hmin a ha v hvB (p.takeUntil v hv)
      exact SimpleGraph.Walk.eq_of_length_eq_zero (p := p.dropUntil v hv) (by omega)
