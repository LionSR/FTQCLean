/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.EulerCircuit

/-!
# Euler's theorem: existence of Eulerian trails with two odd vertices

This completes the converse of `SimpleGraph.Walk.IsEulerian.card_odd_degree`, which is a
Mathlib TODO. The circuit case is `EulerCircuit.exists_isEulerian`. Here `u ≠ v` are exactly the
odd vertices of a connected finite graph.

1. A longest trail `p` from `u` ends at `v`. Its endpoint `b` has all its edges used, so the
   number of times `p` meets `b` equals `deg b`. This count is odd iff `b ≠ u`, so `b` is odd and
   `b = v`.
2. Suppose some edge `xy` with `x` on `p` is unused. Removing the edges of `p` leaves all degrees
   even, so a longest trail from `x` avoiding `p`'s edges returns to `x`
   (`end_eq_of_longest`). Splicing it into `p` at `x` gives a longer trail from `u`.

* `EulerTrail.exists_longest` : longest trails avoiding a given edge set.
* `EulerTrail.end_eq_of_longest` : if the degrees with `S` removed are even, such a trail
  is closed.
* `EulerTrail.exists_isEulerian_trail`, `EulerTrail.exists_isEulerian_trail_iff` : **Euler's
  theorem for trails**.

## References

* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), Theorem 1.8.1 and Exercise 1.33.
-/

open Finset

namespace EulerTrail

open SimpleGraph Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A walk avoids the edge set `S`. -/
def Avoids {x b : V} (S : Finset (Sym2 V)) (q : G.Walk x b) : Prop := ∀ e ∈ q.edges, e ∉ S

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A longest `S`-avoiding trail from a given vertex. -/
theorem exists_longest [Finite V] (S : Finset (Sym2 V)) (x : V) :
    ∃ b, ∃ q : G.Walk x b, q.IsTrail ∧ Avoids S q ∧
      ∀ b' (q' : G.Walk x b'), q'.IsTrail → Avoids S q' → q'.length ≤ q.length := by
  have := Fintype.ofFinite V
  classical
  let s := {n | ∃ b, ∃ q : G.Walk x b, q.IsTrail ∧ Avoids S q ∧ q.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    fun n ⟨_, _, hq, _, hn⟩ => hn ▸ hq.length_le_card_edgeFinset
  obtain ⟨_, ⟨⟨b, q, hq, hav, rfl⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨0, ⟨x, Walk.nil, by simp, fun e he => by simp at he, rfl⟩⟩
  refine ⟨b, q, hq, hav, fun b' q' hq' hav' => ?_⟩
  have := hmax ⟨b', q', hq', hav', rfl⟩
  omega

/-- Number of edges of `S` at `z`. -/
def sdeg (S : Finset (Sym2 V)) (z : V) : ℕ := #(S.filter (z ∈ ·))

/-- If an `S`-avoiding trail uses every non-`S` edge at `b`, its count at `b` complements the
`S`-degree. -/
theorem countP_add_sdeg {S : Finset (Sym2 V)} (hSG : ∀ e ∈ S, e ∈ G.edgeSet) {x b : V}
    {q : G.Walk x b} (hq : q.IsTrail) (hav : Avoids S q)
    (hall : ∀ y, G.Adj b y → s(b, y) ∈ S ∨ s(b, y) ∈ q.edges) :
    q.edges.countP (fun e => b ∈ e) + sdeg S b = G.degree b := by
  have hdisj : Disjoint (hq.edgesFinset.filter (b ∈ ·)) (S.filter (b ∈ ·)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact hav e (mem_filter.mp he).1 (mem_filter.mp he').1
  have hunion : hq.edgesFinset.filter (b ∈ ·) ∪ S.filter (b ∈ ·) =
      G.edgeFinset.filter (b ∈ ·) := by
    ext e
    simp only [mem_union, mem_filter, mem_edgeFinset]
    constructor
    · rintro (⟨he, hb⟩ | ⟨he, hb⟩)
      · exact ⟨q.edges_subset_edgeSet he, hb⟩
      · exact ⟨hSG e he, hb⟩
    · rintro ⟨he, hb⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hb
      rcases hall y he with h | h
      · exact Or.inr ⟨h, hb⟩
      · exact Or.inl ⟨h, hb⟩
  have hc : q.edges.countP (fun e => b ∈ e) = #(hq.edgesFinset.filter (b ∈ ·)) := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    simp [Finset.card_def]
  rw [hc, sdeg, ← card_union_of_disjoint hdisj, hunion, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter]

/-- In a graph whose degrees are even after removing `S`, a longest `S`-avoiding trail from `x`
returns to `x`. -/
theorem end_eq_of_longest {S : Finset (Sym2 V)} (hSG : ∀ e ∈ S, e ∈ G.edgeSet)
    (hS : ∀ z, Even (G.degree z + sdeg S z)) {x b : V} {q : G.Walk x b} (hq : q.IsTrail)
    (hav : Avoids S q)
    (hmax : ∀ b' (q' : G.Walk x b'), q'.IsTrail → Avoids S q' → q'.length ≤ q.length) :
    b = x := by
  by_contra hbx
  have hodd : ¬ Even (q.edges.countP fun e => b ∈ e) := by
    rw [hq.even_countP_edges_iff b]
    intro h
    exact (h (Ne.symm hbx)).2 rfl
  by_cases hall : ∀ y, G.Adj b y → s(b, y) ∈ S ∨ s(b, y) ∈ q.edges
  · have h1 := countP_add_sdeg hSG hq hav hall
    have h2 := hS b
    rw [← h1] at h2
    obtain ⟨r, hr⟩ := h2
    exact hodd ⟨r - sdeg S b, by omega⟩
  · push Not at hall
    obtain ⟨y, hy, hyS, hyq⟩ := hall
    have hav' : Avoids S (q.concat hy) := by
      intro e he
      rw [edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hav e he
      · exact hyS
    have := hmax _ _ (hq.concat hy hyq) hav'
    rw [length_concat] at this
    omega

/-- **Euler's theorem** for trails: if `u ≠ v` are exactly the odd-degree vertices of a connected
finite graph, then there is an Eulerian trail from `u` to `v`. -/
theorem exists_isEulerian_trail (hconn : G.Connected) {u v : V} (huv : u ≠ v)
    (hodd : ∀ z, Odd (G.degree z) ↔ z = u ∨ z = v) : ∃ p : G.Walk u v, p.IsEulerian := by
  obtain ⟨b, p, hp, -, hmax⟩ := exists_longest (G := G) ∅ u
  have hmax' : ∀ b' (q : G.Walk u b'), q.IsTrail → q.length ≤ p.length := fun b' q hq =>
    hmax b' q hq (fun e _ => by simp)
  have hall : ∀ y, G.Adj b y → s(b, y) ∈ p.edges := by
    intro y hy
    by_contra hn
    have := hmax' _ _ (hp.concat hy hn)
    rw [length_concat] at this
    omega
  have hcnt := EulerCircuit.countP_eq_degree hp hall
  have hbv : b = v := by
    by_cases hbu : b = u
    · exfalso
      have he : Even (p.edges.countP fun e => b ∈ e) :=
        (hp.even_countP_edges_iff b).mpr fun h => absurd hbu (fun hb => (h (hb ▸ rfl)).elim)
      rw [hcnt] at he
      exact (Nat.not_even_iff_odd.mpr ((hodd b).mpr (Or.inl hbu))) he
    · have ho : ¬ Even (p.edges.countP fun e => b ∈ e) := by
        rw [hp.even_countP_edges_iff b]
        intro h
        exact (h (Ne.symm hbu)).2 rfl
      rw [hcnt, Nat.not_even_iff_odd, hodd] at ho
      exact ho.resolve_left hbu
  subst hbv
  refine ⟨p, (hp.isEulerian_iff).mpr ?_⟩
  refine Set.Subset.antisymm (fun e he => p.edges_subset_edgeSet he) fun e he => ?_
  by_contra hnot
  change e ∉ p.edges at hnot
  have hfront : ∃ x ∈ p.support, ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges := by
    by_contra hc
    push Not at hc
    have hclosed : ∀ a c (q : G.Walk a c), a ∈ p.support → c ∈ p.support := by
      intro a c q
      induction q with
      | nil => exact id
      | cons hadj q ih =>
        intro ha
        exact ih (p.snd_mem_support_of_mem_edges (hc _ ha _ hadj))
    induction e using Sym2.ind with
    | _ a c =>
      obtain ⟨q⟩ := hconn.preconnected u a
      exact hnot (hc a (hclosed _ _ q p.start_mem_support) c he)
  obtain ⟨x, hx, y, hxy, hmem⟩ := hfront
  set S := hp.edgesFinset with hSdef
  have hmemS : ∀ e, e ∈ S ↔ e ∈ p.edges := fun e => by simp [S]
  have hSG : ∀ e ∈ S, e ∈ G.edgeSet := fun e he => p.edges_subset_edgeSet ((hmemS e).mp he)
  have hsdeg : ∀ z, sdeg S z = p.edges.countP (fun e => z ∈ e) := by
    intro z
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    simp [sdeg, Finset.card_def, S]
  have hS : ∀ z, Even (G.degree z + sdeg S z) := by
    intro z
    rw [hsdeg]
    have hc := hp.even_countP_edges_iff z
    by_cases hz : z = u ∨ z = b
    · have h1 : Odd (G.degree z) := (hodd z).mpr hz
      have h2 : Odd (p.edges.countP fun e => z ∈ e) := by
        rw [← Nat.not_even_iff_odd, hc]
        intro h
        rcases hz with rfl | rfl
        · exact (h huv).1 rfl
        · exact (h huv).2 rfl
      exact h1.add_odd h2
    · have h1 : Even (G.degree z) := by
        rw [← Nat.not_odd_iff_even, hodd]; exact hz
      have h2 : Even (p.edges.countP fun e => z ∈ e) := by
        rw [hc]
        push Not at hz
        exact fun _ => hz
      exact h1.add h2
  obtain ⟨b', c, hc, hcav, hcmax⟩ := exists_longest (G := G) S x
  have hb' : b' = x := end_eq_of_longest hSG hS hc hcav hcmax
  subst hb'
  have hclen : 1 ≤ c.length := by
    have h1 : (Walk.cons hxy Walk.nil : G.Walk b' y).IsTrail := by simp
    have h2 : Avoids S (Walk.cons hxy Walk.nil : G.Walk b' y) := by
      intro e he
      simp only [edges_cons, edges_nil, List.mem_singleton] at he
      rw [he, hmemS]
      exact hmem
    have := hcmax _ _ h1 h2
    simpa using this
  set A := (p.takeUntil b' hx).edges
  set B := (p.dropUntil b' hx).edges
  have hAB : p.edges = A ++ B := by
    rw [← edges_append, take_spec]
  have hpn : (A ++ B).Nodup := hAB ▸ hp.edges_nodup
  have hcn : c.edges.Nodup := hc.edges_nodup
  have hcd : ∀ e ∈ c.edges, e ∉ A ++ B := fun e he h =>
    hcav e he ((hmemS e).mpr (hAB ▸ h))
  let q := (p.takeUntil b' hx).append (c.append (p.dropUntil b' hx))
  have hq : q.IsTrail := by
    rw [isTrail_def]
    simp only [q, edges_append]
    rw [List.nodup_append, List.nodup_append] at *
    obtain ⟨hA, hB, hAB'⟩ := hpn
    refine ⟨hA, ⟨hcn, hB, fun e he e' he' h => hcd e he (h ▸ List.mem_append_right _ he')⟩,
      fun e he e' he' h => ?_⟩
    rcases List.mem_append.mp he' with h' | h'
    · exact hcd e' h' (h ▸ List.mem_append_left _ he)
    · exact hAB' e he e' h' h
  have hlen : q.length = p.length + c.length := by
    have : p.length = (p.takeUntil b' hx).length + (p.dropUntil b' hx).length := by
      rw [← length_append, take_spec]
    simp only [q, length_append]
    omega
  have := hmax' _ q hq
  omega

/-- **Euler's theorem** (iff form, open trails): for `u ≠ v` in a connected finite graph, an
Eulerian trail from `u` to `v` exists iff `u` and `v` are exactly the odd-degree vertices. -/
theorem exists_isEulerian_trail_iff (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    (∃ p : G.Walk u v, p.IsEulerian) ↔ ∀ z, Odd (G.degree z) ↔ z = u ∨ z = v := by
  refine ⟨fun ⟨p, hp⟩ z => ?_, exists_isEulerian_trail hconn huv⟩
  rw [← Nat.not_even_iff_odd, hp.even_degree_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h fun _ => hc
  · rintro h h'
    rcases h with rfl | rfl
    · exact (h' huv).1 rfl
    · exact (h' huv).2 rfl

end EulerTrail
