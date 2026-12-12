/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.EquivFin

/-!
# Robbins' theorem

**Robbins' theorem** (1939): a finite connected graph has a strongly connected orientation if and
only if it has no bridges. An orientation of `G` is a relation `D` with `D x y → G.Adj x y`, never
`D x y ∧ D y x`, and `D x y ∨ D y x` for every edge; it is strongly connected if
`Relation.ReflTransGen D x y` for all `x, y`.

Proof of the hard direction: grow a vertex set `S` with a strongly connected partial orientation
inside `S`. If `S ≠ V`, pick an edge `uw` leaving `S`; it is not a bridge, so there is a path from
`w` back to `u` avoiding `uw`. Orient `u → w` and the path forwards up to its first return to `S`:
the enlarged set is still strongly connected. A maximal `S` is all of `V`, and the remaining edges
can be oriented arbitrarily.

## Main results

* `Robbins.not_isBridge_of_stronglyConnected`: strongly connected orientations have no bridges.
* `Robbins.exists_stronglyConnected_orientation`: **Robbins' theorem**.
* `Robbins.exists_stronglyConnected_orientation_iff`: the iff form.
-/

open SimpleGraph Relation Finset

namespace Robbins

variable {V : Type*} {G H : SimpleGraph V}

/-- A partial orientation of `G`: a set of oriented edges, never containing both directions. -/
structure IsPartialOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop where
  adj : ∀ ⦃x y⦄, D x y → G.Adj x y
  antisymm : ∀ ⦃x y⦄, D x y → ¬ D y x

/-- An orientation of `G`: a partial orientation containing every edge in one direction. -/
structure IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop
    extends IsPartialOrientation G D where
  cover : ∀ ⦃x y⦄, G.Adj x y → D x y ∨ D y x

/-- A relation is strongly connected if every vertex reaches every other vertex. -/
def StronglyConnected (D : V → V → Prop) : Prop := ∀ x y, ReflTransGen D x y

/-! ### The easy direction -/

/-- **A strongly connected orientation has no bridges.** -/
theorem not_isBridge_of_stronglyConnected {D : V → V → Prop} (hD : IsOrientation G D)
    (hsc : StronglyConnected D) {e : Sym2 V} (he : e ∈ G.edgeSet) : ¬ G.IsBridge e := by
  induction e using Sym2.ind with
  | _ a b =>
  -- orient the edge as `u → v`
  obtain ⟨u, v, huv, hD'⟩ : ∃ u v, s(a, b) = s(u, v) ∧ D u v := by
    rcases hD.cover he with h | h
    · exact ⟨a, b, rfl, h⟩
    · exact ⟨b, a, Sym2.eq_swap, h⟩
  rw [huv, isBridge_iff]
  intro hnot
  apply hnot
  -- every vertex `D`-reachable from `v` is reachable from `v` avoiding the edge `uv`
  have key : ∀ y, ReflTransGen D v y → (G.deleteEdges {s(u, v)}).Reachable v y := by
    intro y hy
    induction hy with
    | refl => exact Reachable.refl _
    | @tail x y _ hxy ih =>
      by_cases he' : s(x, y) = s(u, v)
      · rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Reachable.refl _
        · exact absurd hD' (hD.antisymm hxy)
      · exact ih.trans (Adj.reachable (by
          rw [deleteEdges_adj]
          exact ⟨hD.adj hxy, by simpa using he'⟩))
  exact (key u (hsc v u)).symm

/-- A strongly connected orientation of a graph witnesses its connectivity. -/
theorem preconnected_of_stronglyConnected {D : V → V → Prop} (hD : IsPartialOrientation G D)
    (hsc : StronglyConnected D) : G.Preconnected := by
  intro x y
  induction hsc x y with
  | refl => exact Reachable.refl _
  | tail _ hab ih => exact ih.trans (hD.adj hab).reachable

/-! ### Walk lemmas -/

/-- Along a walk all of whose darts are `R`-edges, every vertex is reachable from the start and
reaches the end. -/
theorem reflTransGen_of_darts {R : V → V → Prop} :
    ∀ {a b : V} (q : H.Walk a b), (∀ d ∈ q.darts, R d.fst d.snd) →
      ∀ x ∈ q.support, ReflTransGen R a x ∧ ReflTransGen R x b
  | _, _, .nil, _, x, hx => by
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.refl, .refl⟩
  | _, _, .cons h q, hR, x, hx => by
    rw [Walk.darts_cons] at hR
    have h0 := hR _ List.mem_cons_self
    have ih := reflTransGen_of_darts q (fun d hd => hR d (List.mem_cons_of_mem _ hd))
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨.refl, ReflTransGen.head h0 (ih _ q.start_mem_support).2⟩
    · obtain ⟨h1, h2⟩ := ih x hx
      exact ⟨ReflTransGen.head h0 h1, h2⟩

/-- In a path, no dart starts at the final vertex. -/
theorem fst_ne_end_of_isPath : ∀ {a b : V} (q : H.Walk a b), q.IsPath → ∀ d ∈ q.darts, d.fst ≠ b
  | _, _, .nil, _, d, hd => by simp at hd
  | _, _, .cons h q, hq, d, hd => by
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · intro e
      exact hq.2 (e ▸ q.end_mem_support)
    · exact fst_ne_end_of_isPath q hq.1 d hd

/-- First return to a set: a path ending in `S` has a prefix-like path ending at its first
vertex in `S`. -/
theorem exists_first_hit (S : Set V) :
    ∀ {w u : V} (p : H.Walk w u), p.IsPath → u ∈ S →
      ∃ z ∈ S, ∃ q : H.Walk w z, q.IsPath ∧ (∀ x ∈ q.support, x ∈ S → x = z) ∧
        (∀ d ∈ q.darts, d ∈ p.darts) ∧ (∀ x ∈ q.support, x ∈ p.support)
  | _, _, .nil, _, hu => ⟨_, hu, .nil, Walk.IsPath.nil, by simp, by simp, by simp⟩
  | w, _, .cons h p, hp, hu => by
    by_cases hw : w ∈ S
    · exact ⟨w, hw, .nil, Walk.IsPath.nil, by simp, by simp, by simp⟩
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨z, hz, q, hq, hfirst, hdarts, hsupp⟩ := exists_first_hit S p hp.1 hu
    have hwq : w ∉ q.support := fun h => hp.2 (hsupp w h)
    refine ⟨z, hz, .cons h q, hq.cons hwq, ?_, ?_, ?_⟩
    · intro x hx hxS
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd hxS hw
      · exact hfirst x hx hxS
    · intro d hd
      rw [Walk.darts_cons, List.mem_cons] at hd ⊢
      exact hd.imp_right (hdarts d)
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx ⊢
      exact hx.imp_right (hsupp x)

/-- In a trail, two darts with the same edge are equal. -/
theorem dart_eq_of_edge_eq {a b : V} {q : H.Walk a b} (hq : q.IsTrail) {d d' : H.Dart}
    (hd : d ∈ q.darts) (hd' : d' ∈ q.darts) (h : d.edge = d'.edge) : d = d' :=
  List.inj_on_of_nodup_map hq.edges_nodup hd hd' h

/-! ### The hard direction -/

variable [Fintype V]

/-- The invariant of the proof: `D` is a partial orientation of `G` inside `S`, strongly
connected on `S`. -/
structure Good (G : SimpleGraph V) (S : Finset V) (D : V → V → Prop) : Prop where
  orient : IsPartialOrientation G D
  inside : ∀ ⦃x y⦄, D x y → x ∈ S ∧ y ∈ S
  conn : ∀ x ∈ S, ∀ y ∈ S, ReflTransGen D x y

/-- The extension step: a good proper subset can be enlarged. -/
theorem exists_extend (hconn : G.Connected) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    {S : Finset V} {D : V → V → Prop} (hS : Good G S D) (hne : S.Nonempty) (hSu : S ≠ univ) :
    ∃ S' D', Good G S' D' ∧ #S < #S' := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
    by_contra h
    push Not at h
    exact hSu (eq_univ_of_forall h)
  obtain ⟨p0⟩ := hconn.preconnected a b
  obtain ⟨⟨⟨u, w⟩, huw⟩, -, hu, hw⟩ := p0.exists_boundary_dart (S : Set V) ha hb
  simp only [mem_coe] at hu hw
  have hnb := hbr s(u, w) huw
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p1⟩ := hnb.symm
  obtain ⟨z, hz, q, hq, hfirst, -, -⟩ :=
    exists_first_hit (S : Set V) p1.bypass p1.bypass_isPath (mem_coe.2 hu)
  simp only [mem_coe] at hz hfirst
  set R : V → V → Prop := fun x y => ∃ d ∈ q.darts, d.fst = x ∧ d.snd = y with hRdef
  have hRout : ∀ ⦃x y⦄, R x y → x ∉ S := by
    rintro x y ⟨d, hd, rfl, rfl⟩ hxS
    exact fst_ne_end_of_isPath q hq d hd
      (hfirst _ (q.dart_fst_mem_support_of_mem_darts hd) hxS)
  have hRadj : ∀ ⦃x y⦄, R x y → G.Adj x y ∧ s(x, y) ≠ s(u, w) := by
    rintro x y ⟨d, hd, rfl, rfl⟩
    have := d.adj
    rw [deleteEdges_adj] at this
    exact ⟨this.1, by simpa using this.2⟩
  have hRanti : ∀ ⦃x y⦄, R x y → ¬ R y x := by
    rintro x y ⟨d, hd, rfl, rfl⟩ ⟨d', hd', h1, h2⟩
    have hedge : d.edge = d'.edge := by
      rw [Dart.edge, Dart.edge, Sym2.mk_eq_mk_iff]
      exact Or.inr (Prod.ext h2.symm h1.symm)
    have := dart_eq_of_edge_eq hq.isTrail hd hd' hedge
    subst this
    exact (hRadj ⟨d, hd, rfl, rfl⟩).1.ne h2.symm
  set D' : V → V → Prop := fun x y => D x y ∨ (x = u ∧ y = w) ∨ R x y with hD'def
  have hwq : w ∈ q.support := q.start_mem_support
  have hreach : ∀ x ∈ S ∪ q.support.toFinset, ReflTransGen D' u x ∧ ReflTransGen D' x u := by
    have hmono : ∀ {x y}, ReflTransGen D x y → ReflTransGen D' x y :=
      fun h => ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact ⟨hmono (hS.conn u hu x hx), hmono (hS.conn x hx u hu)⟩
    · rw [List.mem_toFinset] at hx
      obtain ⟨h1, h2⟩ := reflTransGen_of_darts (R := D') q
        (fun d hd => Or.inr (Or.inr ⟨d, hd, rfl, rfl⟩)) x hx
      exact ⟨ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩)) h1,
        h2.trans (hmono (hS.conn z hz u hu))⟩
  refine ⟨S ∪ q.support.toFinset, D', ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro x y (h | ⟨rfl, rfl⟩ | h)
    · exact hS.orient.adj h
    · exact huw
    · exact (hRadj h).1
  · rintro x y (h | ⟨rfl, rfl⟩ | h) (h' | ⟨h1, h2⟩ | h')
    · exact hS.orient.antisymm h h'
    · exact hw (h2 ▸ (hS.inside h).1)
    · exact hRout h' (hS.inside h).2
    · exact hw (hS.inside h').1
    · exact huw.ne h2
    · exact (hRadj h').2 Sym2.eq_swap
    · exact hRout h (hS.inside h').2
    · subst h1; subst h2
      exact (hRadj h).2 Sym2.eq_swap
    · exact hRanti h h'
  · rintro x y (h | ⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩)
    · exact ⟨mem_union_left _ (hS.inside h).1, mem_union_left _ (hS.inside h).2⟩
    · exact ⟨mem_union_left _ hu, mem_union_right _ (List.mem_toFinset.2 hwq)⟩
    · exact ⟨mem_union_right _ (List.mem_toFinset.2 (q.dart_fst_mem_support_of_mem_darts hd)),
        mem_union_right _ (List.mem_toFinset.2 (q.dart_snd_mem_support_of_mem_darts hd))⟩
  · intro x hx y hy
    exact (hreach x hx).2.trans (hreach y hy).1
  · apply card_lt_card
    refine ⟨subset_union_left, fun h => hw ?_⟩
    have := h (mem_union_right _ (List.mem_toFinset.2 hwq))
    exact this

omit [Fintype V] in
/-- **Robbins' theorem**: a finite connected graph without bridges has a strongly connected
orientation. -/
theorem exists_stronglyConnected_orientation [Finite V] (hconn : G.Connected)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ D : V → V → Prop, IsOrientation G D ∧ StronglyConnected D := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v0⟩ := hconn.nonempty
  have : Nonempty V := ⟨v0⟩
  set P : ℕ → Prop := fun n => ∃ S D, Good G S D ∧ S.Nonempty ∧ #S = n with hP
  have hP1 : P 1 := by
    refine ⟨{v0}, fun _ _ => False, ⟨⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩,
      fun _ _ h => h.elim, ?_⟩, singleton_nonempty _, card_singleton _⟩
    intro x hx y hy
    rw [mem_singleton] at hx hy
    subst hx hy
    exact .refl
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨S, D, hS, hne, hSc⟩ := Nat.findGreatest_spec hcard hP1
  have hSu : S = univ := by
    by_contra hSu
    obtain ⟨S', D', hS', hlt⟩ := exists_extend hconn hbr hS hne hSu
    have hne' : S'.Nonempty := card_pos.1 (by omega)
    have := Nat.le_findGreatest (P := P) (card_le_univ S') ⟨S', D', hS', hne', rfl⟩
    omega
  subst hSu
  have hsc : StronglyConnected D := fun x y => hS.conn x (mem_univ _) y (mem_univ _)
  set e := Fintype.equivFin V
  refine ⟨fun x y => D x y ∨ (G.Adj x y ∧ ¬ D x y ∧ ¬ D y x ∧ e x < e y),
    ⟨⟨?_, ?_⟩, ?_⟩, fun x y => ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ (hsc x y)⟩
  · rintro x y (h | h)
    · exact hS.orient.adj h
    · exact h.1
  · rintro x y (h | h) (h' | h')
    · exact hS.orient.antisymm h h'
    · exact h'.2.2.1 h
    · exact h.2.2.1 h'
    · exact lt_asymm h.2.2.2 h'.2.2.2
  · intro x y hxy
    by_cases h1 : D x y
    · exact Or.inl (Or.inl h1)
    by_cases h2 : D y x
    · exact Or.inr (Or.inl h2)
    rcases lt_trichotomy (e x) (e y) with h | h | h
    · exact Or.inl (Or.inr ⟨hxy, h1, h2, h⟩)
    · exact absurd (e.injective h) hxy.ne
    · exact Or.inr (Or.inr ⟨hxy.symm, h2, h1, h⟩)

omit [Fintype V] in
/-- **Robbins' theorem** (iff form): a finite nonempty graph has a strongly connected orientation
iff it is connected and has no bridges. -/
theorem exists_stronglyConnected_orientation_iff [Finite V] [Nonempty V] :
    (∃ D : V → V → Prop, IsOrientation G D ∧ StronglyConnected D) ↔
      G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  constructor
  · rintro ⟨D, hD, hsc⟩
    exact ⟨⟨preconnected_of_stronglyConnected hD.toIsPartialOrientation hsc⟩,
      fun e he => not_isBridge_of_stronglyConnected hD hsc he⟩
  · rintro ⟨hconn, hbr⟩
    exact exists_stronglyConnected_orientation hconn hbr

end Robbins
