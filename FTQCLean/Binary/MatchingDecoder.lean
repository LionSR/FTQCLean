/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.CycleGeneration
import FTQCLean.Binary.EdmondsMatching

/-!
# Minimum-weight matching decoding on graphs with open vertices

Gottesman's §17.2.1 decodes a surface code by pairing up its defects: a `Z` error is a chain of
edges, its defects are the checked vertices at which it has odd degree, and a chain with a given
set of defects connects them in pairs, or, on a surface with rough boundaries, connects some of
them to the boundary. The decoder looks for a pairing of least total length and routes it along
shortest paths. This file proves the two directions of that correspondence on an arbitrary
finite graph with open vertices, in the model of `FTQCLean.Binary.Peeling`.

## The model

Edge `e` joins `(ends e).1` and `(ends e).2`; the open vertices `O` (the collapsed rough
boundaries) carry no check. The syndrome of a chain `w : E → F2` is its relative boundary
`relBd ends O w`. Distances are measured in the graph of all edges: `pairDist ends a b` is the
graph distance, and `Fintype.card E + 1` (more than any chain weighs) when `b` cannot be reached
from `a`; `openDist ends O a` is the distance from `a` to the nearest open vertex, with the same
convention. A *pairing* of the defects of a syndrome `σ` is a matching `P` of the complete graph
on the defects `Defect σ`; the defects it leaves unmatched are sent to the boundary. Its cost is
`Edmonds.pairingCost`, the sum of the distances of its pairs and of the distances of the unmatched
defects to the boundary.

## Main results

* `exists_matching_le`: **chains to pairings.** Every chain `w` with syndrome `σ` gives a pairing
  of the defects of `σ` of cost at most the weight of `w`.
* `relBd_chainOf`, `hammingNorm_chainOf_le`: **pairings to chains.** A pairing of cost at most
  `|E|` is routed along shortest paths (`chainOf`) to a chain with syndrome `σ` and weight at most
  its cost.
* `pairDist_le_hammingNorm`: a chain whose boundary is `{a, b}` weighs at least the distance from
  `a` to `b`.

The reduction to maximum-weight matching is in `FTQCLean.Binary.MatchingDecoderReduction`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1 (pdftotext lines 16814–16912); E. Dennis, A. Kitaev, A. Landahl and J. Preskill,
*Topological quantum memory*, J. Math. Phys. 43 (2002), arXiv:quant-ph/0110143, §5.1.
-/

open Finset Edmonds Peeling

namespace MatchingDecoder

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-! ### Distances -/

open Classical in
/-- The distance from `a` to `b` in the graph of all edges, and `|E| + 1` if `b` cannot be
reached from `a` (Gottesman §17.2.1: "the length of the shortest chain connecting `v` and
`w`"). -/
noncomputable def pairDist (a b : V) : ℕ :=
  if (LabelledCycles.graph ends univ).Reachable a b then (LabelledCycles.graph ends univ).dist a b
  else Fintype.card E + 1

/-- The distance from `a` to the nearest open vertex, and `|E| + 1` if no open vertex can be
reached (Gottesman §17.2.1: "the minimum distance between the defect and a rough boundary"). -/
noncomputable def openDist (a : V) : ℕ :=
  (univ.filter O).fold min (Fintype.card E + 1) (pairDist ends a)

variable {ends O}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The graph distance is symmetric. -/
theorem pairDist_comm (a b : V) : pairDist ends a b = pairDist ends b a := by
  unfold pairDist
  by_cases h : (LabelledCycles.graph ends univ).Reachable a b
  · rw [ite_eq_left h, ite_eq_left h.symm, SimpleGraph.dist_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A path in the graph of a set of edges `X` is at most `|X|` long: its steps use distinct
edges of the graph, each the footprint of an edge of `X`. -/
theorem length_le_card {X : Finset E} {a b : V} {q : (LabelledCycles.graph ends X).Walk a b}
    (hq : q.IsPath) : q.length ≤ X.card := by
  classical
  rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hq.edges_nodup]
  refine (card_le_card fun e he => ?_).trans (card_image_le (f := LabelledCycles.footprint ends))
  have he' := q.edges_subset_edgeSet (List.mem_toFinset.1 he)
  induction e using Sym2.ind with
  | mk x y =>
    obtain ⟨-, i, hi, hfp⟩ := he'
    exact mem_image.2 ⟨i, hi, hfp⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The graph of a set of edges is a subgraph of the graph of all edges. -/
theorem graph_le_univ (X : Finset E) :
    LabelledCycles.graph ends X ≤ LabelledCycles.graph ends univ :=
  fun _ _ ⟨hne, i, _, hi⟩ => ⟨hne, i, mem_univ i, hi⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- If `b` can be reached from `a` inside `X`, the distance from `a` to `b` is at most `|X|`. -/
theorem pairDist_le_card {X : Finset E} {a b : V}
    (h : (LabelledCycles.graph ends X).Reachable a b) : pairDist ends a b ≤ X.card := by
  classical
  obtain ⟨q⟩ := h
  have hr := (SimpleGraph.Walk.reachable q).mono (graph_le_univ X)
  unfold pairDist
  rw [ite_eq_left hr]
  exact (q.reachable.dist_anti (graph_le_univ X)).trans
    ((SimpleGraph.dist_le q.bypass).trans (length_le_card q.bypass_isPath))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Every distance is at most `|E| + 1`. -/
theorem pairDist_le (a b : V) : pairDist ends a b ≤ Fintype.card E + 1 := by
  by_cases h : (LabelledCycles.graph ends univ).Reachable a b
  · exact (pairDist_le_card h).trans (by rw [card_univ]; omega)
  · classical
    unfold pairDist
    rw [ite_eq_right h]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- A distance below the penalty `|E| + 1` is attained by a path (§17.2.1 distances). -/
theorem reachable_of_pairDist_lt {a b : V} (h : pairDist ends a b < Fintype.card E + 1) :
    (LabelledCycles.graph ends univ).Reachable a b := by
  classical
  unfold pairDist at h
  split_ifs at h with hr
  · exact hr
  · omega

omit [Fintype V] [DecidableEq E] in
/-- **A chain with boundary `{a, b}` weighs at least the distance from `a` to `b`.** Its support
connects `a` to `b`, since the component of `a` in the graph of the support carries an even
number of vertices of the boundary. -/
theorem pairDist_le_hammingNorm [Finite V] {p : E → F2} {a b : V}
    (hp : bd ends p = EndpointPairing.mark a b) : pairDist ends a b ≤ hammingNorm p := by
  classical
  have := Fintype.ofFinite V
  set X := univ.filter fun e => p e ≠ 0 with hX
  have hpX : p ∈ supp X := fun e he => by simpa [hX] using he
  have hreach : (LabelledCycles.graph ends X).Reachable a b := by
    by_contra hab
    have h := components_of_realisable (ends := ends) (O := fun _ => False) hpX a (fun _ _ h => h)
    change ∑ v ∈ _, bd ends p v = 0 at h
    rw [hp, sum_mark] at h
    have ha : a ∈ univ.filter ((LabelledCycles.graph ends X).Reachable a) :=
      mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl a⟩
    have hb : b ∉ univ.filter ((LabelledCycles.graph ends X).Reachable a) := fun h' =>
      hab (mem_filter.1 h').2
    rw [ite_eq_left ha, ite_eq_right hb] at h
    exact one_ne_zero h
  exact pairDist_le_card hreach

omit [DecidableEq V] [DecidableEq E] in
/-- The distance to the nearest open vertex is at most the distance to any open vertex. -/
theorem openDist_le {a o : V} (ho : O o) : openDist ends O a ≤ pairDist ends a o :=
  (fold_min_le _).2 (Or.inr ⟨o, mem_filter.2 ⟨mem_univ _, ho⟩, le_rfl⟩)

omit [DecidableEq V] [DecidableEq E] in
/-- A distance to the boundary below `|E| + 1` is attained at some open vertex (§17.2.1,
"the closest rough boundary"). -/
theorem exists_open_of_openDist_lt {a : V} (h : openDist ends O a < Fintype.card E + 1) :
    ∃ o, O o ∧ pairDist ends a o ≤ openDist ends O a := by
  rcases (fold_min_le _).1 (le_refl (openDist ends O a)) with h' | ⟨o, ho, h'⟩
  · exact absurd h (not_lt.2 h')
  · exact ⟨o, (mem_filter.1 ho).2, h'⟩

omit [DecidableEq V] [DecidableEq E] in
/-- Every distance to the boundary is at most `|E| + 1`. -/
theorem openDist_le_card (a : V) : openDist ends O a ≤ Fintype.card E + 1 :=
  (fold_min_le _).2 (Or.inl le_rfl)

/-! ### Shortest paths -/

variable (ends O)

open Classical in
/-- A chain of weight at most the distance with boundary `{a, b}`, routed along a shortest path,
or `0` if `b` cannot be reached from `a`. -/
noncomputable def pathVec (a b : V) : E → F2 :=
  if h : (LabelledCycles.graph ends univ).Reachable a b then (exists_pathVec h).choose else 0

open Classical in
/-- A nearest open vertex to `a`, if one can be reached, and `a` otherwise. -/
noncomputable def nearestOpen (a : V) : V :=
  if h : ∃ o, O o ∧ pairDist ends a o ≤ openDist ends O a then h.choose else a

variable {ends O}

omit [Fintype V] [DecidableEq E] in
/-- The routed path from `a` to a reachable `b` has boundary `{a, b}` (§17.2.1, "a path
connecting the primal defects"). -/
theorem bd_pathVec {a b : V} (h : (LabelledCycles.graph ends univ).Reachable a b) :
    bd ends (pathVec ends a b) = EndpointPairing.mark a b := by
  classical
  unfold pathVec
  rw [dite_eq_left h]
  exact (exists_pathVec h).choose_spec.2.1

omit [Fintype V] [DecidableEq E] in
/-- The routed path from `a` to `b` weighs at most the distance (§17.2.1, "a path of minimal
length"). -/
theorem hammingNorm_pathVec_le (a b : V) : hammingNorm (pathVec ends a b) ≤ pairDist ends a b := by
  classical
  unfold pathVec
  split_ifs with h
  · unfold pairDist
    rw [ite_eq_left h]
    exact (exists_pathVec h).choose_spec.2.2
  · simp

omit [DecidableEq V] [DecidableEq E] in
/-- If an open vertex can be reached from `a`, `nearestOpen` is open and nearest to `a`. -/
theorem nearestOpen_spec {a : V} (h : openDist ends O a < Fintype.card E + 1) :
    O (nearestOpen ends O a) ∧ pairDist ends a (nearestOpen ends O a) ≤ openDist ends O a := by
  classical
  have hex := exists_open_of_openDist_lt h
  unfold nearestOpen
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-! ### Defects and pairings -/

variable (ends O)

/-- The defects of a syndrome `σ`: the vertices where it is nonzero. -/
abbrev Defect (σ : V → F2) : Type _ := {v : V // σ v ≠ 0}

/-- The distance between two defects, on unordered pairs. -/
noncomputable def defectDist (σ : V → F2) : Sym2 (Defect σ) → ℚ :=
  Sym2.lift ⟨fun a b => (pairDist ends a.val b.val : ℚ), fun a b => by
    dsimp only
    rw [pairDist_comm]⟩

/-- The distance from a defect to the nearest open vertex. -/
noncomputable def defectBdist (σ : V → F2) (a : Defect σ) : ℚ := openDist ends O a.val

variable {ends O}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- The distance between two defects is their graph distance. -/
@[simp] theorem defectDist_mk (σ : V → F2) (a b : Defect σ) :
    defectDist ends σ s(a, b) = pairDist ends a.val b.val := rfl

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Distances between defects are nonnegative. -/
theorem defectDist_nonneg (σ : V → F2) (e : Sym2 (Defect σ)) : 0 ≤ defectDist ends σ e := by
  induction e using Sym2.ind with
  | mk a b => simp

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- Distances between defects are at most `|E| + 1`. -/
theorem defectDist_le (σ : V → F2) (e : Sym2 (Defect σ)) :
    defectDist ends σ e ≤ Fintype.card E + 1 := by
  induction e using Sym2.ind with
  | mk a b => simpa using (Nat.cast_le (α := ℚ)).2 (pairDist_le (ends := ends) a.val b.val)

omit [DecidableEq E] in
/-- Removing from `w` a vector supported in its support removes its weight. -/
theorem hammingNorm_add_of_mem_supp {w p : E → F2} (hp : p ∈ supp (univ.filter fun e => w e ≠ 0)) :
    hammingNorm (w + p) + hammingNorm p = hammingNorm w := by
  classical
  have key : ∀ e, ((w + p) e ≠ 0 ↔ w e ≠ 0 ∧ ¬ p e ≠ 0) ∧ (p e ≠ 0 ↔ w e ≠ 0 ∧ p e ≠ 0) := by
    intro e
    have hpe : w e = 0 → p e = 0 := fun h => hp e (by simp [h])
    rcases F2.eq_zero_or_eq_one (w e) with h1 | h1 <;>
      rcases F2.eq_zero_or_eq_one (p e) with h2 | h2
    · simp [h1, h2]
    · exact absurd (hpe h1) (by rw [h2]; exact one_ne_zero)
    · simp [h1, h2]
    · simp [h1, h2, F2.add_self]
  unfold hammingNorm
  rw [← card_filter_add_card_filter_not (s := univ.filter fun e => w e ≠ 0)
    (fun e => p e ≠ 0), filter_filter, filter_filter, add_comm]
  have e1 : (univ.filter fun e => (w + p) e ≠ 0) = univ.filter fun e => w e ≠ 0 ∧ ¬ p e ≠ 0 :=
    filter_congr fun e _ => (key e).1
  have e2 : (univ.filter fun e => p e ≠ 0) = univ.filter fun e => w e ≠ 0 ∧ p e ≠ 0 :=
    filter_congr fun e _ => (key e).2
  rw [e1, e2]

/-! ### Chains to pairings -/

omit [DecidableEq E] in
/-- The induction behind `exists_matching_le`: a chain `w` whose defects are the members `A` of
the defects of `σ` gives a matching inside `A` whose cost, with the unmatched members of `A` sent
to the boundary, is at most the weight of `w`. One step pairs a defect `t` with a vertex `u` of
odd degree in the same component of the support of `w` (another defect, or an open vertex) and
removes a path from `t` to `u` inside the support. -/
theorem exists_matching_aux (σ : V → F2) (n : ℕ) : ∀ w : E → F2, hammingNorm w = n →
    ∀ A : Finset (Defect σ), (∀ v : Defect σ, v ∈ A ↔ relBd ends O w v.val ≠ 0) →
    (∀ v, relBd ends O w v ≠ 0 → σ v ≠ 0) →
    ∃ P : Finset (Sym2 (Defect σ)), IsMatching completeEdges P ∧ cover P ⊆ A ∧
      weight (defectDist ends σ) P + ∑ u ∈ A \ cover P, defectBdist ends O σ u ≤
        hammingNorm w := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn A hA hsub
  rcases A.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨∅, IsMatching.empty _, by simp [cover], by simp [weight]⟩
  have htw : relBd ends O w t.val ≠ 0 := (hA t).1 ht
  have htO : ¬ O t.val := fun h => htw (relBd_apply_of_open _ _ _ h)
  have htb : bd ends w t.val ≠ 0 := by rwa [relBd_eq_ite, ite_eq_right htO] at htw
  set X := univ.filter fun e => w e ≠ 0 with hX
  have hwX : w ∈ supp X := fun e he => by simpa [hX] using he
  -- a second vertex of odd degree in the component of `t`
  obtain ⟨u, hut, hub, hreach⟩ : ∃ u, u ≠ t.val ∧ bd ends w u ≠ 0 ∧
      (LabelledCycles.graph ends X).Reachable t.val u := by
    by_contra hno
    push Not at hno
    have h := components_of_realisable (ends := ends) (O := fun _ => False) hwX t.val
      (fun _ _ h => h)
    change ∑ v ∈ _, bd ends w v = 0 at h
    rw [Finset.sum_eq_single t.val] at h
    · exact htb h
    · intro v hv hvt
      by_contra hne
      exact hno v hvt hne (mem_filter.1 hv).2
    · intro h'
      exact absurd (mem_filter.2 ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩) h'
  obtain ⟨p, hpX, hpbd⟩ := bd_of_reachable hreach
  have hcount := hammingNorm_add_of_mem_supp hpX
  have hpd : pairDist ends t.val u ≤ hammingNorm p := pairDist_le_hammingNorm hpbd
  have hp0 : 0 < hammingNorm p := by
    rw [hammingNorm_pos_iff]
    rintro rfl
    have := congrFun hpbd t.val
    simp [EndpointPairing.mark, Ne.symm hut] at this
  have hrel : ∀ v, relBd ends O (w + p) v =
      relBd ends O w v + if O v then 0 else EndpointPairing.mark t.val u v := by
    intro v
    rw [map_add, Pi.add_apply, relBd_eq_ite (z := p), hpbd]
  have htw1 : relBd ends O w t.val = 1 := F2.eq_one_of_ne_zero htw
  have hlt : hammingNorm (w + p) < n := by omega
  by_cases huO : O u
  · -- `t` is sent to the boundary through the open vertex `u`
    obtain ⟨P, hP, hPA, hcost⟩ := ih _ hlt (w + p) rfl (A.erase t) (fun v => by
      rw [mem_erase, hA, hrel]
      by_cases hvt : v = t
      · subst hvt
        simp [htO, htw1, EndpointPairing.mark, Ne.symm hut, F2.add_self]
      · have hv : v.val ≠ t.val := fun h => hvt (Subtype.ext h)
        by_cases hvu : v.val = u
        · simp [hvt, hvu, huO]
        · simp [hvt, EndpointPairing.mark, hv, hvu]) (fun v hv => by
      rw [hrel] at hv
      by_cases hvt : v = t.val
      · subst hvt
        simp [htO, htw1, EndpointPairing.mark, Ne.symm hut, F2.add_self] at hv
      · by_cases hvu : v = u
        · subst hvu; simp only [huO, ite_true, add_zero] at hv; exact hsub _ hv
        · simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, hvt, hvu, ite_false,
            add_zero, ite_self] at hv
          exact hsub _ hv)
    have htP : t ∉ cover P := fun h => by simpa using hPA h
    refine ⟨P, hP, hPA.trans (erase_subset _ _), ?_⟩
    have hdiff : A \ cover P = insert t (A.erase t \ cover P) := by
      ext v
      by_cases hvt : v = t
      · subst hvt; simp [ht, htP]
      · simp [hvt]
    rw [hdiff, sum_insert (by simp)]
    have h1 : defectBdist ends O σ t ≤ hammingNorm p := by
      unfold defectBdist
      exact_mod_cast (openDist_le huO).trans hpd
    have : (hammingNorm w : ℚ) = hammingNorm (w + p) + hammingNorm p := by
      exact_mod_cast hcount.symm
    linarith
  · -- `t` is paired with the defect `u`
    have huw : relBd ends O w u ≠ 0 := by rwa [relBd_eq_ite, ite_eq_right huO]
    set u' : Defect σ := ⟨u, hsub u huw⟩
    have hu'A : u' ∈ A := (hA u').2 huw
    have hu't : u' ≠ t := fun h => hut (congrArg Subtype.val h)
    have huw1 : relBd ends O w u = 1 := F2.eq_one_of_ne_zero huw
    obtain ⟨P, hP, hPA, hcost⟩ := ih _ hlt (w + p) rfl ((A.erase t).erase u') (fun v => by
      rw [mem_erase, mem_erase, hA, hrel]
      by_cases hvt : v = t
      · subst hvt
        simp [htO, htw1, EndpointPairing.mark, Ne.symm hut, F2.add_self, Ne.symm hu't]
      · by_cases hvu : v = u'
        · subst hvu
          simp [huO, huw1, EndpointPairing.mark, hut, F2.add_self, u']
        · have hv : v.val ≠ t.val := fun h => hvt (Subtype.ext h)
          have hv' : v.val ≠ u := fun h => hvu (Subtype.ext h)
          simp [hvt, hvu, EndpointPairing.mark, hv, hv']) (fun v hv => by
      rw [hrel] at hv
      by_cases hvt : v = t.val
      · subst hvt
        simp [htO, htw1, EndpointPairing.mark, Ne.symm hut, F2.add_self] at hv
      · by_cases hvu : v = u
        · subst hvu
          simp [huO, huw1, EndpointPairing.mark, hut, F2.add_self] at hv
        · simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, hvt, hvu, ite_false,
            add_zero, ite_self] at hv
          exact hsub _ hv)
    have htP : t ∉ cover P := fun h => by simpa using (mem_erase.1 (hPA h)).2
    have huP : u' ∉ cover P := fun h => by simpa using hPA h
    have hedge : s(t, u') ∈ (completeEdges : Finset (Sym2 (Defect σ))) :=
      mem_filter.2 ⟨mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact Ne.symm hu't⟩
    have hnot : s(t, u') ∉ P := fun h => htP (mem_cover.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
    refine ⟨insert s(t, u') P, hP.insert htP huP hedge, ?_, ?_⟩
    · rw [cover_insert]
      refine insert_subset ht (insert_subset hu'A ?_)
      exact hPA.trans ((erase_subset _ _).trans (erase_subset _ _))
    · have hdiff : A \ cover (insert s(t, u') P) = (A.erase t).erase u' \ cover P := by
        ext v
        rw [cover_insert]
        by_cases hvt : v = t
        · subst hvt; simp
        · by_cases hvu : v = u'
          · subst hvu; simp
          · simp [hvt, hvu]
      rw [hdiff, weight, sum_insert hnot, defectDist_mk]
      have h1 : (pairDist ends t.val u : ℚ) ≤ hammingNorm p := by exact_mod_cast hpd
      have : (hammingNorm w : ℚ) = hammingNorm (w + p) + hammingNorm p := by
        exact_mod_cast hcount.symm
      rw [weight] at hcost
      change (pairDist ends t.val u : ℚ) + _ + _ ≤ _
      linarith

omit [DecidableEq E] in
/-- **Chains to pairings** (Gottesman §17.2.1, "all errors consistent with a given syndrome pair
up the defects"). Every chain `w` with syndrome `σ` gives a pairing of the defects of `σ`, the
unmatched ones being sent to the boundary, whose cost is at most the weight of `w`. -/
theorem exists_matching_le {σ : V → F2} {w : E → F2} (hw : relBd ends O w = σ) :
    ∃ P : Finset (Sym2 (Defect σ)), IsMatching completeEdges P ∧
      pairingCost (defectDist ends σ) (defectBdist ends O σ) P ≤ hammingNorm w := by
  subst hw
  obtain ⟨P, hP, -, hcost⟩ := exists_matching_aux (ends := ends) (O := O) (relBd ends O w) _ w
    rfl univ (by simp) (fun _ h => h)
  exact ⟨P, hP, hcost⟩

/-! ### Pairings to chains -/

variable (ends O) in
/-- **The chain routed along a pairing.** Each pair of `P` is joined by a shortest path, and
each defect left unmatched by a shortest path to a nearest open vertex. -/
noncomputable def chainOf {σ : V → F2} (P : Finset (Sym2 (Defect σ))) : E → F2 :=
  ∑ e ∈ P, pathVec ends e.out.1.val e.out.2.val +
    ∑ u ∈ univ \ cover P, pathVec ends u.val (nearestOpen ends O u.val)

omit [DecidableEq E] in
/-- The weight of a sum of chains is at most the sum of their weights. -/
theorem hammingNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → E → F2) :
    hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hammingNorm_add_le _ _).trans (by omega)

omit [DecidableEq E] in
/-- A pairing of cost at most `|E|` uses only pairs at finite distance and defects with a
reachable open vertex. -/
theorem lt_of_pairingCost_lt {σ : V → F2} {P : Finset (Sym2 (Defect σ))}
    (hc : pairingCost (defectDist ends σ) (defectBdist ends O σ) P < Fintype.card E + 1) :
    (∀ e ∈ P, pairDist ends e.out.1.val e.out.2.val < Fintype.card E + 1) ∧
      ∀ u ∈ univ \ cover P, openDist ends O u.val < Fintype.card E + 1 := by
  have hb0 : ∀ u, 0 ≤ defectBdist ends O σ u := fun u => by simp [defectBdist]
  have hw0 : 0 ≤ weight (defectDist ends σ) P := sum_nonneg fun e _ => defectDist_nonneg σ e
  have hs0 : 0 ≤ ∑ u ∈ univ \ cover P, defectBdist ends O σ u := sum_nonneg fun u _ => hb0 u
  refine ⟨fun e he => ?_, fun u hu => ?_⟩
  · have h1 : defectDist ends σ e ≤ weight (defectDist ends σ) P :=
      single_le_sum (fun f _ => defectDist_nonneg σ f) he
    have h2 : defectDist ends σ e = pairDist ends e.out.1.val e.out.2.val := by
      conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
      rfl
    unfold pairingCost at hc
    exact_mod_cast (show (pairDist ends e.out.1.val e.out.2.val : ℚ) < Fintype.card E + 1 by
      linarith)
  · have h1 : defectBdist ends O σ u ≤ ∑ u ∈ univ \ cover P, defectBdist ends O σ u :=
      single_le_sum (fun f _ => hb0 f) hu
    unfold pairingCost at hc
    unfold defectBdist at h1 hc hs0
    exact_mod_cast (show (openDist ends O u.val : ℚ) < Fintype.card E + 1 by linarith)

omit [DecidableEq E] in
/-- **Pairings to chains, weight** (Gottesman §17.2.1, "the weight of the `Z` Pauli error is the
sum of the lengths of the chains connecting pairs of defects"). The chain routed along a pairing
of cost at most `|E|` weighs at most its cost. -/
theorem hammingNorm_chainOf_le {σ : V → F2} {P : Finset (Sym2 (Defect σ))}
    (hc : pairingCost (defectDist ends σ) (defectBdist ends O σ) P < Fintype.card E + 1) :
    (hammingNorm (chainOf ends O P) : ℚ) ≤
      pairingCost (defectDist ends σ) (defectBdist ends O σ) P := by
  obtain ⟨hP, hU⟩ := lt_of_pairingCost_lt hc
  have h1 : hammingNorm (chainOf ends O P) ≤
      ∑ e ∈ P, pairDist ends e.out.1.val e.out.2.val +
        ∑ u ∈ univ \ cover P, openDist ends O u.val := by
    refine (hammingNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (hammingNorm_sum_le _ _).trans (sum_le_sum fun e _ => hammingNorm_pathVec_le _ _)
    · refine (hammingNorm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
      exact (hammingNorm_pathVec_le _ _).trans (nearestOpen_spec (hU u hu)).2
  have h2 : ∀ e : Sym2 (Defect σ),
      defectDist ends σ e = pairDist ends e.out.1.val e.out.2.val := fun e => by
    conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
    rfl
  unfold pairingCost weight
  simp only [h2, defectBdist]
  exact_mod_cast h1

omit [Fintype E] [DecidableEq E] in
/-- Summing the two ends of every edge of a matching counts each matched vertex once. -/
theorem sum_out_add_out {σ : V → F2} {P : Finset (Sym2 (Defect σ))}
    (hP : IsMatching completeEdges P) {M : Type*} [AddCommMonoid M] (f : Defect σ → M) :
    ∑ e ∈ P, (f e.out.1 + f e.out.2) = ∑ d ∈ cover P, f d := by
  rw [cover, sum_biUnion hP.pairwiseDisjoint]
  refine sum_congr rfl fun e he => ?_
  have hne : e.out.1 ≠ e.out.2 := by
    intro h
    apply completeEdges_loopless e (hP.subset he)
    rw [← Sym2.mk_fst_out_snd_out e, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have : e.toFinset = {e.out.1, e.out.2} := by
    conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
    exact Sym2.toFinset_mk_eq
  rw [this, sum_pair hne]

omit [DecidableEq E] in
/-- **Pairings to chains, syndrome.** If `σ` vanishes on the open vertices, the chain routed
along a pairing of the defects of `σ` of cost at most `|E|` has syndrome `σ`. -/
theorem relBd_chainOf {σ : V → F2} (hσ : ∀ v, O v → σ v = 0) {P : Finset (Sym2 (Defect σ))}
    (hP : IsMatching completeEdges P)
    (hc : pairingCost (defectDist ends σ) (defectBdist ends O σ) P < Fintype.card E + 1) :
    relBd ends O (chainOf ends O P) = σ := by
  classical
  obtain ⟨hPd, hU⟩ := lt_of_pairingCost_lt hc
  set s : Defect σ → V → F2 := fun d => Pi.single d.val 1
  have hbd : bd ends (chainOf ends O P) = ∑ d, s d +
      ∑ u ∈ univ \ cover P, (Pi.single (nearestOpen ends O u.val) 1 : V → F2) := by
    rw [chainOf, map_add, map_sum, map_sum]
    rw [sum_congr rfl fun e he => bd_pathVec (reachable_of_pairDist_lt (hPd e he)),
      sum_congr rfl fun u hu => bd_pathVec (reachable_of_pairDist_lt
        (((nearestOpen_spec (hU u hu)).2).trans_lt (hU u hu)))]
    simp only [EndpointPairing.mark]
    rw [sum_out_add_out hP s, sum_add_distrib, ← add_assoc]
    congr 1
    rw [add_comm]
    exact sum_sdiff (subset_univ _)
  funext v
  rw [relBd_eq_ite]
  split_ifs with hv
  · exact (hσ v hv).symm
  rw [hbd, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  have h0 : ∑ u ∈ univ \ cover P, (Pi.single (nearestOpen ends O u.val) (1 : F2) : V → F2) v =
      0 := by
    refine sum_eq_zero fun u hu => ?_
    have hO := (nearestOpen_spec (hU u hu)).1
    have hne : v ≠ nearestOpen ends O u.val := fun h => hv (h ▸ hO)
    rw [Pi.single_apply, ite_eq_right hne]
  rw [h0, add_zero]
  by_cases hσv : σ v = 0
  · rw [hσv]
    refine sum_eq_zero fun d _ => ?_
    have : v ≠ d.val := fun h => d.property (h ▸ hσv)
    simp [s, this]
  · rw [sum_eq_single ⟨v, hσv⟩, F2.eq_one_of_ne_zero hσv]
    · simp [s]
    · intro d _ hd
      have : v ≠ d.val := fun h => hd (Subtype.ext h.symm)
      simp [s, this]
    · simp

end MatchingDecoder
