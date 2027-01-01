/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Decoder
import FTQCLean.Binary.Matching.Blossom.Termination

/-!
# Matching decoding with boundaries reduces to maximum-weight matching

Gottesman's §17.2.1 reduces minimum-weight decoding to a maximum-weight matching problem. With
`m` defects and rough boundaries it builds a graph on `2m` nodes: the `m` defects, pairwise
joined with weight `C - d`, and one virtual boundary node per defect, joined to that defect only
with weight `C - (distance to the boundary)`.

**Corrected (false-source, boundary graph):** that graph does not reduce decoding to matching.
On a path whose two ends are open, two defects at adjacent interior vertices are each one step
from the boundary; for every `C` larger than the distance between them, every maximum-weight
matching of the printed graph sends both defects to the boundary, at cost `2`, while the single
edge between them, of weight `1`, has the same syndrome (`printedBoundaryGraph_fails`). Joining
the virtual nodes to each other with weight `C` (`Edmonds.boundaryGraph`) restores the reduction:
every maximum-weight matching then gives a chain of minimum weight with the measured syndrome
(`chainOf_pullPairing_minimum`). Documented in
`docs/paper-gaps/gottesman_boundary_matching.tex`.

## Main results

* `chainOf_pullPairing_minimum`: **the corrected reduction**, on any finite graph with open
  vertices, for `C > m (|E| + 1)` with `m` the number of defects.
* `chainOf_minimum_of_isMaxWeight_complete`: without open vertices, the virtual nodes can be
  dropped: every maximum-weight matching of the complete defect graph with weights `C - d`, `C`
  larger than every distance between defects, gives a chain of minimum weight.
* `chainOf_blossom_minimum`: every terminal run of Edmonds' algorithm (`Blossom.algorithm_correct`)
  on the corrected graph gives a chain of minimum weight.
* `printedBoundaryGraph_fails`: the counterexample to the printed graph.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1 (pdftotext lines 16870–16912, Figure 17.14); E. Dennis, A. Kitaev, A. Landahl and
J. Preskill, arXiv:quant-ph/0110143, §5.1 ("using standard algorithms").
-/

open Finset Edmonds Peeling

namespace MatchingDecoder

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [DecidableEq E] in
/-- A chain weighs at most `|E|`, less than the penalty `|E| + 1` of an unreachable pair. -/
theorem hammingNorm_lt_card_succ (w : E → F2) : (hammingNorm w : ℚ) < Fintype.card E + 1 := by
  have : hammingNorm w ≤ Fintype.card E := hammingNorm_le_card_fintype
  exact_mod_cast Nat.lt_succ_of_le this

omit [DecidableEq E] in
/-- **The corrected reduction of §17.2.1.** Let `σ` be the syndrome of some chain and `C` larger
than `m (|E| + 1)`, with `m` the number of defects. On the graph with the defects, one virtual
boundary node per defect and the virtual nodes pairwise joined (`Edmonds.boundaryGraph`), with
weights `C` minus the distance between defects, `C` minus the distance from a defect to the
boundary, and `C` between virtual nodes, every maximum-weight matching gives, routed along
shortest paths, a chain with syndrome `σ` of minimum weight among all chains with syndrome `σ`.
The printed graph joins each virtual node to its own defect only and fails
(`printedBoundaryGraph_fails`). -/
theorem chainOf_pullPairing_minimum {σ : V → F2} {w₀ : E → F2} (hw₀ : relBd ends O w₀ = σ)
    {C : ℚ} (hC : Fintype.card (Defect σ) * ((Fintype.card E : ℚ) + 1) < C)
    {M : Finset (Sym2 (Defect σ ⊕ Defect σ))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist ends σ) (defectBdist ends O σ) e) M) :
    relBd ends O (chainOf ends O (pullPairing M)) = σ ∧
      ∀ w, relBd ends O w = σ →
        hammingNorm (chainOf ends O (pullPairing M)) ≤ hammingNorm w := by
  have hmin := fun P (hP : IsMatching completeEdges P) =>
    boundary_maxWeight_minPairing (defectDist_nonneg σ)
      (fun u => by simp [defectBdist]) (defectDist_le σ)
      (fun u => by
        simpa [defectBdist] using (Nat.cast_le (α := ℚ)).2 (openDist_le_card (ends := ends)
          (O := O) u.val))
      (by positivity) hC hM P hP
  have hle : ∀ w, relBd ends O w = σ →
      pairingCost (defectDist ends σ) (defectBdist ends O σ) (pullPairing M) ≤
        hammingNorm w := fun w hw => by
    obtain ⟨P, hP, hc⟩ := exists_matching_le hw
    exact (hmin P hP).trans hc
  have hlt := (hle w₀ hw₀).trans_lt (hammingNorm_lt_card_succ w₀)
  have hσ : ∀ v, O v → σ v = 0 := fun v hv => hw₀ ▸ relBd_apply_of_open _ _ _ hv
  refine ⟨relBd_chainOf hσ (pullPairing_isMatching hM.1) hlt, fun w hw => ?_⟩
  exact_mod_cast (hammingNorm_chainOf_le hlt).trans (hle w hw)

omit [DecidableEq V] [DecidableEq E] in
/-- Without open vertices, no defect can be sent to the boundary. -/
theorem openDist_of_forall_not (hO : ∀ v, ¬ O v) (a : V) :
    openDist ends O a = Fintype.card E + 1 := by
  have : univ.filter O = ∅ := filter_false_of_mem fun v _ => hO v
  rw [openDist, this, fold_empty]

omit [DecidableEq E] in
/-- Without open vertices, a pairing cheaper than `|E| + 1` is perfect, and its cost is the sum
of the distances of its pairs. -/
theorem isPerfect_of_pairingCost_lt (hO : ∀ v, ¬ O v) {σ : V → F2}
    {P : Finset (Sym2 (Defect σ))} (hP : IsMatching completeEdges P)
    (hc : pairingCost (defectDist ends σ) (defectBdist ends O σ) P < Fintype.card E + 1) :
    IsPerfect completeEdges P ∧
      pairingCost (defectDist ends σ) (defectBdist ends O σ) P = weight (defectDist ends σ) P := by
  have hcov : cover P = univ := by
    by_contra hne
    obtain ⟨u, hu⟩ : ∃ u, u ∈ univ \ cover P := by
      by_contra hno
      push Not at hno
      exact hne (eq_univ_of_forall fun u => by simpa using hno u)
    have := (lt_of_pairingCost_lt hc).2 u hu
    rw [openDist_of_forall_not hO] at this
    exact lt_irrefl _ this
  refine ⟨⟨hP, hcov⟩, ?_⟩
  rw [pairingCost, hcov, sdiff_self, bot_eq_empty, sum_empty, add_zero]

omit [DecidableEq E] in
/-- **The reduction of §17.2.1 without open vertices** (closed surfaces such as the torus). Let
`σ` be the syndrome of some chain and `C` larger than every distance between defects. Every
maximum-weight matching of the complete graph on the defects with weights `C - d` gives, routed
along shortest paths, a chain with syndrome `σ` of minimum weight among all chains with syndrome
`σ`. -/
theorem chainOf_minimum_of_isMaxWeight_complete (hO : ∀ v, ¬ O v) {σ : V → F2} {w₀ : E → F2}
    (hw₀ : relBd ends O w₀ = σ) {C : ℚ}
    (hC : ∀ e ∈ (completeEdges : Finset (Sym2 (Defect σ))), defectDist ends σ e < C)
    {M : Finset (Sym2 (Defect σ))}
    (hM : IsMaxWeight completeEdges (fun e => C - defectDist ends σ e) M) :
    relBd ends O (chainOf ends O M) = σ ∧
      ∀ w, relBd ends O w = σ → hammingNorm (chainOf ends O M) ≤ hammingNorm w := by
  -- the pairing of a chain is perfect
  have hperf : ∀ w, relBd ends O w = σ → ∃ P, IsPerfect completeEdges P ∧
      weight (defectDist ends σ) P ≤ hammingNorm w := fun w hw => by
    obtain ⟨P, hP, hc⟩ := exists_matching_le hw
    obtain ⟨hPP, heq⟩ := isPerfect_of_pairingCost_lt hO hP
      (hc.trans_lt (hammingNorm_lt_card_succ w))
    exact ⟨P, hPP, heq ▸ hc⟩
  obtain ⟨P₀, hP₀, -⟩ := hperf w₀ hw₀
  have heven : Even (Fintype.card (Defect σ)) := by
    rw [← (cover_eq_univ_iff completeEdges_loopless hP₀.1).1 hP₀.2]
    exact even_two_mul _
  obtain ⟨hMP, hmin⟩ := (isMaxWeight_complete_iff_minCost heven hC M).1 hM
  have hcost : pairingCost (defectDist ends σ) (defectBdist ends O σ) M =
      weight (defectDist ends σ) M := by
    rw [pairingCost, hMP.2, sdiff_self, bot_eq_empty, sum_empty, add_zero]
  have hle : ∀ w, relBd ends O w = σ →
      pairingCost (defectDist ends σ) (defectBdist ends O σ) M ≤ hammingNorm w := fun w hw => by
    obtain ⟨P, hP, hc⟩ := hperf w hw
    exact hcost ▸ (hmin P hP).trans hc
  have hlt := (hle w₀ hw₀).trans_lt (hammingNorm_lt_card_succ w₀)
  have hσ : ∀ v, O v → σ v = 0 := fun v hv => absurd hv (hO v)
  refine ⟨relBd_chainOf hσ hMP.1 hlt, fun w hw => ?_⟩
  exact_mod_cast (hammingNorm_chainOf_le hlt).trans (hle w hw)

omit [DecidableEq E] in
/-- **Decoding by Edmonds' algorithm** (§17.2.1–§17.2.2, Algorithm 17.6). Run the blossom
algorithm on the corrected boundary graph with the weights of `chainOf_pullPairing_minimum`,
from any root. Every run that stops returns a matching whose chain, routed along shortest paths,
has syndrome `σ` and minimum weight among all chains with syndrome `σ`. -/
theorem chainOf_blossom_minimum {σ : V → F2} {w₀ : E → F2} (hw₀ : relBd ends O w₀ = σ)
    {C : ℚ} (hC : Fintype.card (Defect σ) * ((Fintype.card E : ℚ) + 1) < C)
    (r : Defect σ ⊕ Defect σ) {τ : Blossom.State (Defect σ ⊕ Defect σ)}
    (hrun : Relation.ReflTransGen (Blossom.Step boundaryGraph
      (fun e => C - boundaryCost (defectDist ends σ) (defectBdist ends O σ) e))
      (Blossom.init boundaryGraph
        (fun e => C - boundaryCost (defectDist ends σ) (defectBdist ends O σ) e) r) τ)
    (hterm : ∀ ρ, ¬ Blossom.Step boundaryGraph
      (fun e => C - boundaryCost (defectDist ends σ) (defectBdist ends O σ) e) τ ρ) :
    relBd ends O (chainOf ends O (pullPairing τ.M)) = σ ∧
      ∀ w, relBd ends O w = σ →
        hammingNorm (chainOf ends O (pullPairing τ.M)) ≤ hammingNorm w :=
  chainOf_pullPairing_minimum hw₀ hC
    ((Blossom.algorithm_correct boundaryGraph_loopless r).2.2 τ hrun hterm).1

/-! ### The printed boundary graph -/

section Printed

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **The boundary graph printed in §17.2.1** (lines 16897–16910): the defects (`inl`) are
pairwise joined, and each defect is joined to its own virtual boundary node (`inr`) only. -/
def printedBoundaryGraph : Finset (Sym2 (D ⊕ D)) :=
  completeEdges.image (Sym2.map Sum.inl) ∪ univ.image twin

/-- The path `0 — 1 — 2 — 3`: edge `i` joins `i` and `i + 1`. -/
def pathEnds (i : Fin 3) : Fin 4 × Fin 4 := (i.castSucc, i.succ)

/-- The two ends `0` and `3` of the path are open (rough boundary). -/
def pathOpen (v : Fin 4) : Prop := v = 0 ∨ v = 3

/-- Openness of a vertex of the path is decidable. -/
instance instDecidablePredPathOpen : DecidablePred pathOpen := fun v => by
  unfold pathOpen; infer_instance

/-- The syndrome of the middle edge: defects at the interior vertices `1` and `2`. -/
noncomputable def pathSyndrome : Fin 4 → F2 := relBd pathEnds pathOpen (Pi.single 1 1)

/-- The defects of the middle edge of the path are its two ends `1` and `2`. -/
theorem pathSyndrome_ne_zero_iff (v : Fin 4) : pathSyndrome v ≠ 0 ↔ v = 1 ∨ v = 2 := by
  fin_cases v <;>
    simp [pathSyndrome, relBd_apply, pathOpen, EndpointPairing.mark,
      Pi.single_apply, pathEnds]

/-- Consecutive vertices of the path are adjacent in its graph. -/
theorem pathAdj {a b : Fin 4} (i : Fin 3) (h : pathEnds i = (a, b) ∨ pathEnds i = (b, a))
    (hab : a ≠ b) : (LabelledCycles.graph pathEnds univ).Adj a b := by
  refine ⟨hab, i, mem_univ _, ?_⟩
  unfold LabelledCycles.footprint
  rcases h with h | h <;> rw [h]
  exact Sym2.eq_swap

/-- Adjacent vertices of the path are at distance `1`. -/
theorem pairDist_path_of_adj {a b : Fin 4} (h : (LabelledCycles.graph pathEnds univ).Adj a b) :
    pairDist pathEnds a b = 1 := by
  classical
  unfold pairDist
  rw [ite_eq_left h.reachable]
  exact SimpleGraph.dist_eq_one_iff_adj.2 h

/-- Distinct vertices of the path are at distance at least `1`. -/
theorem one_le_pairDist_path {a b : Fin 4} (hab : a ≠ b) : 1 ≤ pairDist pathEnds a b := by
  classical
  unfold pairDist
  split_ifs with h
  · exact h.pos_dist_of_ne hab
  · omega

/-- The defect `1` is one step from the open end `0`. -/
theorem openDist_path_one : openDist pathEnds pathOpen 1 = 1 := by
  have h := openDist_le (ends := pathEnds) (O := pathOpen) (a := 1) (o := 0) (Or.inl rfl)
  rw [pairDist_path_of_adj (pathAdj (a := 1) (b := 0) 0 (by decide) (by decide))] at h
  refine le_antisymm h ((le_fold_min _).2 ⟨by simp, fun o ho => one_le_pairDist_path ?_⟩)
  rintro rfl
  simp [pathOpen] at ho

/-- The defect `2` is one step from the open end `3`. -/
theorem openDist_path_two : openDist pathEnds pathOpen 2 = 1 := by
  have h := openDist_le (ends := pathEnds) (O := pathOpen) (a := 2) (o := 3) (Or.inr rfl)
  rw [pairDist_path_of_adj (pathAdj (a := 2) (b := 3) 2 (by decide) (by decide))] at h
  refine le_antisymm h ((le_fold_min _).2 ⟨by simp, fun o ho => one_le_pairDist_path ?_⟩)
  rintro rfl
  simp [pathOpen] at ho

/-- **The printed boundary graph of §17.2.1 fails.** On the path `0 — 1 — 2 — 3` with open ends,
the middle edge has defects at `1` and `2`, at distance `1` from each other and from the
boundary. For every `C > 1` (every `C` larger than the distance between the defects), every
maximum-weight matching of the printed graph with the weights `C - d` pairs no two defects and
sends both to the boundary, at total cost `2`, although the middle edge alone, of weight `1`, has
the same syndrome. -/
theorem printedBoundaryGraph_fails {C : ℚ} (hC : 1 < C)
    {M : Finset (Sym2 (Defect pathSyndrome ⊕ Defect pathSyndrome))}
    (hM : IsMaxWeight printedBoundaryGraph (fun e => C - boundaryCost
      (defectDist pathEnds pathSyndrome) (defectBdist pathEnds pathOpen pathSyndrome) e) M) :
    pullPairing M = ∅ ∧
      pairingCost (defectDist pathEnds pathSyndrome)
        (defectBdist pathEnds pathOpen pathSyndrome) (pullPairing M) = 2 ∧
      relBd pathEnds pathOpen (Pi.single 1 1) = pathSyndrome ∧
      hammingNorm (Pi.single 1 1 : Fin 3 → F2) = 1 := by
  have ha : pathSyndrome 1 ≠ 0 := (pathSyndrome_ne_zero_iff 1).2 (Or.inl rfl)
  have hb : pathSyndrome 2 ≠ 0 := (pathSyndrome_ne_zero_iff 2).2 (Or.inr rfl)
  set a : Defect pathSyndrome := ⟨1, ha⟩
  set b : Defect pathSyndrome := ⟨2, hb⟩
  have hab : a ≠ b := fun h => by simp [a, b, Subtype.ext_iff] at h
  have hall : ∀ d : Defect pathSyndrome, d = a ∨ d = b := fun d => by
    rcases (pathSyndrome_ne_zero_iff d.val).1 d.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hdab : defectDist pathEnds pathSyndrome s(a, b) = 1 := by
    rw [defectDist_mk]
    exact_mod_cast pairDist_path_of_adj (pathAdj (a := 1) (b := 2) 1 (by decide) (by decide))
  have hba : defectBdist pathEnds pathOpen pathSyndrome a = 1 := by
    simp [defectBdist, a, openDist_path_one]
  have hbb : defectBdist pathEnds pathOpen pathSyndrome b = 1 := by
    simp [defectBdist, b, openDist_path_two]
  -- the only edge between defects
  have hcomplete : ∀ e ∈ (completeEdges : Finset (Sym2 (Defect pathSyndrome))), e = s(a, b) := by
    intro e he
    induction e using Sym2.ind with
    | mk x y =>
      have hxy : x ≠ y := fun h => (mem_filter.1 he).2 (Sym2.mk_isDiag_iff.2 h)
      rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
  have hpair : s(a, b) ∈ (completeEdges : Finset (Sym2 (Defect pathSyndrome))) :=
    mem_filter.2 ⟨mem_univ _, by rw [Sym2.mk_isDiag_iff]; exact hab⟩
  have hinl : s(Sum.inl a, Sum.inl b) ∉ M := by
    intro hin
    -- the matching is the pair alone
    have hsub : M ⊆ {s(Sum.inl a, Sum.inl b)} := by
      intro e he
      rw [mem_singleton]
      have heE := hM.1.subset he
      simp only [printedBoundaryGraph, mem_union, mem_image] at heE
      rcases heE with ⟨e₀, he₀, rfl⟩ | ⟨x, -, rfl⟩
      · rw [hcomplete e₀ he₀]; rfl
      · rcases hall x with rfl | rfl
        · exact hM.1.disjoint _ he _ hin (Sum.inl a) (Sym2.mem_mk_left _ _)
            (Sym2.mem_mk_left _ _)
        · exact hM.1.disjoint _ he _ hin (Sum.inl b) (Sym2.mem_mk_left _ _)
            (Sym2.mem_mk_right _ _)
    have hMeq : M = {s(Sum.inl a, Sum.inl b)} :=
      subset_antisymm hsub (singleton_subset_iff.2 hin)
    -- the two boundary edges form a heavier matching
    have htwins : IsMatching printedBoundaryGraph {twin a, twin b} := by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · simp only [mem_insert, mem_singleton]
        rintro e (rfl | rfl) f (rfl | rfl) y hye hyf <;> try rfl
        all_goals
          rcases mem_twin.1 hye with rfl | rfl <;> rcases mem_twin.1 hyf with h | h <;>
            simp_all [Sum.inl_injective.eq_iff, Sum.inr_injective.eq_iff]
    have hne : twin a ≠ twin b := fun h => by
      have : Sum.inl a ∈ twin b := h ▸ Sym2.mem_mk_left _ _
      rcases mem_twin.1 this with h' | h'
      · exact hab (Sum.inl_injective h')
      · cases h'
    have := hM.2 _ htwins
    rw [hMeq, weight, weight, sum_pair hne, sum_singleton] at this
    have h1 : boundaryCost (defectDist pathEnds pathSyndrome)
        (defectBdist pathEnds pathOpen pathSyndrome) s(Sum.inl a, Sum.inl b) = 1 := hdab
    rw [h1, boundaryCost_twin, boundaryCost_twin, hba, hbb] at this
    linarith
  have hpull : pullPairing M = ∅ := by
    refine filter_eq_empty_iff.2 fun e he hin => ?_
    rw [hcomplete e he] at hin
    exact hinl hin
  refine ⟨hpull, ?_, rfl, hammingNorm_single _ one_ne_zero⟩
  rw [hpull, pairingCost, weight, sum_empty, zero_add]
  have huniv : (univ : Finset (Defect pathSyndrome)) = {a, b} := by
    ext d; rcases hall d with rfl | rfl <;> simp
  simp only [cover, biUnion_empty, sdiff_empty, huniv, sum_pair hab, hba, hbb]
  norm_num

end Printed

end MatchingDecoder
