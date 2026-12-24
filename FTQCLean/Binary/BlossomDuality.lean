/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EdmondsMatching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Strong duality for maximum-weight matching on general graphs

`FTQCLean.Binary.EdmondsMatching` proves the optimality certificate that Algorithm 17.6
produces when it stops (`Edmonds.isMaxWeight_of_slack`): vertex weights and weights on odd
vertex sets (collapsed blossoms) that are feasible (Eq. (17.7) with the blossom terms) and in
complementary slackness with a matching certify that the matching has maximum weight. The book
states that the algorithm always ends in such a certificate. `FTQCLean.Binary.BipartiteMatching`
proves this for bipartite graphs, where no blossom occurs and vertex weights suffice. This file
proves the converse on every graph: **every maximum-weight matching has such a certificate, with
all listed sets of odd size.** Equivalently, the maximum weight of a matching equals the minimum
of the dual objective `∑ xᵥ + ∑ z_B ⌊|B| / 2⌋` (Edmonds' theorem, in the form of the
Cunningham–Marsh formula).

The proof avoids linear programming. For natural-number weights it is an induction on the total
weight:

* if some vertex `v` is matched by a positive-weight edge in every maximum-weight matching,
  lower the weight of every edge at `v` by one and raise `x_v` by one;
* otherwise lower every positive weight by one and put weight one on each connected component
  of the graph of positive-weight edges. A weighted form of Gallai's lemma
  (`Edmonds.not_reachable_of_isOpt`) shows that every maximum-weight matching misses at most one
  vertex of each component, so each component has odd size and is filled; an augmenting-path
  argument (`Edmonds.IsOpt.aug_bound`) shows that the new optimum drops by exactly the number of
  edges of a maximum-weight matching.

Rational weights reduce to natural ones by dropping negative weights and clearing denominators.

## Main results

* `Edmonds.exists_exchange`: two matchings `A` and `B` and a vertex `c` matched by `A` but not
  by `B` allow an exchange along a maximal alternating path from `c`; both exchanged sets are
  matchings, the total weight is preserved, and the new `A` misses `c` and every vertex that `A`
  missed except possibly one.
* `Edmonds.not_reachable_of_isOpt` (weighted Gallai lemma): if every vertex is missed by some
  maximum-weight matching, no maximum-weight matching misses two vertices joined by a path of
  positive-weight edges.
* `Edmonds.exists_optimal_dual`: **existence of an optimal dual solution.** For every loopless
  graph and rational weights there are feasible dual variables, all listed sets of odd size,
  whose objective equals the weight of some matching.
* `Edmonds.oddSet_strong_duality`: the maximum weight of a matching equals the minimum dual
  objective.
* `Edmonds.slack_of_optimal`, `Edmonds.exists_slack_of_isMaxWeight`,
  `Edmonds.isMaxWeight_iff_exists_slack`: **the converse of the certificate theorem.** A matching
  has maximum weight if and only if some feasible dual (with odd sets) is in complementary
  slackness with it; moreover every optimal dual is in complementary slackness with every
  maximum-weight matching.

## Left out

Termination of Algorithm 17.6 with blossoms (Subroutines 17.2 and 17.3 inside the iteration),
and the laminarity of the dual sets, which the algorithm maintains but the duality statement
does not need; no laminarity claim is made here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (the certificate after Algorithm 17.6, Eqs. (17.6)–(17.9)).
-/

namespace Edmonds

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Exchanging along a maximal alternating path -/

section Exchange

/-- A maximal alternating path from `c`: it starts with an edge of `A` and alternates with
edges of `B`, and no edge of the next type meets its last vertex. -/
theorem exists_maximal_altPath [Finite V] {E A B : Finset (Sym2 V)} (hE : Loopless E)
    (hA : IsMatching E A) (hB : IsMatching E B) {c : V} (hcA : c ∈ cover A)
    (hcB : c ∉ cover B) :
    ∃ n, ∃ W : AltPath B A c n, 2 ≤ n ∧
      ∀ e ∈ (if Even (n - 1) then A else B), W.p (n - 1) ∉ e := by
  classical
  have := Fintype.ofFinite V
  have hloop : ∀ {a b : V}, s(a, b) ∈ A ∪ B → a ≠ b := by
    intro a b h hab
    rcases mem_union.mp h with h | h
    · exact hE _ (hA.subset h) (Sym2.mk_isDiag_iff.mpr hab)
    · exact hE _ (hB.subset h) (Sym2.mk_isDiag_iff.mpr hab)
  obtain ⟨g₀, hg₀, hcg₀⟩ := mem_cover.mp hcA
  let Q : ℕ → Prop := fun n => Nonempty (AltPath B A c n)
  have hQ2 : Q 2 := by
    have hg₀' : s(c, Sym2.Mem.other hcg₀) ∈ A := (Sym2.other_spec hcg₀).symm ▸ hg₀
    refine ⟨(AltPath.single B A c).extend le_rfl (y := Sym2.Mem.other hcg₀) ?_ ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      exact hloop (mem_union_left _ hg₀')
    · simpa [AltPath.single] using hg₀'
  have hbound : ∀ n, Q n → n ≤ Fintype.card V := fun n ⟨W⟩ => W.n_le_card
  set N := Nat.findGreatest Q (Fintype.card V) with hNdef
  have hQN : Q N := Nat.findGreatest_spec (hbound 2 hQ2) hQ2
  have hN2 : 2 ≤ N := Nat.le_findGreatest (hbound 2 hQ2) hQ2
  have hmax : ∀ {m}, Q m → m ≤ N := fun {m} hm => Nat.le_findGreatest (hbound m hm) hm
  obtain ⟨W⟩ := hQN
  have hz : N - 1 < N := by omega
  have memEdge : ∀ {i j}, (i = j ∨ i + 1 = j) → W.p j ∈ s(W.p i, W.p (i + 1)) := by
    rintro i j (rfl | rfl)
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have endIdx : ∀ {i}, i + 1 < N → W.p (N - 1) ∈ s(W.p i, W.p (i + 1)) → i + 1 = N - 1 := by
    intro i hi h
    rcases Sym2.mem_iff.mp h with h | h
    · have := W.inj (N - 1) i hz (by omega) h; omega
    · exact (W.inj (N - 1) (i + 1) hz hi h).symm
  refine ⟨N, W, hN2, fun e he hte => ?_⟩
  set y := Sym2.Mem.other hte
  have hey : s(W.p (N - 1), y) = e := Sym2.other_spec hte
  by_cases hy : ∀ i < N, W.p i ≠ y
  · have := hmax ⟨W.extend (by omega) hy (hey ▸ he)⟩
    omega
  push Not at hy
  obtain ⟨j, hj, hjy⟩ := hy
  have hje : W.p j ∈ e := by rw [hjy, ← hey]; exact Sym2.mem_mk_right _ _
  by_cases hjz : j = N - 1
  · subst hjz
    have hmem : s(W.p (N - 1), y) ∈ A ∪ B := by
      split_ifs at he
      · exact mem_union_left _ (hey ▸ he)
      · exact mem_union_right _ (hey ▸ he)
    exact hloop hmem hjy
  by_cases hev : Even (N - 1)
  · simp only [hev, ↓reduceIte] at he
    -- the edge of `A` at `W.p j` lies on the path
    obtain ⟨i, hie, hi, hij⟩ : ∃ i, Even i ∧ i + 1 < N ∧ (i = j ∨ i + 1 = j) := by
      rcases Nat.even_or_odd j with hje' | hjo
      · exact ⟨j, hje', by omega, .inl rfl⟩
      · refine ⟨j - 1, ?_, by omega, .inr ?_⟩
        · rcases hjo with ⟨r, rfl⟩; exact ⟨r, by omega⟩
        · rcases hjo with ⟨r, rfl⟩; omega
    have hge := hA.disjoint e he _ (W.even_mem i hi hie) (W.p j) hje (memEdge hij)
    have := endIdx hi (hge ▸ hte)
    rcases hev with ⟨r, hr⟩
    rcases hie with ⟨t, ht⟩
    omega
  · simp only [hev, ↓reduceIte] at he
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hcB (mem_cover.mpr ⟨e, he, W.zero ▸ hje⟩)
    obtain ⟨i, hio, hi, hij⟩ : ∃ i, Odd i ∧ i + 1 < N ∧ (i = j ∨ i + 1 = j) := by
      rcases Nat.even_or_odd j with hje' | hjo
      · refine ⟨j - 1, ?_, by omega, .inr (by omega)⟩
        rcases hje' with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
      · exact ⟨j, hjo, by omega, .inl rfl⟩
    have hge := hB.disjoint e he _ (W.odd_mem i hi hio) (W.p j) hje (memEdge hij)
    have := endIdx hi (hge ▸ hte)
    rw [Nat.not_even_iff_odd] at hev
    rcases hev with ⟨r, hr⟩
    rcases hio with ⟨t, ht⟩
    omega

/-- **Exchange along a maximal alternating path.** Let `A` and `B` be matchings and `c` a
vertex matched by `A` but not by `B`. There are `CA ⊆ A` and `CB ⊆ B` (the two halves of a
maximal alternating path from `c`) and a vertex `t` (its last vertex) such that exchanging
`CA` for `CB` turns `A` and `B` into matchings, with disjoint unions so that the total weight
is preserved, and the new `A` misses `c` and every vertex missed by `A` other than `t`. -/
theorem exists_exchange [Finite V] {E A B : Finset (Sym2 V)} (hE : Loopless E)
    (hA : IsMatching E A) (hB : IsMatching E B) {c : V} (hcA : c ∈ cover A)
    (hcB : c ∉ cover B) :
    ∃ CA CB : Finset (Sym2 V), ∃ t : V, CA ⊆ A ∧ CB ⊆ B ∧
      IsMatching E (A \ CA ∪ CB) ∧ IsMatching E (B \ CB ∪ CA) ∧
      Disjoint (A \ CA) CB ∧ Disjoint (B \ CB) CA ∧ c ∉ cover (A \ CA ∪ CB) ∧
      ∀ v, v ∉ cover A → v ≠ t → v ∉ cover (A \ CA ∪ CB) := by
  classical
  obtain ⟨n, W, hn, hmax⟩ := exists_maximal_altPath hE hA hB hcA hcB
  let edge : ℕ → Sym2 V := fun i => s(W.p i, W.p (i + 1))
  let CA := ((range (n - 1)).filter Even).image edge
  let CB := ((range (n - 1)).filter Odd).image edge
  have memA : ∀ i, i + 1 < n → Even i → edge i ∈ CA := fun i hi he =>
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, rfl⟩
  have memB : ∀ i, i + 1 < n → Odd i → edge i ∈ CB := fun i hi ho =>
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩, rfl⟩
  have hCA : CA ⊆ A := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    exact W.even_mem i (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      (mem_filter.mp hi).2
  have hCB : CB ⊆ B := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    exact W.odd_mem i (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      (mem_filter.mp hi).2
  have memL : ∀ i, W.p i ∈ edge i := fun i => Sym2.mem_mk_left _ _
  have memR : ∀ i, W.p (i + 1) ∈ edge i := fun i => Sym2.mem_mk_right _ _
  have memR' : ∀ i, 1 ≤ i → W.p i ∈ edge (i - 1) := fun i hi => by
    have := memR (i - 1)
    rwa [show i - 1 + 1 = i by omega] at this
  -- every edge of `A` at a path vertex is a path edge
  have F2 : ∀ g ∈ A, ∀ j < n, W.p j ∈ g → g ∈ CA := by
    intro g hg j hj hjg
    rcases Nat.even_or_odd j with he | ho
    · by_cases hjl : j + 1 < n
      · rw [hA.disjoint g hg _ (W.even_mem j hjl he) _ hjg (memL j)]
        exact memA j hjl he
      · have hjn : j = n - 1 := by omega
        subst hjn
        exact absurd hjg (hmax g (by simp only [he, ↓reduceIte]; exact hg))
    · have hj1 : 1 ≤ j := by rcases ho with ⟨r, rfl⟩; omega
      have he' : Even (j - 1) := by rcases ho with ⟨r, rfl⟩; exact ⟨r, by omega⟩
      rw [hA.disjoint g hg _ (W.even_mem (j - 1) (by omega) he') _ hjg (memR' j hj1)]
      exact memA (j - 1) (by omega) he'
  -- every edge of `B` at a path vertex is a path edge
  have F3 : ∀ g ∈ B, ∀ j < n, W.p j ∈ g → g ∈ CB := by
    intro g hg j hj hjg
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd (mem_cover.mpr ⟨g, hg, W.zero ▸ hjg⟩) hcB
    rcases Nat.even_or_odd j with he | ho
    · have ho' : Odd (j - 1) := by rcases he with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩
      rw [hB.disjoint g hg _ (W.odd_mem (j - 1) (by omega) ho') _ hjg (memR' j hj0)]
      exact memB (j - 1) (by omega) ho'
    · by_cases hjl : j + 1 < n
      · rw [hB.disjoint g hg _ (W.odd_mem j hjl ho) _ hjg (memL j)]
        exact memB j hjl ho
      · have hjn : j = n - 1 := by omega
        subst hjn
        exact absurd hjg (hmax g (by
          simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]; exact hg))
  -- the vertices of path edges are path vertices
  have onPath : ∀ g ∈ CA ∪ CB, ∀ v ∈ g, ∃ j < n, W.p j = v := by
    intro g hg v hv
    have : ∃ i, i + 1 < n ∧ g = edge i := by
      rcases mem_union.mp hg with hg | hg <;>
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
        exact ⟨i, by have := mem_range.mp (mem_filter.mp hi).1; omega, rfl⟩
    obtain ⟨i, hi, rfl⟩ := this
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + 1, hi, rfl⟩
  have crossA : ∀ e ∈ A \ CA, ∀ g ∈ CB, ∀ v, v ∈ e → v ∈ g → False := by
    intro e he g hg v hve hvg
    obtain ⟨j, hj, rfl⟩ := onPath g (mem_union_right _ hg) v hvg
    exact (mem_sdiff.mp he).2 (F2 e (mem_sdiff.mp he).1 j hj hve)
  have crossB : ∀ e ∈ B \ CB, ∀ g ∈ CA, ∀ v, v ∈ e → v ∈ g → False := by
    intro e he g hg v hve hvg
    obtain ⟨j, hj, rfl⟩ := onPath g (mem_union_left _ hg) v hvg
    exact (mem_sdiff.mp he).2 (F3 e (mem_sdiff.mp he).1 j hj hve)
  have hdA : Disjoint (A \ CA) CB := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg'
    exact crossA _ hg _ hg' _ (memL i) (memL i)
  have hdB : Disjoint (B \ CB) CA := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg'
    exact crossB _ hg _ hg' _ (memL i) (memL i)
  refine ⟨CA, CB, W.p (n - 1), hCA, hCB, ⟨union_subset (sdiff_subset.trans hA.subset)
    (hCB.trans hB.subset), ?_⟩, ⟨union_subset (sdiff_subset.trans hB.subset)
    (hCA.trans hA.subset), ?_⟩, hdA, hdB, ?_, ?_⟩
  · intro e he g hg v hve hvg
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hg with hg | hg
    · exact hA.disjoint e (mem_sdiff.mp he).1 g (mem_sdiff.mp hg).1 v hve hvg
    · exact (crossA e he g hg v hve hvg).elim
    · exact (crossA g hg e he v hvg hve).elim
    · exact hB.disjoint e (hCB he) g (hCB hg) v hve hvg
  · intro e he g hg v hve hvg
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hg with hg | hg
    · exact hB.disjoint e (mem_sdiff.mp he).1 g (mem_sdiff.mp hg).1 v hve hvg
    · exact (crossB e he g hg v hve hvg).elim
    · exact (crossB g hg e he v hvg hve).elim
    · exact hA.disjoint e (hCA he) g (hCA hg) v hve hvg
  · intro h
    obtain ⟨g, hg, hcg⟩ := mem_cover.mp h
    rcases mem_union.mp hg with hg | hg
    · exact (mem_sdiff.mp hg).2 (F2 g (mem_sdiff.mp hg).1 0 (by omega) (by rw [W.zero]; exact hcg))
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      obtain ⟨hi, ho⟩ := mem_filter.mp hi
      have := mem_range.mp hi
      rw [← W.zero] at hcg
      rcases Sym2.mem_iff.mp hcg with h | h
      · have := W.inj 0 i (by omega) (by omega) h
        subst this
        exact Nat.not_odd_zero ho
      · have := W.inj 0 (i + 1) (by omega) (by omega) h
        omega
  · intro v hv hvt h
    obtain ⟨g, hg, hvg⟩ := mem_cover.mp h
    rcases mem_union.mp hg with hg | hg
    · exact hv (mem_cover.mpr ⟨g, (mem_sdiff.mp hg).1, hvg⟩)
    · obtain ⟨j, hj, rfl⟩ := onPath g (mem_union_right _ hg) v hvg
      have hjn : j ≠ n - 1 := fun h => hvt (h ▸ rfl)
      rcases Nat.even_or_odd j with he | ho
      · exact hv (mem_cover.mpr ⟨_, hCA (memA j (by omega) he), memL j⟩)
      · have hj1 : 1 ≤ j := by rcases ho with ⟨r, rfl⟩; omega
        have he' : Even (j - 1) := by rcases ho with ⟨r, rfl⟩; exact ⟨r, by omega⟩
        exact hv (mem_cover.mpr ⟨_, hCA (memA (j - 1) (by omega) he'), memR' j hj1⟩)

end Exchange

/-! ### Natural-number weights and optimal matchings -/

section Core

variable {E : Finset (Sym2 V)} {f : Sym2 V → ℕ}

/-- The weight of an edge set for natural-number edge weights. -/
def nweight (f : Sym2 V → ℕ) (M : Finset (Sym2 V)) : ℕ := ∑ e ∈ M, f e

/-- The edges of positive weight. -/
def posEdges (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) : Finset (Sym2 V) :=
  E.filter fun e => 0 < f e

/-- A maximum-weight matching using only edges of positive weight. -/
def IsOpt (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (M : Finset (Sym2 V)) : Prop :=
  IsMatching E M ∧ M ⊆ posEdges E f ∧ ∀ N, IsMatching E N → nweight f N ≤ nweight f M

/-- The graph of positive-weight edges. -/
def posGraph (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (posEdges E f : Set (Sym2 V))

omit [DecidableEq V] in
theorem nweight_filter_pos (f : Sym2 V → ℕ) (M : Finset (Sym2 V)) :
    nweight f (M.filter fun e => 0 < f e) = nweight f M := by
  unfold nweight
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rfl
  · omega

omit [DecidableEq V] in
theorem posEdges_subset : posEdges E f ⊆ E := filter_subset _ _

omit [DecidableEq V] in
/-- A maximum-weight matching using only positive edges exists. -/
theorem exists_isOpt (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) : ∃ M, IsOpt E f M := by
  classical
  obtain ⟨M, hM, hmax⟩ := (E.powerset.filter (IsMatching E)).exists_max_image (nweight f)
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, IsMatching.empty _⟩⟩
  have hMm := (mem_filter.mp hM).2
  refine ⟨M.filter fun e => 0 < f e, hMm.mono (filter_subset _ _), ?_, ?_⟩
  · intro e he
    obtain ⟨heM, hpos⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hMm.subset heM, hpos⟩
  · intro N hN
    rw [nweight_filter_pos]
    exact hmax N (mem_filter.mpr ⟨mem_powerset.mpr hN.subset, hN⟩)

/-- An optimal matching cannot miss both ends of a positive edge. -/
theorem IsOpt.not_missed_both {M : Finset (Sym2 V)} (hM : IsOpt E f M) {a c : V}
    (hac : s(a, c) ∈ posEdges E f) (ha : a ∉ cover M) (hc : c ∉ cover M) : False := by
  have hmem := mem_filter.mp hac
  have hpos := hmem.2
  have hN := hM.1.insert ha hc hmem.1
  have hnot : s(a, c) ∉ M := fun h => ha (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
  have := hM.2.2 _ hN
  unfold nweight at this
  rw [sum_insert hnot] at this
  omega

omit [DecidableEq V] in
theorem posGraph_adj {a b : V} : (posGraph E f).Adj a b ↔ s(a, b) ∈ posEdges E f ∧ a ≠ b := by
  rw [posGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Exchanging two optimal matchings along a maximal alternating path keeps them optimal. -/
theorem IsOpt.exchange [Finite V] (hE : Loopless E) {M M' : Finset (Sym2 V)} (hM : IsOpt E f M)
    (hM' : IsOpt E f M') {c : V} (hc : c ∈ cover M) (hc' : c ∉ cover M') :
    ∃ M'' t, IsOpt E f M'' ∧ c ∉ cover M'' ∧ ∀ v, v ∉ cover M → v ≠ t → v ∉ cover M'' := by
  obtain ⟨CA, CB, t, hCA, hCB, hA', hB', hdA, hdB, hcA', hrest⟩ :=
    exists_exchange hE hM.1 hM'.1 hc hc'
  have hw : nweight f (M \ CA ∪ CB) + nweight f (M' \ CB ∪ CA) =
      nweight f M + nweight f M' := by
    unfold nweight
    rw [sum_union hdA, sum_union hdB]
    have h1 := sum_sdiff hCA (f := f)
    have h2 := sum_sdiff hCB (f := f)
    omega
  have hle := hM'.2.2 _ hB'
  refine ⟨M \ CA ∪ CB, t, ⟨hA', union_subset (sdiff_subset.trans hM.2.1) (hCB.trans hM'.2.1),
    fun N hN => ?_⟩, hcA', hrest⟩
  have := hM.2.2 N hN
  omega

/-- The induction behind the weighted Gallai lemma: along a walk of positive edges. -/
theorem not_walk_of_isOpt [Finite V] (hE : Loopless E) (h2 : ∀ v, ∃ M, IsOpt E f M ∧ v ∉ cover M) :
    ∀ (n : ℕ) (M : Finset (Sym2 V)) (a b : V) (p : (posGraph E f).Walk a b), p.length = n →
      IsOpt E f M → a ≠ b → a ∉ cover M → b ∉ cover M → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M a b p hp hM hab ha hb
  cases p with
  | nil => exact hab rfl
  | cons hadj q =>
    rename_i c
    rw [posGraph_adj] at hadj
    by_cases hc : c ∈ cover M
    · obtain ⟨Mc, hMc, hcMc⟩ := h2 c
      obtain ⟨M'', t, hM'', hcM'', hrest⟩ := hM.exchange hE hMc hc hcMc
      have hcb : c ≠ b := fun h => hb (h ▸ hc)
      by_cases hat : a = t
      · have hbt : b ≠ t := fun h => hab (hat.trans h.symm)
        rw [SimpleGraph.Walk.length_cons] at hp
        exact ih q.length (by omega) M'' c b q rfl hM'' hcb hcM'' (hrest b hb hbt)
      · exact hM''.not_missed_both hadj.1 (hrest a ha hat) hcM''
    · exact hM.not_missed_both hadj.1 ha hc

/-- **Weighted Gallai lemma.** If every vertex is missed by some maximum-weight matching, then
no maximum-weight matching misses two distinct vertices joined by a path of positive edges. -/
theorem not_reachable_of_isOpt [Finite V] (hE : Loopless E)
    (h2 : ∀ v, ∃ M, IsOpt E f M ∧ v ∉ cover M) {M : Finset (Sym2 V)} (hM : IsOpt E f M)
    {a b : V} (hab : a ≠ b) (ha : a ∉ cover M)
    (hb : b ∉ cover M) : ¬ (posGraph E f).Reachable a b := by
  rintro ⟨p⟩
  exact not_walk_of_isOpt hE h2 _ M a b p rfl hM hab ha hb

/-- **Augmenting-path bound.** If no optimal matching misses two vertices joined by positive
edges, then for every optimal `M₀` and every matching `N` of positive edges,
`w(N) - |N| ≤ w(M₀) - |M₀|`: lowering all positive weights by one keeps `M₀` optimal. -/
theorem IsOpt.aug_bound [Finite V] (hE : Loopless E)
    (hG : ∀ M, IsOpt E f M → ∀ a b, a ≠ b → a ∉ cover M → b ∉ cover M →
      ¬ (posGraph E f).Reachable a b)
    {M₀ : Finset (Sym2 V)} (hM₀ : IsOpt E f M₀) :
    ∀ (k : ℕ) (N : Finset (Sym2 V)), (M₀ \ N).card = k → IsMatching E N →
      N ⊆ posEdges E f → nweight f N + M₀.card ≤ nweight f M₀ + N.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk hN hNpos
  by_cases hlt : M₀.card ≤ N.card
  · have := hM₀.2.2 N hN
    omega
  push Not at hlt
  obtain ⟨P, hP⟩ := exists_augPath_of_card_lt hE (0 : V → ℚ) _ N M₀ rfl hN hM₀.1 hlt
  have hNm : IsMatching (N ∪ M₀) N := ⟨subset_union_left, hN.disjoint⟩
  have hn := P.two_le
  have hev := P.even_n hP
  have hCO : P.oddEdges ⊆ N := P.oddEdges_subset
  have hdisj : Disjoint N P.evenEdges := P.disjoint_evenEdges hNm
  have memEven : ∀ i, i + 1 < P.n → Even i → P.edge i ∈ P.evenEdges := fun i hi he =>
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, rfl⟩
  have hCE : P.evenEdges ⊆ M₀ := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    have hi' := mem_range.mp (mem_filter.mp hi).1
    rcases mem_union.mp (P.adj i (by omega)) with h | h
    · exact absurd h (Finset.disjoint_right.mp hdisj hg)
    · exact h
  -- every edge of `M₀` at a path vertex is an even path edge
  have G1 : ∀ g ∈ M₀, ∀ j < P.n, P.p j ∈ g → g ∈ P.evenEdges := by
    intro g hg j hj hpj
    rcases Nat.even_or_odd j with he | ho
    · have hj1 : j + 1 < P.n := by
        rcases hev with ⟨r, hr⟩; rcases he with ⟨t, ht⟩; omega
      rw [hM₀.1.disjoint g hg (P.edge j) (hCE (memEven j hj1 he)) (P.p j) hpj
        (Sym2.mem_mk_left _ _)]
      exact memEven j hj1 he
    · have hj0 : 1 ≤ j := by rcases ho with ⟨t, ht⟩; omega
      have he' : Even (j - 1) := by rcases ho with ⟨t, ht⟩; exact ⟨t, by omega⟩
      have hmem : P.p j ∈ P.edge (j - 1) := by
        rw [P.mem_edge_iff]; right; congr 1; omega
      rw [hM₀.1.disjoint g hg _ (hCE (memEven (j - 1) (by omega) he')) (P.p j) hpj hmem]
      exact memEven _ (by omega) he'
  -- the exchanged optimal matching `M₁`
  have hd1 : Disjoint (M₀ \ P.evenEdges) P.oddEdges := by
    rw [Finset.disjoint_left]
    intro g hg hgo
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hgo
    have hi' := mem_range.mp (mem_filter.mp hi).1
    exact (mem_sdiff.mp hg).2 (G1 _ (mem_sdiff.mp hg).1 i (by omega) (Sym2.mem_mk_left _ _))
  have cross : ∀ e ∈ M₀ \ P.evenEdges, ∀ g ∈ P.oddEdges, ∀ v, v ∈ e → v ∈ g → False := by
    intro e he g hg v hve hvg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    have hi' := mem_range.mp (mem_filter.mp hi).1
    rcases P.mem_edge_iff.mp hvg with rfl | rfl
    · exact (mem_sdiff.mp he).2 (G1 e (mem_sdiff.mp he).1 i (by omega) hve)
    · exact (mem_sdiff.mp he).2 (G1 e (mem_sdiff.mp he).1 (i + 1) (by omega) hve)
  have hM₁ : IsMatching E (M₀ \ P.evenEdges ∪ P.oddEdges) := by
    refine ⟨union_subset (sdiff_subset.trans hM₀.1.subset) (hCO.trans hN.subset), ?_⟩
    intro e he g hg v hve hvg
    rcases mem_union.mp he with he | he <;> rcases mem_union.mp hg with hg | hg
    · exact hM₀.1.disjoint e (mem_sdiff.mp he).1 g (mem_sdiff.mp hg).1 v hve hvg
    · exact (cross e he g hg v hve hvg).elim
    · exact (cross g hg e he v hvg hve).elim
    · exact hN.disjoint e (hCO he) g (hCO hg) v hve hvg
  have hM₁pos : M₀ \ P.evenEdges ∪ P.oddEdges ⊆ posEdges E f :=
    union_subset (sdiff_subset.trans hM₀.2.1) (hCO.trans hNpos)
  have hmiss : ∀ j, j < P.n → (∀ i, i + 1 < P.n → Odd i → j ≠ i ∧ j ≠ i + 1) →
      P.p j ∉ cover (M₀ \ P.evenEdges ∪ P.oddEdges) := by
    intro j hj hno h
    obtain ⟨g, hg, hvg⟩ := mem_cover.mp h
    rcases mem_union.mp hg with hg | hg
    · exact (mem_sdiff.mp hg).2 (G1 g (mem_sdiff.mp hg).1 j hj hvg)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      obtain ⟨hi, ho⟩ := mem_filter.mp hi
      have hi' := mem_range.mp hi
      have hno' := hno i (by omega) ho
      rcases P.mem_edge_iff.mp hvg with h | h
      · exact hno'.1 (P.inj j i hj (by omega) h)
      · exact hno'.2 (P.inj j (i + 1) hj (by omega) h)
  have h0 := hmiss 0 (by omega) fun i _ ho => ⟨fun h => by subst h; exact Nat.not_odd_zero ho,
    by omega⟩
  have hl := hmiss (P.n - 1) (by omega) fun i hi ho => ⟨by omega, by
    rcases hev with ⟨r, hr⟩; rcases ho with ⟨t, ht⟩; omega⟩
  have hne : P.p 0 ≠ P.p (P.n - 1) := fun h => by
    have := P.inj 0 (P.n - 1) (by omega) (by omega) h
    omega
  have hreach : ∀ i, i < P.n → (posGraph E f).Reachable (P.p 0) (P.p i) := by
    intro i
    induction i with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ i ihi =>
      intro hi
      refine (ihi (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      rw [posGraph_adj]
      refine ⟨?_, P.p_ne_succ hi⟩
      rcases mem_union.mp (P.adj i hi) with h | h
      · exact hNpos h
      · exact hM₀.2.1 h
  -- the reversed matching `N₁`
  have hrev := P.reverse_isMatching hNm
  have hN₁ : IsMatching E P.reverse :=
    ⟨hrev.subset.trans (union_subset hN.subset hM₀.1.subset), hrev.disjoint⟩
  have hN₁pos : P.reverse ⊆ posEdges E f :=
    union_subset (sdiff_subset.trans hNpos) (hCE.trans hM₀.2.1)
  have hcard : P.reverse.card = N.card + 1 := P.card_reverse hNm hP
  have hd2 : Disjoint (N \ P.oddEdges) P.evenEdges := disjoint_of_subset_left sdiff_subset hdisj
  have hw : nweight f (M₀ \ P.evenEdges ∪ P.oddEdges) + nweight f P.reverse =
      nweight f M₀ + nweight f N := by
    unfold nweight AugPath.reverse
    rw [sum_union hd1, sum_union hd2]
    have h1 := sum_sdiff hCE (f := f)
    have h2 := sum_sdiff hCO (f := f)
    omega
  have hlt1 : nweight f (M₀ \ P.evenEdges ∪ P.oddEdges) < nweight f M₀ := by
    by_contra hge
    push Not at hge
    exact hG _ ⟨hM₁, hM₁pos, fun N' hN' => (hM₀.2.2 N' hN').trans hge⟩ _ _ hne h0 hl
      (hreach _ (by omega))
  have he0 : P.edge 0 ∈ P.evenEdges := memEven 0 (by omega) ⟨0, rfl⟩
  have hsub : M₀ \ P.reverse ⊆ M₀ \ N := by
    intro g hg
    obtain ⟨hgM, hgN⟩ := mem_sdiff.mp hg
    refine mem_sdiff.mpr ⟨hgM, fun hgN' => hgN (mem_union_left _ (mem_sdiff.mpr ⟨hgN', ?_⟩))⟩
    intro hgo
    exact Finset.disjoint_left.mp hd1
      (mem_sdiff.mpr ⟨hgM, fun hge => hgN (mem_union_right _ hge)⟩) hgo
  have hk1 : (M₀ \ P.reverse).card < k := by
    rw [← hk]
    refine card_lt_card ((ssubset_iff_of_subset hsub).mpr ⟨P.edge 0, ?_, ?_⟩)
    · exact mem_sdiff.mpr ⟨hCE he0, Finset.disjoint_right.mp hdisj he0⟩
    · intro h
      exact (mem_sdiff.mp h).2 (mem_union_right _ he0)
  have := ih _ hk1 P.reverse rfl hN₁ hN₁pos
  omega

/-! ### Components of the positive-edge graph -/

variable [Fintype V]

open Classical in
/-- The vertices joined to `v` by a path of positive edges. -/
noncomputable def posComp (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (v : V) : Finset V :=
  univ.filter fun u => (posGraph E f).Reachable v u

/-- The connected components of the positive-edge graph. -/
noncomputable def posComps (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) : Finset (Finset V) :=
  univ.image (posComp E f)

omit [DecidableEq V] in
theorem mem_posComp {v u : V} : u ∈ posComp E f v ↔ (posGraph E f).Reachable v u := by
  simp [posComp]

omit [DecidableEq V] in
theorem posComp_eq {v u : V} (h : (posGraph E f).Reachable v u) :
    posComp E f v = posComp E f u := by
  ext y
  simp only [mem_posComp]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

theorem toFinset_subset_posComp {e : Sym2 V} (he : e ∈ posEdges E f)
    {u : V} (hu : u ∈ e) : e.toFinset ⊆ posComp E f u := by
  intro y hy
  rw [Sym2.mem_toFinset] at hy
  rw [mem_posComp]
  by_cases hyu : u = y
  · subst hyu
    exact SimpleGraph.Reachable.refl _
  · have heq : e = s(u, y) := (Sym2.mem_and_mem_iff hyu).mp ⟨hu, hy⟩
    exact SimpleGraph.Adj.reachable (posGraph_adj.mpr ⟨heq ▸ he, hyu⟩)

omit [DecidableEq V] [Fintype V] in
theorem exists_mem_sym2 (e : Sym2 V) : ∃ u, u ∈ e := ⟨e.out.1, Sym2.out_fst_mem e⟩

/-- A positive edge lies in exactly one component. -/
theorem filter_posComps_eq {e : Sym2 V} (he : e ∈ posEdges E f) {u : V}
    (hu : u ∈ e) : (posComps E f).filter (fun K => e.toFinset ⊆ K) = {posComp E f u} := by
  ext K
  simp only [mem_filter, posComps, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨t, rfl⟩, hsub⟩
    exact posComp_eq (mem_posComp.mp (hsub (Sym2.mem_toFinset.mpr hu)))
  · rintro rfl
    exact ⟨⟨u, rfl⟩, toFinset_subset_posComp he hu⟩

/-- A matching of positive edges is the disjoint union of its parts inside the components. -/
theorem sum_card_inside {M : Finset (Sym2 V)} (hM : M ⊆ posEdges E f) :
    ∑ K ∈ posComps E f, (inside M K).card = M.card := by
  have h1 : ∀ e ∈ M, ((posComps E f).filter fun K => e.toFinset ⊆ K).card = 1 := by
    intro e he
    obtain ⟨u, hu⟩ := exists_mem_sym2 e
    rw [filter_posComps_eq (hM he) hu, card_singleton]
  simp only [inside, card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter]
  exact h1 e he

/-- An optimal matching fills each component up to at most one vertex. -/
theorem card_posComp_le (hE : Loopless E)
    (hG : ∀ M, IsOpt E f M → ∀ a b, a ≠ b → a ∉ cover M → b ∉ cover M →
      ¬ (posGraph E f).Reachable a b)
    {M : Finset (Sym2 V)} (hM : IsOpt E f M) (t : V) :
    (posComp E f t).card ≤ 2 * (inside M (posComp E f t)).card + 1 := by
  set K := posComp E f t
  set C := cover (inside M K)
  have key : ∀ u ∈ K, u ∉ C → u ∉ cover M := by
    intro u hu huC huM
    obtain ⟨e, he, hue⟩ := mem_cover.mp huM
    have hsub : e.toFinset ⊆ K := by
      have := toFinset_subset_posComp (hM.2.1 he) hue
      rwa [← posComp_eq (mem_posComp.mp hu)] at this
    exact huC (mem_cover.mpr ⟨e, mem_filter.mpr ⟨he, hsub⟩, hue⟩)
  have hS : (K \ C).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hab
    obtain ⟨haK, haC⟩ := mem_sdiff.mp ha
    obtain ⟨hbK, hbC⟩ := mem_sdiff.mp hb
    exact hG M hM a b hab (key a haK haC) (key b hbK hbC)
      ((mem_posComp.mp haK).symm.trans (mem_posComp.mp hbK))
  have hC : C.card = 2 * (inside M K).card := card_cover hE (hM.1.mono (filter_subset _ _))
  have h1 := card_sdiff_add_card_inter K C
  have h2 := card_le_card (inter_subset_right (s₁ := K) (s₂ := C))
  omega

/-- When every vertex is missed by some optimal matching, every component has odd size. -/
theorem odd_card_posComp (hE : Loopless E)
    (hG : ∀ M, IsOpt E f M → ∀ a b, a ≠ b → a ∉ cover M → b ∉ cover M →
      ¬ (posGraph E f).Reachable a b)
    (h2 : ∀ v, ∃ M, IsOpt E f M ∧ v ∉ cover M) (t : V) : Odd (posComp E f t).card := by
  obtain ⟨M, hM, htM⟩ := h2 t
  set K := posComp E f t
  set C := cover (inside M K)
  have hCM : C ⊆ cover M := fun v hv => by
    obtain ⟨e, he, hve⟩ := mem_cover.mp hv
    exact mem_cover.mpr ⟨e, (mem_filter.mp he).1, hve⟩
  have hKC : K = insert t C := by
    ext u
    rw [mem_insert]
    constructor
    · intro hu
      by_cases hut : u = t
      · exact .inl hut
      · right
        by_contra huC
        have huM : u ∉ cover M := by
          intro huM
          obtain ⟨e, he, hue⟩ := mem_cover.mp huM
          have hsub : e.toFinset ⊆ K := by
            have := toFinset_subset_posComp (hM.2.1 he) hue
            rwa [← posComp_eq (mem_posComp.mp hu)] at this
          exact huC (mem_cover.mpr ⟨e, mem_filter.mpr ⟨he, hsub⟩, hue⟩)
        exact hG M hM t u (Ne.symm hut) htM huM (mem_posComp.mp hu)
    · rintro (rfl | hu)
      · exact mem_posComp.mpr (SimpleGraph.Reachable.refl _)
      · obtain ⟨e, he, hue⟩ := mem_cover.mp hu
        exact (mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hue)
  have htC : t ∉ C := fun h => htM (hCM h)
  have hC : C.card = 2 * (inside M K).card := card_cover hE (hM.1.mono (filter_subset _ _))
  rw [hKC, card_insert_of_notMem htC, hC]
  exact ⟨(inside M K).card, by ring⟩

/-! ### Two operations on dual variables -/

omit [Fintype V] in
/-- Raise the weight of one vertex by one. -/
def Dual.bumpVertex (d : Dual V) (v : V) : Dual V :=
  { d with x := fun u => d.x u + if u = v then 1 else 0 }

omit [Fintype V] in
theorem Dual.load_bumpVertex (d : Dual V) (v : V) (e : Sym2 V) :
    (d.bumpVertex v).load e = d.load e + if v ∈ e then 1 else 0 := by
  simp only [Dual.load, Dual.bumpVertex, pot, sum_add_distrib, sum_ite_eq', Sym2.mem_toFinset]
  ring

theorem Dual.objective_bumpVertex (d : Dual V) (v : V) :
    (d.bumpVertex v).objective = d.objective + 1 := by
  simp only [Dual.objective, Dual.bumpVertex, sum_add_distrib, sum_ite_eq', mem_univ,
    ite_true]
  ring

omit [Fintype V] in
/-- Add weight one on each set of `T`. -/
def Dual.addSets (d : Dual V) (T : Finset (Finset V)) : Dual V where
  x := d.x
  sets := d.sets ∪ T
  z B := (if B ∈ d.sets then d.z B else 0) + if B ∈ T then 1 else 0

omit [Fintype V] in
theorem Dual.load_addSets (d : Dual V) (T : Finset (Finset V)) (e : Sym2 V) :
    (d.addSets T).load e = d.load e + ((T.filter fun B => e.toFinset ⊆ B).card : ℚ) := by
  simp only [Dual.load, Dual.addSets, sum_add_distrib, sum_ite_mem]
  rw [add_assoc]
  congr 2
  · congr 1
    ext B
    simp only [mem_inter, mem_filter, mem_union]
    tauto
  · rw [sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext B
    simp only [mem_inter, mem_filter, mem_union]
    tauto

theorem Dual.objective_addSets (d : Dual V) (T : Finset (Finset V)) :
    (d.addSets T).objective = d.objective + ∑ B ∈ T, ((B.card / 2 : ℕ) : ℚ) := by
  simp only [Dual.objective, Dual.addSets, add_mul, ite_mul, zero_mul, one_mul, sum_add_distrib,
    sum_ite_mem, union_inter_cancel_left, union_inter_cancel_right]
  ring

/-! ### Natural-number weights -/

/-- **Strong duality for natural-number weights.** There are feasible dual variables with odd
sets whose objective is at most the weight of some matching. -/
theorem exists_dual_nat (hE : Loopless E) :
    ∀ (s : ℕ) (f : Sym2 V → ℕ), ∑ e ∈ E, f e = s →
      ∃ d : Dual V, d.Feasible E (fun e => (f e : ℚ)) ∧ (∀ B ∈ d.sets, Odd B.card) ∧
        ∃ M, IsMatching E M ∧ d.objective ≤ (nweight f M : ℚ) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro f hs
  obtain ⟨M₀, hM₀⟩ := exists_isOpt E f
  by_cases hpos : ∃ e ∈ E, 0 < f e
  swap
  · push Not at hpos
    refine ⟨⟨0, ∅, 0⟩, ⟨fun _ => le_rfl, by simp, fun e he => ?_⟩, by simp, ∅,
      IsMatching.empty E, ?_⟩
    · have : f e = 0 := by have := hpos e he; omega
      simp [Dual.load, pot, this]
    · simp [Dual.objective, nweight]
  obtain ⟨e₀, he₀, hfe₀⟩ := hpos
  by_cases hc1 : ∃ v, ∀ M, IsOpt E f M → v ∈ cover M
  · -- some vertex is matched in every optimum: lower the weights at that vertex
    obtain ⟨v, hv⟩ := hc1
    let f' : Sym2 V → ℕ := fun e => if v ∈ e then f e - 1 else f e
    obtain ⟨g, hgM, hvg⟩ := mem_cover.mp (hv M₀ hM₀)
    have hgpos := (mem_filter.mp (hM₀.2.1 hgM)).2
    have hlt : ∑ e ∈ E, f' e < s := by
      rw [← hs]
      apply sum_lt_sum
      · intro e _
        simp only [f']
        split_ifs <;> omega
      · exact ⟨g, hM₀.1.subset hgM, by simp only [f', hvg, ↓reduceIte]; omega⟩
    obtain ⟨d', hd', hodd, M', hM', hle⟩ := ih _ hlt f' rfl
    refine ⟨d'.bumpVertex v, ⟨?_, hd'.z_nonneg, ?_⟩, hodd, M₀, hM₀.1, ?_⟩
    · intro u
      simp only [Dual.bumpVertex]
      have := hd'.x_nonneg u
      split_ifs <;> linarith
    · intro e he
      show (f e : ℚ) ≤ _
      rw [Dual.load_bumpVertex]
      have h1 : ((f' e : ℕ) : ℚ) ≤ d'.load e := hd'.cover e he
      simp only [f'] at h1
      split_ifs at h1 ⊢ with hve
      · have : (f e : ℚ) ≤ ((f e - 1 : ℕ) : ℚ) + 1 := by
          have : f e ≤ f e - 1 + 1 := by omega
          exact_mod_cast this
        linarith
      · linarith
    · rw [Dual.objective_bumpVertex]
      have key : nweight f' M' + 1 ≤ nweight f M₀ := by
        by_cases hcov : ∃ e ∈ M', v ∈ e ∧ 0 < f e
        · obtain ⟨e, he, hve, hfe⟩ := hcov
          have hrest : ∑ x ∈ M'.erase e, f x = ∑ x ∈ M'.erase e, f' x := by
            refine sum_congr rfl fun x hx => ?_
            have hvx : v ∉ x := fun hvx =>
              (mem_erase.mp hx).1 (hM'.disjoint x (mem_erase.mp hx).2 e he v hvx hve)
            simp [f', hvx]
          have hsplit : nweight f M' = nweight f' M' + 1 := by
            unfold nweight
            rw [← add_sum_erase M' f he, ← add_sum_erase M' f' he, hrest]
            simp only [f', hve, ↓reduceIte]
            omega
          have := hM₀.2.2 M' hM'
          omega
        · push Not at hcov
          by_contra hgt
          push Not at hgt
          have hNw : nweight f (M'.filter fun e => 0 < f e) = nweight f' M' := by
            rw [nweight_filter_pos]
            unfold nweight
            refine sum_congr rfl fun x hx => ?_
            by_cases hvx : v ∈ x
            · have := hcov x hx hvx
              simp only [f', hvx, ↓reduceIte]
              omega
            · simp [f', hvx]
          have hNopt : IsOpt E f (M'.filter fun e => 0 < f e) :=
            ⟨hM'.mono (filter_subset _ _), fun e he => mem_filter.mpr
              ⟨hM'.subset (mem_filter.mp he).1, (mem_filter.mp he).2⟩,
              fun N' hN' => by have := hM₀.2.2 N' hN'; omega⟩
          have hvN : v ∉ cover (M'.filter fun e => 0 < f e) := by
            intro h
            obtain ⟨x, hx, hvx⟩ := mem_cover.mp h
            have := hcov x (mem_filter.mp hx).1 hvx
            have := (mem_filter.mp hx).2
            omega
          exact hvN (hv _ hNopt)
      have : (nweight f' M' : ℚ) + 1 ≤ nweight f M₀ := by exact_mod_cast key
      linarith
  · -- every vertex is missed by some optimum: lower all positive weights
    push Not at hc1
    have hG : ∀ M, IsOpt E f M → ∀ a b, a ≠ b → a ∉ cover M → b ∉ cover M →
        ¬ (posGraph E f).Reachable a b := fun M hM a b hab ha hb =>
      not_reachable_of_isOpt hE hc1 hM hab ha hb
    let f' : Sym2 V → ℕ := fun e => f e - 1
    have hlt : ∑ e ∈ E, f' e < s := by
      rw [← hs]
      exact sum_lt_sum (fun e _ => Nat.sub_le _ _) ⟨e₀, he₀, by simp only [f']; omega⟩
    obtain ⟨d', hd', hodd, M', hM', hle⟩ := ih _ hlt f' rfl
    refine ⟨d'.addSets (posComps E f), ⟨hd'.x_nonneg, ?_, ?_⟩, ?_, M₀, hM₀.1, ?_⟩
    · intro B _
      simp only [Dual.addSets]
      have h1 : 0 ≤ (if B ∈ d'.sets then d'.z B else 0) := by
        split_ifs with h
        · exact hd'.z_nonneg B h
        · exact le_rfl
      have h2 : (0 : ℚ) ≤ (if B ∈ posComps E f then 1 else 0) := by split_ifs <;> norm_num
      linarith
    · intro e he
      show (f e : ℚ) ≤ _
      rw [Dual.load_addSets]
      have h1 : ((f' e : ℕ) : ℚ) ≤ d'.load e := hd'.cover e he
      simp only [f'] at h1
      by_cases hfe : 0 < f e
      · obtain ⟨u, hu⟩ := exists_mem_sym2 e
        rw [filter_posComps_eq (mem_filter.mpr ⟨he, hfe⟩) hu, card_singleton]
        have : (f e : ℚ) ≤ ((f e - 1 : ℕ) : ℚ) + 1 := by
          have : f e ≤ f e - 1 + 1 := by omega
          exact_mod_cast this
        push_cast
        linarith
      · have hf0 : f e = 0 := by omega
        have h0 : (0 : ℚ) ≤ ((f e - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
        have h3 : (0 : ℚ) ≤ (((posComps E f).filter fun B => e.toFinset ⊆ B).card : ℚ) :=
          Nat.cast_nonneg _
        rw [hf0, Nat.cast_zero]
        linarith
    · intro B hB
      rcases mem_union.mp hB with h | h
      · exact hodd B h
      · obtain ⟨t, -, rfl⟩ := mem_image.mp h
        exact odd_card_posComp hE hG hc1 t
    · rw [Dual.objective_addSets]
      have hsum : ∑ K ∈ posComps E f, K.card / 2 ≤ M₀.card := by
        rw [← sum_card_inside hM₀.2.1]
        refine sum_le_sum fun K hK => ?_
        obtain ⟨t, -, rfl⟩ := mem_image.mp hK
        have := card_posComp_le hE hG hM₀ t
        omega
      set N := M'.filter fun e => 0 < f e
      have hNpos : N ⊆ posEdges E f := fun e he =>
        mem_filter.mpr ⟨hM'.subset (mem_filter.mp he).1, (mem_filter.mp he).2⟩
      have hNm : IsMatching E N := hM'.mono (filter_subset _ _)
      have hw' : nweight f' N = nweight f' M' := by
        unfold nweight
        rw [sum_filter]
        refine sum_congr rfl fun e _ => ?_
        split_ifs with h
        · rfl
        · simp only [f']; omega
      have hwN : nweight f N = nweight f' N + N.card := by
        unfold nweight
        rw [card_eq_sum_ones, ← sum_add_distrib]
        refine sum_congr rfl fun e he => ?_
        have := (mem_filter.mp he).2
        simp only [f']
        omega
      have hab := hM₀.aug_bound hE hG _ N rfl hNm hNpos
      have key : nweight f' M' + ∑ K ∈ posComps E f, K.card / 2 ≤ nweight f M₀ := by omega
      have key' : (nweight f' M' : ℚ) + ∑ K ∈ posComps E f, ((K.card / 2 : ℕ) : ℚ) ≤
          nweight f M₀ := by exact_mod_cast key
      linarith

end Core

/-! ### Rational weights: strong duality and complementary slackness -/

section Rational

variable [Fintype V] {E : Finset (Sym2 V)}

/-- Scaling all dual variables by `c`. -/
def Dual.scale (d : Dual V) (c : ℚ) : Dual V := ⟨fun v => d.x v * c, d.sets, fun B => d.z B * c⟩

omit [Fintype V] in
theorem Dual.load_scale (d : Dual V) (c : ℚ) (e : Sym2 V) :
    (d.scale c).load e = d.load e * c := by
  simp only [Dual.load, Dual.scale, pot, add_mul, sum_mul]

omit [DecidableEq V] in
theorem Dual.objective_scale (d : Dual V) (c : ℚ) :
    (d.scale c).objective = d.objective * c := by
  simp only [Dual.objective, Dual.scale, add_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun B _ => ?_
  ring

/-- **Existence of an optimal dual solution (Edmonds' theorem).** For every loopless graph and
rational edge weights there are dual variables, feasible in the sense of Eq. (17.7) with odd-set
terms and with every listed set of odd size, whose objective equals the weight of a matching. -/
theorem exists_optimal_dual (hE : Loopless E) (w : Sym2 V → ℚ) :
    ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧
      ∃ M, IsMatching E M ∧ weight w M = d.objective := by
  set q : Sym2 V → ℚ := fun e => max (w e) 0 with hq
  have hq0 : ∀ e, 0 ≤ q e := fun e => le_max_right _ _
  set D : ℕ := ∏ e ∈ E, (q e).den with hD
  have hDpos : 0 < D := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun e _ => (q e).den_ne_zero)
  let f : Sym2 V → ℕ := fun e => ((q e).num * ((∏ e' ∈ E.erase e, (q e').den : ℕ) : ℤ)).toNat
  have hf : ∀ e ∈ E, (f e : ℚ) = q e * D := by
    intro e he
    have hnum : 0 ≤ (q e).num := Rat.num_nonneg.mpr (hq0 e)
    have hnn : 0 ≤ (q e).num * ((∏ e' ∈ E.erase e, (q e').den : ℕ) : ℤ) :=
      mul_nonneg hnum (Nat.cast_nonneg _)
    have h1 : (f e : ℚ) = (((q e).num * ((∏ e' ∈ E.erase e, (q e').den : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [f]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    rw [h1, Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, hD,
      ← mul_prod_erase E (fun e => (q e).den) he]
    push_cast
    ring
  obtain ⟨d', hd', hodd, M', hM', hle⟩ := exists_dual_nat hE _ f rfl
  have hDq : (0 : ℚ) < D := by exact_mod_cast hDpos
  have hD1 : (0 : ℚ) ≤ 1 / D := one_div_nonneg.mpr hDq.le
  set d := d'.scale (1 / D)
  have hfe : ∀ e ∈ E, q e = (f e : ℚ) * (1 / D) := fun e he => by
    rw [hf e he, mul_one_div, mul_div_assoc, div_self (ne_of_gt hDq), mul_one]
  have hdf : d.Feasible E w := by
    refine ⟨fun v => mul_nonneg (hd'.x_nonneg v) hD1,
      fun B hB => mul_nonneg (hd'.z_nonneg B hB) hD1, fun e he => ?_⟩
    rw [Dual.load_scale]
    calc w e ≤ q e := le_max_left _ _
      _ = (f e : ℚ) * (1 / D) := hfe e he
      _ ≤ d'.load e * (1 / D) := mul_le_mul_of_nonneg_right (hd'.cover e he) hD1
  refine ⟨d, hdf, hodd, M'.filter fun e => 0 < w e, hM'.mono (filter_subset _ _), ?_⟩
  have hMw : weight w (M'.filter fun e => 0 < w e) = (nweight f M' : ℚ) * (1 / D) := by
    unfold weight nweight
    rw [sum_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [← hfe e (hM'.subset he)]
    simp only [hq]
    split_ifs with h
    · exact (max_eq_left h.le).symm
    · exact (max_eq_right (not_lt.mp h)).symm
  refine le_antisymm (weight_le_objective hE (hM'.mono (filter_subset _ _)) hdf) ?_
  rw [hMw, Dual.objective_scale]
  exact mul_le_mul_of_nonneg_right hle hD1

/-- **Strong duality with odd-set constraints.** The maximum weight of a matching equals the
minimum of `∑ xᵥ + ∑ z_B ⌊|B| / 2⌋` over feasible dual variables, and the minimum is attained
with odd sets. -/
theorem oddSet_strong_duality (hE : Loopless E) (w : Sym2 V → ℚ) :
    ∃ (M : Finset (Sym2 V)) (d : Dual V), IsMaxWeight E w M ∧ d.Feasible E w ∧
      (∀ B ∈ d.sets, Odd B.card) ∧ weight w M = d.objective ∧
      ∀ d' : Dual V, d'.Feasible E w → d.objective ≤ d'.objective := by
  obtain ⟨d, hd, hodd, M, hM, heq⟩ := exists_optimal_dual hE w
  exact ⟨M, d, ⟨hM, fun M' hM' => heq ▸ weight_le_objective hE hM' hd⟩, hd, hodd, heq,
    fun d' hd' => heq ▸ weight_le_objective hE hM hd'⟩

/-- **Complementary slackness for every optimum.** A matching and feasible dual variables
with equal weight and objective are in complementary slackness. -/
theorem slack_of_optimal (hE : Loopless E) {w : Sym2 V → ℚ} {M : Finset (Sym2 V)}
    (hM : IsMatching E M) {d : Dual V} (hd : d.Feasible E w) (heq : weight w M = d.objective) :
    d.Slack w M := by
  have h1 : ∀ e ∈ M, 0 ≤ d.load e - w e := fun e he => by linarith [hd.cover e (hM.subset he)]
  have h2 : ∀ v ∈ univ \ cover M, 0 ≤ d.x v := fun v _ => hd.x_nonneg v
  have h3 : ∀ B ∈ d.sets, 0 ≤ d.z B * (((B.card / 2 : ℕ) : ℚ) - (inside M B).card) := by
    intro B hB
    refine mul_nonneg (hd.z_nonneg B hB) ?_
    have : ((inside M B).card : ℚ) ≤ ((B.card / 2 : ℕ) : ℚ) := by
      exact_mod_cast card_inside_le hE hM B
    linarith
  have hsplit := sum_sdiff (f := d.x) (subset_univ (cover M))
  have hload := sum_load hM d
  have hzero : (∑ e ∈ M, (d.load e - w e) + ∑ v ∈ univ \ cover M, d.x v) +
      ∑ B ∈ d.sets, d.z B * (((B.card / 2 : ℕ) : ℚ) - (inside M B).card) = 0 := by
    simp only [sum_sub_distrib, mul_sub]
    unfold weight at heq
    unfold Dual.objective at heq
    linarith
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (sum_nonneg h1) (sum_nonneg h2)) (sum_nonneg h3),
    add_eq_zero_iff_of_nonneg (sum_nonneg h1) (sum_nonneg h2)] at hzero
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hzero
  refine ⟨fun e he => ?_, fun v hv => ?_, fun B hB hzB => ?_⟩
  · have := (sum_eq_zero_iff_of_nonneg h1).mp hz1 e he
    linarith
  · exact (sum_eq_zero_iff_of_nonneg h2).mp hz2 v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
  · have h := (sum_eq_zero_iff_of_nonneg h3).mp hz3 B hB
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hzB.ne'
    · have : ((inside M B).card : ℚ) = ((B.card / 2 : ℕ) : ℚ) := by linarith
      exact_mod_cast this

omit [Fintype V] in
/-- **Converse of the certificate theorem.** Every maximum-weight matching is in complementary
slackness with some feasible dual whose listed sets all have odd size. Together with
`Edmonds.isMaxWeight_of_slack` this is the full optimality criterion behind Algorithm 17.6. -/
theorem exists_slack_of_isMaxWeight [Finite V] (hE : Loopless E) {w : Sym2 V → ℚ}
    {M : Finset (Sym2 V)} (hM : IsMaxWeight E w M) :
    ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧ d.Slack w M := by
  have := Fintype.ofFinite V
  obtain ⟨d, hd, hodd, M₀, hM₀, heq⟩ := exists_optimal_dual hE w
  have hw : weight w M = d.objective :=
    le_antisymm (weight_le_objective hE hM.1 hd) (heq ▸ hM.2 M₀ hM₀)
  exact ⟨d, hd, hodd, slack_of_optimal hE hM.1 hd hw⟩

omit [Fintype V] in
/-- **Optimality criterion.** A matching has maximum weight if and only if some feasible dual
with odd sets is in complementary slackness with it. -/
theorem isMaxWeight_iff_exists_slack [Finite V] (hE : Loopless E) {w : Sym2 V → ℚ}
    {M : Finset (Sym2 V)} :
    IsMaxWeight E w M ↔
      IsMatching E M ∧ ∃ d : Dual V, d.Feasible E w ∧ (∀ B ∈ d.sets, Odd B.card) ∧
        d.Slack w M := by
  constructor
  · intro hM
    exact ⟨hM.1, exists_slack_of_isMaxWeight hE hM⟩
  · rintro ⟨hM, d, hd, -, hs⟩
    exact isMaxWeight_of_slack hE hM hd hs

/-- The triangle with unit weights, which has no vertex-only certificate
(`Edmonds.triangle_no_vertex_certificate`), has an odd-set certificate for each of its
maximum-weight matchings. -/
theorem triangle_exists_slack {M : Finset (Sym2 (Fin 3))}
    (hM : IsMaxWeight triangle (fun _ => (1 : ℚ)) M) :
    ∃ d : Dual (Fin 3), d.Feasible triangle (fun _ => 1) ∧ (∀ B ∈ d.sets, Odd B.card) ∧
      d.Slack (fun _ => 1) M :=
  exists_slack_of_isMaxWeight triangle_loopless hM

end Rational

end Edmonds
