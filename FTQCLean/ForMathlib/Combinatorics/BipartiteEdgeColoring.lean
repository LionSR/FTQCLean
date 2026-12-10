/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# König's edge-colouring theorem for bipartite graphs

A bipartite graph whose vertices all have degree at most `S` has a proper edge colouring with `S`
colours: edges that share an endpoint get different colours (D. König, 1916).

The proof goes through regular bipartite multigraphs. If every vertex of a bipartite multigraph
has degree exactly `S > 0`, Hall's condition holds: the `S |X|` edges leaving a set `X` of left
vertices end in `N(X)`, which receives exactly `S |N(X)|` edges. So there is a perfect matching
(`Finset.all_card_le_biUnion_card_iff_exists_injective`). Removing it leaves an
`(S - 1)`-regular multigraph; induction on `S` colours it, and the matching gets the last colour
(`BipartiteEdgeColoring.exists_proper_of_regular`).

A simple bipartite graph of maximum degree at most `S` on `L ⊔ R` sits inside an `S`-regular
bipartite multigraph: take the graph and a mirror copy (left side `L ⊕ R`, right side `R ⊕ L`) and
join each vertex to its copy by `S - deg` parallel edges (`BipartiteEdgeColoring.dEdges`). The
colouring of the regular multigraph restricts to the original edges
(`BipartiteEdgeColoring.exists_proper_of_degree_le`).

## Main statements

* `BipartiteEdgeColoring.IsProperOn`: a proper colouring of a set of edges with `S` colours.
* `BipartiteEdgeColoring.exists_proper_of_regular`: regular bipartite multigraphs.
* `BipartiteEdgeColoring.exists_proper_of_degree_le`: König's theorem for a finset of pairs.
-/

open Finset

namespace BipartiteEdgeColoring

/-! ### Regular bipartite multigraphs -/

section Regular

variable {L R E : Type*} [DecidableEq L] [DecidableEq R]

/-- **A proper colouring with `S` colours** of the edges `Es` of a bipartite multigraph with
endpoint maps `left` and `right`: every colour is below `S`, and distinct edges sharing an
endpoint get distinct colours. -/
def IsProperOn (left : E → L) (right : E → R) (Es : Finset E) (S : ℕ) (col : E → ℕ) : Prop :=
  (∀ e ∈ Es, col e < S) ∧
    ∀ e ∈ Es, ∀ e' ∈ Es, e ≠ e' → (left e = left e' ∨ right e = right e') → col e ≠ col e'

omit [DecidableEq R] in
/-- In a multigraph where every left vertex has degree `S`, there are `S |L|` edges. -/
theorem card_eq_mul_card [Fintype L] (left : E → L) (Es : Finset E) {S : ℕ}
    (h : ∀ l, #(Es.filter (left · = l)) = S) : #Es = S * Fintype.card L := by
  rw [card_eq_sum_card_fiberwise (f := left) (t := univ) (fun e _ => mem_coe.2 (mem_univ _)),
    sum_const_nat fun l _ => h l, card_univ, mul_comm]

omit [DecidableEq R] in
/-- The edges of an `S`-regular multigraph leaving a set `X` of left vertices number `S |X|`. -/
theorem card_filter_mem (left : E → L) (Es : Finset E) {S : ℕ}
    (h : ∀ l, #(Es.filter (left · = l)) = S) (X : Finset L) :
    #(Es.filter fun e => left e ∈ X) = S * #X := by
  rw [card_eq_sum_card_fiberwise (f := left) (t := X)
    (fun e he => mem_coe.2 (mem_filter.1 (mem_coe.1 he)).2)]
  rw [sum_const_nat fun l hl => ?_, mul_comm]
  rw [filter_filter, ← h l]
  congr 1
  exact filter_congr fun e _ => ⟨fun h' => h'.2, fun h' => ⟨h' ▸ hl, h'⟩⟩

/-- **Hall's condition in a regular bipartite multigraph.** -/
theorem hall_of_regular (left : E → L) (right : E → R) (Es : Finset E) {S : ℕ} (hS : 0 < S)
    (hl : ∀ l, #(Es.filter (left · = l)) = S) (hr : ∀ r, #(Es.filter (right · = r)) = S)
    (X : Finset L) : #X ≤ #(X.biUnion fun l => (Es.filter (left · = l)).image right) := by
  set N := X.biUnion fun l => (Es.filter (left · = l)).image right
  have hsub : Es.filter (fun e => left e ∈ X) ⊆ Es.filter (fun e => right e ∈ N) := by
    intro e he
    obtain ⟨he, hX⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨he, mem_biUnion.2 ⟨left e, hX, mem_image.2 ⟨e, mem_filter.2 ⟨he, rfl⟩,
      rfl⟩⟩⟩
  have h := card_le_card hsub
  rw [card_filter_mem left Es hl, card_filter_mem right Es hr] at h
  exact Nat.le_of_mul_le_mul_left h hS

/-- **Regular bipartite multigraphs are properly `S`-edge-colourable.** If every vertex of a
bipartite multigraph has degree exactly `S`, its edges have a proper colouring with `S` colours. -/
theorem exists_proper_of_regular [Finite L] [Finite R] (left : E → L) (right : E → R) :
    ∀ (S : ℕ) (Es : Finset E), (∀ l, #(Es.filter (left · = l)) = S) →
      (∀ r, #(Es.filter (right · = r)) = S) → ∃ col : E → ℕ, IsProperOn left right Es S col := by
  classical
  have := Fintype.ofFinite L
  have := Fintype.ofFinite R
  intro S
  induction S with
  | zero =>
    intro Es hl _
    have hE : ∀ e ∈ Es, False := by
      intro e he
      have h1 : 0 < #(Es.filter (left · = left e)) := card_pos.2 ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
      rw [hl] at h1
      exact lt_irrefl 0 h1
    exact ⟨fun _ => 0, fun e he => (hE e he).elim, fun e he => (hE e he).elim⟩
  | succ S ih =>
    intro Es hl hr
    obtain ⟨f, hf, hfN⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1
      (hall_of_regular left right Es (Nat.succ_pos S) hl hr)
    have hm : ∀ l, ∃ e ∈ Es, left e = l ∧ right e = f l := by
      intro l
      obtain ⟨e, he, hre⟩ := mem_image.1 (hfN l)
      exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2, hre⟩
    choose m hmE hml hmr using hm
    have hcard : Fintype.card L = Fintype.card R :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos S)
        ((card_eq_mul_card left Es hl).symm.trans (card_eq_mul_card right Es hr))
    have hfb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩
    set M : Finset E := univ.image m with hM
    set Es' : Finset E := Es.filter fun e => e ∉ M with hEs'
    have hmM : ∀ l, m l ∈ M := fun l => mem_image.2 ⟨l, mem_univ _, rfl⟩
    have hMl : ∀ e ∈ M, e = m (left e) := by
      intro e he
      obtain ⟨c, -, rfl⟩ := mem_image.1 he
      rw [hml]
    have hMr : ∀ e ∈ M, ∀ c, right e = f c → e = m c := by
      intro e he c h
      obtain ⟨c', -, rfl⟩ := mem_image.1 he
      rw [hmr] at h
      rw [hf h]
    -- the remaining multigraph is `S`-regular
    have hl' : ∀ l, #(Es'.filter (left · = l)) = S := by
      intro l
      have heq : Es.filter (left · = l) = insert (m l) (Es'.filter (left · = l)) := by
        ext e
        simp only [mem_filter, mem_insert, hEs']
        constructor
        · rintro ⟨he, hle⟩
          by_cases heM : e ∈ M
          · exact Or.inl ((hMl e heM).trans (by rw [hle]))
          · exact Or.inr ⟨⟨he, heM⟩, hle⟩
        · rintro (rfl | ⟨⟨he, -⟩, hle⟩)
          · exact ⟨hmE l, hml l⟩
          · exact ⟨he, hle⟩
      have hnot : m l ∉ Es'.filter (left · = l) := fun h =>
        (mem_filter.1 (mem_filter.1 h).1).2 (hmM l)
      have := hl l
      rw [heq, card_insert_of_notMem hnot] at this
      omega
    have hr' : ∀ r, #(Es'.filter (right · = r)) = S := by
      intro r
      obtain ⟨c, rfl⟩ := hfb.2 r
      have heq : Es.filter (right · = f c) = insert (m c) (Es'.filter (right · = f c)) := by
        ext e
        simp only [mem_filter, mem_insert, hEs']
        constructor
        · rintro ⟨he, hre⟩
          by_cases heM : e ∈ M
          · exact Or.inl (hMr e heM c hre)
          · exact Or.inr ⟨⟨he, heM⟩, hre⟩
        · rintro (rfl | ⟨⟨he, -⟩, hre⟩)
          · exact ⟨hmE c, hmr c⟩
          · exact ⟨he, hre⟩
      have hnot : m c ∉ Es'.filter (right · = f c) := fun h =>
        (mem_filter.1 (mem_filter.1 h).1).2 (hmM c)
      have := hr (f c)
      rw [heq, card_insert_of_notMem hnot] at this
      omega
    obtain ⟨col', hlt, hprop⟩ := ih Es' hl' hr'
    refine ⟨fun e => if e ∈ M then S else col' e, fun e he => ?_, fun e he e' he' hne h => ?_⟩
    · by_cases heM : e ∈ M
      · simp [heM]
      · simp only [heM, ↓reduceIte]
        exact (hlt e (mem_filter.2 ⟨he, heM⟩)).trans (Nat.lt_succ_self S)
    · by_cases heM : e ∈ M <;> by_cases heM' : e' ∈ M
      · exfalso
        rcases h with h | h
        · exact hne ((hMl e heM).trans (h ▸ (hMl e' heM').symm))
        · obtain ⟨c, hc⟩ := hfb.2 (right e)
          exact hne ((hMr e heM c hc.symm).trans (hMr e' heM' c (h ▸ hc.symm)).symm)
      · simp only [heM, heM', ↓reduceIte]
        exact (hlt e' (mem_filter.2 ⟨he', heM'⟩)).ne'
      · simp only [heM, heM', ↓reduceIte]
        exact (hlt e (mem_filter.2 ⟨he, heM⟩)).ne
      · simp only [heM, heM', ↓reduceIte]
        exact hprop e (mem_filter.2 ⟨he, heM⟩) e' (mem_filter.2 ⟨he', heM'⟩) hne h

end Regular

/-! ### Simple bipartite graphs of bounded degree -/

section Simple

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The number of elements of a disjoint sum satisfying `p`. -/
theorem card_filter_disjSum {α β : Type*} (s : Finset α) (t : Finset β) (p : α ⊕ β → Prop)
    [DecidablePred p] :
    #((s.disjSum t).filter p) = #(s.filter fun a => p (Sum.inl a)) +
      #(t.filter fun b => p (Sum.inr b)) := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

/-- The edges of the double cover: the original edges, their mirror copies, and the padding
edges `(l, i)` and `(r, i)` joining a vertex to its copy. -/
abbrev DEdge (L R : Type*) : Type _ := (L × R) ⊕ (L × R) ⊕ (L × ℕ) ⊕ (R × ℕ)

/-- The left endpoint in `L ⊕ R` (the left side of the original and the right side of the copy). -/
def dLeft : DEdge L R → L ⊕ R
  | .inl x => .inl x.1
  | .inr (.inl x) => .inr x.2
  | .inr (.inr (.inl x)) => .inl x.1
  | .inr (.inr (.inr x)) => .inr x.1

/-- The right endpoint in `R ⊕ L` (the right side of the original and the left side of the
copy). -/
def dRight : DEdge L R → R ⊕ L
  | .inl x => .inl x.2
  | .inr (.inl x) => .inr x.1
  | .inr (.inr (.inl x)) => .inr x.1
  | .inr (.inr (.inr x)) => .inl x.1

/-- The degree of a left vertex. -/
def degL (P : Finset (L × R)) (l : L) : ℕ := #(P.filter (·.1 = l))

/-- The degree of a right vertex. -/
def degR (P : Finset (L × R)) (r : R) : ℕ := #(P.filter (·.2 = r))

/-- The padding edges at the left vertices: `S - deg l` edges at `l`. -/
def padL (P : Finset (L × R)) (S : ℕ) : Finset (L × ℕ) :=
  (univ ×ˢ range S).filter fun x => x.2 < S - degL P x.1

/-- The padding edges at the right vertices: `S - deg r` edges at `r`. -/
def padR (P : Finset (L × R)) (S : ℕ) : Finset (R × ℕ) :=
  (univ ×ˢ range S).filter fun x => x.2 < S - degR P x.1

/-- **The `S`-regular double cover** of a bipartite graph of maximum degree at most `S`. -/
def dEdges (P : Finset (L × R)) (S : ℕ) : Finset (DEdge L R) :=
  P.disjSum (P.disjSum ((padL P S).disjSum (padR P S)))

omit [Fintype R] [DecidableEq R] in
theorem card_padL_filter (P : Finset (L × R)) (S : ℕ) (l : L) :
    #((padL P S).filter (·.1 = l)) = S - degL P l := by
  have : (padL P S).filter (·.1 = l) = ({l} : Finset L) ×ˢ range (S - degL P l) := by
    ext ⟨a, i⟩
    simp only [padL, mem_filter, mem_product, mem_univ, mem_range, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨⟨by omega, h⟩, rfl⟩
  rw [this, card_product, card_singleton, card_range, one_mul]

omit [Fintype L] [DecidableEq L] in
theorem card_padR_filter (P : Finset (L × R)) (S : ℕ) (r : R) :
    #((padR P S).filter (·.1 = r)) = S - degR P r := by
  have : (padR P S).filter (·.1 = r) = ({r} : Finset R) ×ˢ range (S - degR P r) := by
    ext ⟨a, i⟩
    simp only [padR, mem_filter, mem_product, mem_univ, mem_range, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨⟨by omega, h⟩, rfl⟩
  rw [this, card_product, card_singleton, card_range, one_mul]

theorem dEdges_left_regular (P : Finset (L × R)) {S : ℕ} (hL : ∀ l, degL P l ≤ S)
    (hR : ∀ r, degR P r ≤ S) (v : L ⊕ R) : #((dEdges P S).filter (dLeft · = v)) = S := by
  rcases v with l | r
  · rw [dEdges, card_filter_disjSum, card_filter_disjSum, card_filter_disjSum]
    simp only [dLeft, Sum.inl.injEq, reduceCtorEq, filter_false,
      card_empty, add_zero, zero_add]
    rw [card_padL_filter]
    have := hL l
    unfold degL at this ⊢
    omega
  · rw [dEdges, card_filter_disjSum, card_filter_disjSum, card_filter_disjSum]
    simp only [dLeft, Sum.inr.injEq, reduceCtorEq, filter_false,
      card_empty, zero_add]
    rw [card_padR_filter]
    have := hR r
    unfold degR at this ⊢
    omega

theorem dEdges_right_regular (P : Finset (L × R)) {S : ℕ} (hL : ∀ l, degL P l ≤ S)
    (hR : ∀ r, degR P r ≤ S) (v : R ⊕ L) : #((dEdges P S).filter (dRight · = v)) = S := by
  rcases v with r | l
  · rw [dEdges, card_filter_disjSum, card_filter_disjSum, card_filter_disjSum]
    simp only [dRight, Sum.inl.injEq, reduceCtorEq, filter_false,
      card_empty, zero_add]
    rw [card_padR_filter]
    have := hR r
    unfold degR at this ⊢
    omega
  · rw [dEdges, card_filter_disjSum, card_filter_disjSum, card_filter_disjSum]
    simp only [dRight, Sum.inr.injEq, reduceCtorEq, filter_false,
      card_empty, add_zero, zero_add]
    rw [card_padL_filter]
    have := hL l
    unfold degL at this ⊢
    omega

omit [Fintype L] [Fintype R] in
/-- **König's edge-colouring theorem.** A bipartite graph (a finset `P` of pairs) in which every
vertex has degree at most `S` has a proper edge colouring with `S` colours. -/
theorem exists_proper_of_degree_le [Finite L] [Finite R] (P : Finset (L × R)) {S : ℕ}
    (hL : ∀ l, degL P l ≤ S) (hR : ∀ r, degR P r ≤ S) :
    ∃ col : L × R → ℕ, (∀ x ∈ P, col x < S) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (x.1 = y.1 ∨ x.2 = y.2) → col x ≠ col y := by
  have := Fintype.ofFinite L
  have := Fintype.ofFinite R
  obtain ⟨col, hlt, hprop⟩ := exists_proper_of_regular dLeft dRight S (dEdges P S)
    (dEdges_left_regular P hL hR) (dEdges_right_regular P hL hR)
  have hmem : ∀ x ∈ P, (Sum.inl x : DEdge L R) ∈ dEdges P S := fun x hx => by
    simpa [dEdges] using hx
  refine ⟨fun x => col (.inl x), fun x hx => hlt _ (hmem x hx), fun x hx y hy hne h => ?_⟩
  refine hprop _ (hmem x hx) _ (hmem y hy) (fun h' => hne (Sum.inl_injective h')) ?_
  rcases h with h | h
  · exact Or.inl (by simp [dLeft, h])
  · exact Or.inr (by simp [dRight, h])

end Simple

end BipartiteEdgeColoring
