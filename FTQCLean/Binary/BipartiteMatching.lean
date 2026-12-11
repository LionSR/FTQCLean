/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EdmondsMatching
import Mathlib.Order.RelClasses
import Mathlib.Logic.Relation

/-!
# Termination and correctness of Edmonds' algorithm on bipartite graphs

`FTQCLean.Binary.EdmondsMatching` proves the invariants of the individual steps of
Algorithm 17.6 and the optimality certificate, but neither termination nor the existence of
optimal dual variables. This file proves both for bipartite graphs, where no odd cycle and
hence no blossom exists, so Subroutines 17.2 and 17.3 and the step `Δ₃` never occur.

The algorithm is the primal-dual iteration of Algorithm 17.6 with the planted tree replaced by
the set of vertices reachable from the root along *tight alternating paths*: the outer
vertices (reached after a matched edge, or the root) and the inner vertices (reached by a
tight unmatched edge from an outer vertex). This set is exactly the vertex set of the planted
tree that Subroutine 17.5 grows until it stops. A state is a matching `M`, vertex weights `x`
and the current root `r`. The steps are

* `Step.augment`: reverse a tight augmenting path (Definition 17.5) starting at the root
  (Subroutine 17.1, steps 4 and 6(a) of Algorithm 17.6), then pick any new root;
* `Step.adjust`: when the tree cannot grow and contains no augmenting path, lower the outer
  weights and raise the inner weights by `Δ = min(Δ₁, Δ₂)` (Subroutine 17.4); here `Δ₂` is
  the least slack of an edge from an outer vertex to a vertex *outside* the tree;
* `Step.reroot`: when the root is matched or has weight `0`, pick a new unmatched root of
  positive weight (step 2).

Every implementation choice of root, of augmenting path and of order is allowed.

## Main results

* `Bipartite.Step.inv`: the invariants (feasible nonnegative weights, Eq. (17.7), and tight
  matched edges, Eq. (17.6)) are preserved by every step.
* `Bipartite.step_wellFounded`: **termination.** There is no infinite run from a state
  satisfying the invariants. The proof uses the lexicographic measure (number of unmatched
  vertices of positive weight, whether the root is admissible, number of vertices outside the
  tree, whether the tree has an outer vertex of weight `0`).
* `Bipartite.isMaxWeight_of_terminal`: **correctness.** A state in which no step applies has
  every unmatched vertex of weight `0`, so its matching is a maximum-weight matching.
* `Bipartite.algorithm_correct`, `Bipartite.exists_terminal_run`: started from `M = ∅` and the
  weights of step 1 of Algorithm 17.6, every run terminates, at least one terminal state is
  reachable, and every terminal state carries a maximum-weight matching.
* `Bipartite.exists_vertex_certificate`, `Bipartite.strong_duality`: Egerváry's theorem. On a
  bipartite graph some matching and some feasible vertex weights satisfy complementary
  slackness, so the maximum matching weight equals the minimum of `∑ xᵥ` over feasible
  nonnegative weights. `Bipartite.slack_of_isMaxWeight` shows that every maximum-weight
  matching is then in complementary slackness with every optimal dual.
* `Bipartite.no_outer_outer_edge`: case 3 of Subroutine 17.5 (an edge between two outer
  vertices, i.e. a blossom) never arises on a bipartite graph.
* `Bipartite.book_delta2_no_new_tight_edge`: with `Δ₂` taken, as printed in Eq. (17.10), over
  all non-tight edges at outer vertices, the minimum can be attained at an edge from an outer
  to an inner vertex, whose slack the adjustment does not change. Then no new tight edge
  appears, contrary to the text after Subroutine 17.4. The steps above therefore take `Δ₂`
  over edges leaving the tree.

## Left out

General (non-bipartite) graphs: blossoms, their collapse and expansion inside the iteration,
and with them termination of the full Algorithm 17.6 and strong duality for the matching
linear program with odd-set constraints. The certificate side of the general case is
`Edmonds.isMaxWeight_of_slack`; `Edmonds.triangle_no_vertex_certificate` shows that vertex
weights alone do not suffice there. The step 1 initialization is taken over `ℚ`, without the
ceiling of the book, which only matters for integer weights.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Definitions 17.4–17.5, Subroutines 17.1, 17.4, 17.5, Algorithm 17.6).
-/

namespace Edmonds

open Finset

namespace Bipartite

variable {V : Type*}

/-- A two-colouring `side` of the vertices for which every edge joins the two sides. -/
def IsBipartite (E : Finset (Sym2 V)) (side : V → Bool) : Prop :=
  ∀ a b, s(a, b) ∈ E → side a ≠ side b

theorem IsBipartite.loopless {E : Finset (Sym2 V)} {side : V → Bool} (h : IsBipartite E side) :
    Loopless E := by
  intro e he hd
  induction e using Sym2.ind with
  | mk a b =>
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    exact h a a he rfl

private theorem bool_parity {x y z : Bool} (h : x ≠ y) : (y = z ↔ ¬ x = z) := by
  revert h; cases x <;> cases y <;> cases z <;> decide

/-- A state of the algorithm: matching, vertex weights and the root of the current tree. -/
structure State (V : Type*) where
  /-- The current matching. -/
  M : Finset (Sym2 V)
  /-- The current vertex weights. -/
  x : V → ℚ
  /-- The root of the current tree. -/
  r : V

variable (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)

/-- The invariants of Algorithm 17.6: a matching, nonnegative weights satisfying Eq. (17.7) on
every edge and Eq. (17.6) on matched edges. -/
structure Inv [DecidableEq V] (σ : State V) : Prop where
  matching : IsMatching E σ.M
  nonneg : ∀ v, 0 ≤ σ.x v
  feasible : ∀ e ∈ E, w e ≤ pot σ.x e
  tight : ∀ e ∈ σ.M, w e = pot σ.x e

/-- An admissible root: unmatched, of positive weight (step 2 of Algorithm 17.6). -/
def Valid [DecidableEq V] (σ : State V) : Prop := σ.r ∉ cover σ.M ∧ 0 < σ.x σ.r

/-- A tight unmatched edge `ab`, along which the tree grows from the outer vertex `a`. -/
def Grows (σ : State V) (a b : V) : Prop :=
  s(a, b) ∈ E ∧ s(a, b) ∉ σ.M ∧ w s(a, b) = σ.x a + σ.x b

/-- An alternating path `p 0 = r, p 1, …, p (n - 1)` of distinct vertices from the root: the
edges `p 0 p 1, p 2 p 3, …` are tight and unmatched, the edges `p 1 p 2, p 3 p 4, …` matched.
These are the paths from the root in a planted tree (Definition 17.4). -/
structure AltPath (σ : State V) (n : ℕ) where
  /-- The vertices. -/
  p : ℕ → V
  zero : p 0 = σ.r
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  even_step : ∀ i, i + 1 < n → Even i → Grows E w σ (p i) (p (i + 1))
  odd_step : ∀ i, i + 1 < n → Odd i → s(p i, p (i + 1)) ∈ σ.M

/-- The outer vertices of the tree: ends of alternating paths with an odd number of
vertices. -/
def Outer (σ : State V) (c : V) : Prop :=
  ∃ n, ∃ P : AltPath E w σ n, Odd n ∧ P.p (n - 1) = c

/-- The inner vertices of the tree: reached from an outer vertex by a tight unmatched edge. -/
def Inner (σ : State V) (b : V) : Prop :=
  ∃ a, Outer E w σ a ∧ Grows E w σ a b

variable {E w}

namespace AltPath

variable {σ : State V}

/-- The path consisting of the root alone. -/
def single (σ : State V) : AltPath E w σ 1 where
  p _ := σ.r
  zero := rfl
  inj i j hi hj _ := by omega
  even_step i hi := by omega
  odd_step i hi := by omega

/-- The first `k` vertices of an alternating path. -/
def take {n : ℕ} (P : AltPath E w σ n) (k : ℕ) (hk : k ≤ n) : AltPath E w σ k where
  p := P.p
  zero := P.zero
  inj i j hi hj h := P.inj i j (by omega) (by omega) h
  even_step i hi he := P.even_step i (by omega) he
  odd_step i hi ho := P.odd_step i (by omega) ho

theorem edge_mem {n : ℕ} (P : AltPath E w σ n) (hM : IsMatching E σ.M) {i : ℕ}
    (hi : i + 1 < n) : s(P.p i, P.p (i + 1)) ∈ E := by
  rcases Nat.even_or_odd i with he | ho
  · exact (P.even_step i hi he).1
  · exact hM.subset (P.odd_step i hi ho)

/-- On a bipartite graph the vertices at even positions lie on the side of the root. -/
theorem side_eq {side : V → Bool} (hB : IsBipartite E side) {n : ℕ} (P : AltPath E w σ n)
    (hM : IsMatching E σ.M) : ∀ i < n, (side (P.p i) = side σ.r ↔ Even i) := by
  intro i
  induction i with
  | zero => intro _; simp [P.zero]
  | succ i ih =>
    intro hi
    have hne := hB _ _ (P.edge_mem hM hi)
    rw [bool_parity hne, ih (by omega), Nat.even_add_one]

/-- Every vertex of the path except the root and, possibly, an inner last vertex is
matched. -/
theorem mem_cover [DecidableEq V] {n : ℕ} (P : AltPath E w σ n) {i : ℕ} (hi0 : 0 < i)
    (hi : i < n) (hlast : Odd i → i + 1 < n) : P.p i ∈ cover σ.M := by
  rcases Nat.even_or_odd i with he | ho
  · have ho : Odd (i - 1) := by rcases he with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    have h := P.odd_step (i - 1) (by omega) ho
    rw [show i - 1 + 1 = i by omega] at h
    exact Edmonds.mem_cover.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩
  · exact Edmonds.mem_cover.mpr ⟨_, P.odd_step i (hlast ho) ho, Sym2.mem_mk_left _ _⟩

end AltPath

theorem outer_root (σ : State V) : Outer E w σ σ.r :=
  ⟨1, AltPath.single σ, odd_one, rfl⟩

/-- Outer vertices lie on the side of the root. -/
theorem Outer.side {side : V → Bool} (hB : IsBipartite E side) {σ : State V}
    (hM : IsMatching E σ.M) {c : V} (h : Outer E w σ c) : side c = side σ.r := by
  obtain ⟨n, P, hn, rfl⟩ := h
  have : 0 < n := hn.pos
  exact (P.side_eq hB hM (n - 1) (by omega)).mpr (by rcases hn with ⟨k, rfl⟩; simp)

/-- Inner vertices lie on the other side. -/
theorem Inner.side {side : V → Bool} (hB : IsBipartite E side) {σ : State V}
    (hM : IsMatching E σ.M) {b : V} (h : Inner E w σ b) : side b ≠ side σ.r := by
  obtain ⟨a, ha, hab⟩ := h
  rw [← ha.side hB hM]
  exact (hB _ _ hab.1).symm

/-- **Case 3 of Subroutine 17.5 never occurs on a bipartite graph:** no edge joins two outer
vertices, so no blossom is ever found. -/
theorem no_outer_outer_edge {side : V → Bool} (hB : IsBipartite E side) {σ : State V}
    (hM : IsMatching E σ.M) {a b : V} (ha : Outer E w σ a) (hb : Outer E w σ b) :
    s(a, b) ∉ E := fun he => hB a b he ((ha.side hB hM).trans (hb.side hB hM).symm)

theorem not_outer_and_inner {side : V → Bool} (hB : IsBipartite E side) {σ : State V}
    (hM : IsMatching E σ.M) {v : V} (ho : Outer E w σ v) (hi : Inner E w σ v) : False :=
  hi.side hB hM (ho.side hB hM)

/-- **Case 2 of Subroutine 17.5.** A tight unmatched edge from an outer vertex `a` to `b`,
followed by the matched edge `bc`, makes `c` outer. -/
theorem Outer.grow {side : V → Bool} (hB : IsBipartite E side) {σ : State V}
    (hM : IsMatching E σ.M) {a b c : V} (ha : Outer E w σ a) (hab : Grows E w σ a b)
    (hbc : s(b, c) ∈ σ.M) : Outer E w σ c := by
  have hsa := ha.side hB hM
  obtain ⟨n, P, hn, hPa⟩ := ha
  have hn0 : 0 < n := hn.pos
  have hsb : side b ≠ side σ.r := by
    rw [← hsa]
    exact (hB _ _ hab.1).symm
  have hsc : side c = side σ.r := by
    have := hB _ _ (hM.subset hbc)
    revert hsb this; cases side b <;> cases side c <;> cases side σ.r <;> decide
  by_cases hc : ∃ j < n, P.p j = c
  · -- `c` is already on the path: cut the path there
    obtain ⟨j, hj, rfl⟩ := hc
    have hje : Even j := (P.side_eq hB hM j hj).mp hsc
    exact ⟨j + 1, P.take (j + 1) (by omega), hje.add_one, by simp [AltPath.take]⟩
  · push Not at hc
    have hb : ∀ j < n, P.p j ≠ b := by
      intro j hj hjb
      have hjo : ¬ Even j := fun he => hsb (hjb ▸ (P.side_eq hB hM j hj).mpr he)
      have hjo' : Odd j := Nat.not_even_iff_odd.mp hjo
      have hj1 : j + 1 < n := by
        rcases hn with ⟨k, rfl⟩; rcases hjo' with ⟨l, rfl⟩; omega
      have heq := hM.disjoint _ (P.odd_step j hj1 hjo') _ hbc b
        (hjb ▸ Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have hmem : P.p (j + 1) ∈ s(b, c) := heq ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hmem with h | h
      · have := P.inj (j + 1) j hj1 hj (h.trans hjb.symm); omega
      · exact hc (j + 1) hj1 h
    have hbc' : b ≠ c := fun h => by
      rw [h] at hsb; exact hsb hsc
    refine ⟨n + 2, ⟨fun i => if i < n then P.p i else if i = n then b else c, ?_, ?_, ?_, ?_⟩,
      hn.add_even even_two, ?_⟩
    · simp [hn0, P.zero]
    · intro i j hi hj h
      by_cases hi' : i < n <;> by_cases hj' : j < n <;> simp only [hi', hj', ite_true,
        ite_false] at h
      · exact P.inj i j hi' hj' h
      · split_ifs at h with h1
        · exact absurd h (hb i hi')
        · exact absurd h (hc i hi')
      · split_ifs at h with h1
        · exact absurd h.symm (hb j hj')
        · exact absurd h.symm (hc j hj')
      · split_ifs at h with h1 h2 h2
        · omega
        · exact absurd h hbc'
        · exact absurd h.symm hbc'
        · omega
    · intro i hi he
      by_cases hi' : i + 1 < n
      · simp only [show i < n by omega, hi', ite_true]
        exact P.even_step i hi' he
      · have hin : i = n - 1 := by
          by_contra hne
          have : i = n := by omega
          subst this
          rcases hn with ⟨k, rfl⟩; rcases he with ⟨l, hl⟩; omega
        subst hin
        simp only [show n - 1 < n by omega, ite_true, show n - 1 + 1 = n by omega, lt_irrefl,
          ite_false]
        exact hPa ▸ hab
    · intro i hi ho
      by_cases hi' : i + 1 < n
      · simp only [show i < n by omega, hi', ite_true]
        exact P.odd_step i hi' ho
      · have hin : i = n := by
          by_contra hne
          have : i = n - 1 := by omega
          subst this
          rcases hn with ⟨k, rfl⟩; rcases ho with ⟨l, hl⟩; omega
        subst hin
        simp only [lt_irrefl, ite_false, ite_true, show ¬ (i + 1 < i) by omega,
          show i + 1 ≠ i by omega]
        exact hbc
    · simp


/-! ### Covered vertices after Subroutine 17.1 -/

section Reverse

variable [DecidableEq V] {M : Finset (Sym2 V)} {x : V → ℚ}

theorem _root_.Edmonds.AugPath.mem_evenEdges (P : AugPath E M x) {i : ℕ} (hi : i + 1 < P.n)
    (he : Even i) : P.edge i ∈ P.evenEdges :=
  mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, rfl⟩

/-- The first vertex of a reversed augmenting path is matched. -/
theorem _root_.Edmonds.AugPath.start_mem_cover_reverse (P : AugPath E M x) :
    P.p 0 ∈ cover P.reverse :=
  Edmonds.mem_cover.mpr ⟨P.edge 0, mem_union_right _ (P.mem_evenEdges (by have := P.two_le; omega)
    ⟨0, rfl⟩), Sym2.mem_mk_left _ _⟩

/-- Reversing an augmenting path unmatches no vertex of positive weight. -/
theorem _root_.Edmonds.AugPath.mem_cover_reverse (P : AugPath E M x) {v : V}
    (hv : v ∈ cover M) (hx : 0 < x v) : v ∈ cover P.reverse := by
  obtain ⟨e, he, hve⟩ := Edmonds.mem_cover.mp hv
  by_cases ho : e ∈ P.oddEdges
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
    obtain ⟨hi, hio⟩ := mem_filter.mp hi
    have hi := mem_range.mp hi
    rcases P.mem_edge_iff.mp hve with rfl | rfl
    · have he' : Even (i - 1) := by rcases hio with ⟨k, rfl⟩; exact ⟨k, by omega⟩
      refine Edmonds.mem_cover.mpr ⟨_, mem_union_right _ (P.mem_evenEdges (i := i - 1)
        (by omega) he'), ?_⟩
      rw [P.mem_edge_iff, show i - 1 + 1 = i by rcases hio with ⟨k, rfl⟩; omega]
      exact Or.inr rfl
    · by_cases hlast : i + 2 < P.n
      · exact Edmonds.mem_cover.mpr ⟨_, mem_union_right _ (P.mem_evenEdges (i := i + 1)
          (by omega) hio.add_one), Sym2.mem_mk_left _ _⟩
      · have hl : i + 1 = P.n - 1 := by omega
        rcases P.last with h | h
        · exact absurd (hl ▸ hv) h
        · rw [hl] at hx; exact absurd h hx.ne'
  · exact Edmonds.mem_cover.mpr ⟨e, mem_union_left _ (mem_sdiff.mpr ⟨he, ho⟩), hve⟩

end Reverse

/-! ### Augmenting paths in the tree (cases 1 and 2 of Subroutine 17.5, step 6(a)) -/

section Augment

variable [DecidableEq V] {σ : State V}

private theorem odd_succ_lt {n i : ℕ} (hn : Odd n) (hi : i < n) (ho : Odd i) : i + 1 < n := by
  rcases hn with ⟨k, rfl⟩; rcases ho with ⟨l, rfl⟩; omega

theorem Grows.tight {a b : V} (h : Grows E w σ a b) (hab : a ≠ b) :
    w s(a, b) = pot σ.x s(a, b) := by
  rw [pot_mk _ hab]; exact h.2.2

/-- **Case 1 of Subroutine 17.5.** A tight unmatched edge from the tree to an unmatched
vertex closes a tight augmenting path starting at the root. -/
theorem exists_aug_of_inner {side : V → Bool} (hB : IsBipartite E side) (hinv : Inv E w σ)
    (hv : Valid σ) {b : V} (hb : Inner E w σ b) (hbM : b ∉ cover σ.M) :
    ∃ P : AugPath E σ.M σ.x, P.p 0 = σ.r ∧
      ∀ i, i + 1 < P.n → w (P.edge i) = pot σ.x (P.edge i) := by
  have hsb : side b ≠ side σ.r := hb.side hB hinv.matching
  obtain ⟨a, ⟨n, P, hn, rfl⟩, hab⟩ := hb
  have hn0 : 0 < n := hn.pos
  have hbP : ∀ j < n, P.p j ≠ b := by
    intro j hj hjb
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [P.zero] at hjb; exact hsb (hjb ▸ rfl)
    · exact hbM (hjb ▸ P.mem_cover hj0 hj (odd_succ_lt hn hj))
  let q : ℕ → V := fun i => if i < n then P.p i else b
  have hq : ∀ i, i < n → q i = P.p i := fun i hi => by simp [q, hi]
  have hqn : q n = b := by simp [q]
  have hstep : ∀ i, i + 1 < n + 1 → q i ≠ q (i + 1) ∧ s(q i, q (i + 1)) ∈ E ∧
      w s(q i, q (i + 1)) = pot σ.x s(q i, q (i + 1)) := by
    intro i hi
    by_cases hi' : i + 1 < n
    · rw [hq i (by omega), hq (i + 1) hi']
      have hne : P.p i ≠ P.p (i + 1) := fun h => by
        have := P.inj i (i + 1) (by omega) hi' h; omega
      refine ⟨hne, P.edge_mem hinv.matching hi', ?_⟩
      rcases Nat.even_or_odd i with he | ho
      · exact (P.even_step i hi' he).tight hne
      · exact hinv.tight _ (P.odd_step i hi' ho)
    · have : i = n - 1 := by omega
      subst this
      rw [hq _ (by omega), show n - 1 + 1 = n by omega, hqn]
      exact ⟨hbP _ (by omega), hab.1, hab.tight (hbP _ (by omega))⟩
  refine ⟨⟨n + 1, q, by omega, ?_, fun i hi => (hstep i hi).2.1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j hi hj h
    by_cases hi' : i < n <;> by_cases hj' : j < n
    · rw [hq i hi', hq j hj'] at h; exact P.inj i j hi' hj' h
    · rw [hq i hi', show j = n by omega, hqn] at h; exact absurd h (hbP i hi')
    · rw [hq j hj', show i = n by omega, hqn] at h; exact absurd h.symm (hbP j hj')
    · omega
  · rw [hq 0 hn0, P.zero]; exact hv.1
  · left
    rw [show n + 1 - 1 = n by omega, hqn]; exact hbM
  · intro i hi ho
    have hi' : i + 1 < n := odd_succ_lt hn (by omega) ho
    change s(q i, q (i + 1)) ∈ σ.M
    rw [hq i (by omega), hq (i + 1) hi']
    exact P.odd_step i hi' ho
  · intro e he hqe
    rw [show n + 1 - 1 = n by omega, hqn] at hqe
    exact absurd (Edmonds.mem_cover.mpr ⟨e, he, hqe⟩) hbM
  · change q 0 = σ.r
    rw [hq 0 hn0, P.zero]
  · intro i hi
    exact (hstep i hi).2.2

/-- **Step 6(a) of Algorithm 17.6.** An outer vertex of weight `0` other than the root ends a
tight augmenting path starting at the root (the second kind in Definition 17.5). -/
theorem exists_aug_of_outer_zero (hinv : Inv E w σ) (hv : Valid σ) {c : V}
    (hc : Outer E w σ c) (hcr : c ≠ σ.r) (hx : σ.x c = 0) :
    ∃ P : AugPath E σ.M σ.x, P.p 0 = σ.r ∧
      ∀ i, i + 1 < P.n → w (P.edge i) = pot σ.x (P.edge i) := by
  obtain ⟨n, P, hn, rfl⟩ := hc
  have hn3 : 3 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd P.zero hcr
    · omega
  have hne : ∀ i, i + 1 < n → P.p i ≠ P.p (i + 1) := fun i hi h => by
    have := P.inj i (i + 1) (by omega) hi h; omega
  have hodd : Odd (n - 2) := by rcases hn with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have hlastM := P.odd_step (n - 2) (by omega) hodd
  rw [show n - 2 + 1 = n - 1 by omega] at hlastM
  refine ⟨⟨n, P.p, by omega, P.inj, fun i hi => P.edge_mem hinv.matching hi,
    P.zero ▸ hv.1, Or.inr hx, P.odd_step, ?_⟩, P.zero, ?_⟩
  · intro e he hve
    exact hinv.matching.disjoint e he _ hlastM _ hve (Sym2.mem_mk_right _ _)
  · intro i hi
    change w s(P.p i, P.p (i + 1)) = pot σ.x s(P.p i, P.p (i + 1))
    rcases Nat.even_or_odd i with he | ho
    · exact (P.even_step i hi he).tight (hne i hi)
    · exact hinv.tight _ (P.odd_step i hi ho)

end Augment


/-! ### Subroutine 17.4 on the tree -/

section Adjust

variable [DecidableEq V] [Fintype V]

variable (E w) in
/-- The outer vertices of the tree. -/
noncomputable def outerSet (σ : State V) : Finset V := by
  classical exact univ.filter (Outer E w σ)

variable (E w) in
/-- The inner vertices of the tree. -/
noncomputable def innerSet (σ : State V) : Finset V := by
  classical exact univ.filter (Inner E w σ)

omit [DecidableEq V] in
theorem mem_outerSet {σ : State V} {v : V} : v ∈ outerSet E w σ ↔ Outer E w σ v := by
  unfold outerSet; simp

omit [DecidableEq V] in
theorem mem_innerSet {σ : State V} {v : V} : v ∈ innerSet E w σ ↔ Inner E w σ v := by
  unfold innerSet; simp

variable (E w) in
/-- An edge from an outer vertex to a vertex outside the tree. -/
def Leaving (σ : State V) (e : Sym2 V) : Prop :=
  ∃ a b, e = s(a, b) ∧ Outer E w σ a ∧ ¬ Outer E w σ b ∧ ¬ Inner E w σ b

variable (E w) in
/-- `Δ₁ = min_{v ∈ 𝒪} xᵥ`. -/
noncomputable def delta1 (σ : State V) : ℚ :=
  (outerSet E w σ).inf' ⟨σ.r, mem_outerSet.mpr (outer_root σ)⟩ σ.x

variable (E w) in
/-- The slacks `xᵢ + xⱼ - wᵢⱼ` of the edges leaving the tree. -/
noncomputable def slacks (σ : State V) : Finset ℚ := by
  classical exact (E.filter (Leaving E w σ)).image fun e => pot σ.x e - w e

variable (E w) in
/-- `Δ = min(Δ₁, Δ₂)`, with `Δ₂` the least slack of an edge leaving the tree (`Δ = Δ₁` if no
edge leaves the tree). -/
noncomputable def delta (σ : State V) : ℚ :=
  if h : (slacks E w σ).Nonempty then min (delta1 E w σ) ((slacks E w σ).min' h)
  else delta1 E w σ

variable (E w) in
/-- **Subroutine 17.4**: the new vertex weights. -/
noncomputable def newX (σ : State V) : V → ℚ :=
  adjust (outerSet E w σ) (innerSet E w σ) (delta E w σ) σ.x

omit [Fintype V] in
theorem mem_slacks {σ : State V} {q : ℚ} :
    q ∈ slacks E w σ ↔ ∃ e ∈ E, Leaving E w σ e ∧ pot σ.x e - w e = q := by
  unfold slacks; simp [and_assoc]

theorem delta_le_delta1 (σ : State V) : delta E w σ ≤ delta1 E w σ := by
  unfold delta; split_ifs <;> simp

theorem delta_le_x {σ : State V} {v : V} (hv : Outer E w σ v) : delta E w σ ≤ σ.x v :=
  (delta_le_delta1 σ).trans (inf'_le _ (mem_outerSet.mpr hv))

theorem delta_le_slack {σ : State V} {e : Sym2 V} (he : e ∈ E) (hl : Leaving E w σ e) :
    delta E w σ ≤ pot σ.x e - w e := by
  have hmem : pot σ.x e - w e ∈ slacks E w σ := mem_slacks.mpr ⟨e, he, hl, rfl⟩
  unfold delta
  split_ifs with h
  · exact (min_le_right _ _).trans (min'_le _ _ hmem)
  · exact absurd ⟨_, hmem⟩ h

theorem delta_cases (σ : State V) :
    delta E w σ = delta1 E w σ ∨
      ∃ e ∈ E, Leaving E w σ e ∧ delta E w σ = pot σ.x e - w e := by
  unfold delta
  split_ifs with h
  · rcases min_choice (delta1 E w σ) ((slacks E w σ).min' h) with h1 | h1
    · exact Or.inl h1
    · obtain ⟨e, he, hl, heq⟩ := mem_slacks.mp (min'_mem _ h)
      exact Or.inr ⟨e, he, hl, h1.trans heq.symm⟩
  · exact Or.inl rfl

theorem delta_nonneg {σ : State V} (hinv : Inv E w σ) : 0 ≤ delta E w σ := by
  rcases delta_cases σ with h | ⟨e, he, -, h⟩
  · rw [h]; exact le_inf' _ _ fun v _ => hinv.nonneg v
  · rw [h]; linarith [hinv.feasible e he]

variable {side : V → Bool}

omit [DecidableEq V] in
theorem disjoint_outer_inner (hB : IsBipartite E side) {σ : State V} (hM : IsMatching E σ.M) :
    Disjoint (outerSet E w σ) (innerSet E w σ) :=
  Finset.disjoint_left.mpr fun _ ho hi =>
    not_outer_and_inner hB hM (mem_outerSet.mp ho) (mem_innerSet.mp hi)

theorem newX_outer {σ : State V} {v : V} (hv : Outer E w σ v) :
    newX E w σ v = σ.x v - delta E w σ := by
  simp [newX, adjust, mem_outerSet.mpr hv]

theorem newX_inner (hB : IsBipartite E side) {σ : State V} (hM : IsMatching E σ.M) {v : V}
    (hv : Inner E w σ v) : newX E w σ v = σ.x v + delta E w σ := by
  have hO : ¬ Outer E w σ v := fun h => not_outer_and_inner hB hM h hv
  simp [newX, adjust, mem_outerSet, hO, mem_innerSet.mpr hv]

theorem newX_outside {σ : State V} {v : V} (hO : ¬ Outer E w σ v) (hI : ¬ Inner E w σ v) :
    newX E w σ v = σ.x v := by
  simp [newX, adjust, mem_outerSet, mem_innerSet, hO, hI]

/-- Outer-inner pairs keep their potential: tree edges stay tight. -/
theorem newX_add (hB : IsBipartite E side) {σ : State V} (hM : IsMatching E σ.M) {a b : V}
    (ha : Outer E w σ a) (hb : Inner E w σ b) :
    newX E w σ a + newX E w σ b = σ.x a + σ.x b := by
  rw [newX_outer ha, newX_inner hB hM hb]; ring

omit [Fintype V] in
/-- A matched edge meeting the tree joins an outer and an inner vertex. -/
theorem matched_pair (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) (hv : Valid σ)
    {e : Sym2 V} (he : e ∈ σ.M) {u : V}
    (hue : u ∈ e) (hu : Outer E w σ u ∨ Inner E w σ u) :
    ∃ a b, e = s(a, b) ∧ Outer E w σ a ∧ Inner E w σ b := by
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hue
  rcases hu with hu | hu
  · have hur : u ≠ σ.r := fun h => hv.1 (h ▸ Edmonds.mem_cover.mpr ⟨_, he, hue⟩)
    obtain ⟨n, P, hn, hPu⟩ := hu
    have hn3 : 3 ≤ n := by
      rcases hn with ⟨k, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (hPu.symm.trans P.zero) hur
      · omega
    have hodd : Odd (n - 2) := by rcases hn with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    have hlastM := P.odd_step (n - 2) (by omega) hodd
    rw [show n - 2 + 1 = n - 1 by omega, hPu] at hlastM
    have heq := hinv.matching.disjoint _ he _ hlastM u (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_right _ _)
    have hev : Even (n - 3) := by rcases hn with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    have hgrow := P.even_step (n - 3) (by omega) hev
    rw [show n - 3 + 1 = n - 2 by omega] at hgrow
    refine ⟨u, P.p (n - 2), heq.trans Sym2.eq_swap, ⟨n, P, hn, hPu⟩, P.p (n - 3), ?_, hgrow⟩
    exact ⟨n - 2, P.take (n - 2) (by omega), hodd, by
      simp [AltPath.take, show n - 2 - 1 = n - 3 by omega]⟩
  · exact ⟨v, u, Sym2.eq_swap, by
      obtain ⟨a, ha, hau⟩ := hu
      exact ha.grow hB hinv.matching hau he, hu⟩

end Adjust

/-! ### The steps of the algorithm -/

section Steps

variable [DecidableEq V] [Fintype V]

variable (E w) in
/-- One step of Algorithm 17.6 on a bipartite graph. -/
inductive Step : State V → State V → Prop
  /-- Reverse a tight augmenting path starting at the root (Subroutine 17.1, steps 4 and
  6(a)), then start a new tree at any vertex. -/
  | augment {σ : State V} (hv : Valid σ) (P : AugPath E σ.M σ.x) (h0 : P.p 0 = σ.r)
      (ht : ∀ i, i + 1 < P.n → w (P.edge i) = pot σ.x (P.edge i)) (r' : V) :
      Step σ ⟨P.reverse, σ.x, r'⟩
  /-- The tree cannot grow and contains no augmenting path: adjust the weights by `Δ`
  (Subroutine 17.4, step 6). -/
  | adjust {σ : State V} (hv : Valid σ) (hI : ∀ b, Inner E w σ b → b ∈ cover σ.M)
      (hO : ∀ c, Outer E w σ c → c ≠ σ.r → σ.x c ≠ 0) :
      Step σ ⟨σ.M, newX E w σ, σ.r⟩
  /-- The root is matched or has weight `0`: start a new tree at an unmatched vertex of
  positive weight (step 2). -/
  | reroot {σ : State V} (hv : ¬ Valid σ) (r' : V) (hr' : r' ∉ cover σ.M)
      (hx : 0 < σ.x r') : Step σ ⟨σ.M, σ.x, r'⟩

variable {side : V → Bool}

/-- **The invariants are preserved.** Every step keeps a matching with tight matched edges
(Eq. (17.6)) and nonnegative feasible weights (Eq. (17.7)). -/
theorem Step.inv (hB : IsBipartite E side) {σ τ : State V} (hinv : Inv E w σ)
    (h : Step E w σ τ) : Inv E w τ := by
  cases h with
  | augment hv P h0 ht r' =>
    exact ⟨P.reverse_isMatching hinv.matching, hinv.nonneg, hinv.feasible,
      P.reverse_tight w hinv.tight ht⟩
  | adjust hv hI hO =>
    have hM := hinv.matching
    refine ⟨hM, adjust_nonneg hinv.nonneg (delta_nonneg hinv)
      (fun v hv => delta_le_x (mem_outerSet.mp hv)), ?_, ?_⟩
    · refine adjust_feasible hB.loopless (delta_nonneg hinv) hinv.feasible ?_ ?_
      · intro a b hab ha hbO hbI
        exact delta_le_slack hab ⟨a, b, rfl, mem_outerSet.mp ha, fun h => hbO
          (mem_outerSet.mpr h), fun h => hbI (mem_innerSet.mpr h)⟩
      · intro a b hab ha hb
        exact absurd hab (no_outer_outer_edge hB hM (mem_outerSet.mp ha) (mem_outerSet.mp hb))
    · intro e he
      by_cases hmeet : ∃ u ∈ e, Outer E w σ u ∨ Inner E w σ u
      · obtain ⟨u, hue, hu⟩ := hmeet
        obtain ⟨a, b, rfl, ha, hb⟩ := matched_pair hB hinv hv he hue hu
        have hab : a ≠ b := fun h => not_outer_and_inner hB hM ha (h ▸ hb)
        change w s(a, b) = pot (newX E w σ) s(a, b)
        rw [pot_mk _ hab, newX_add hB hM ha hb, ← pot_mk _ hab]
        exact hinv.tight _ he
      · push Not at hmeet
        change w e = pot (newX E w σ) e
        rw [hinv.tight e he]
        refine (pot_adjust_of_outside _ _ fun v hv hvT => ?_).symm
        rcases mem_union.mp hvT with h | h
        · exact (hmeet v hv).1 (mem_outerSet.mp h)
        · exact (hmeet v hv).2 (mem_innerSet.mp h)
  | reroot hv r' hr' hx => exact ⟨hinv.matching, hinv.nonneg, hinv.feasible, hinv.tight⟩


/-! ### Monotonicity of the tree under Subroutine 17.4 -/

/-- The state after the weight adjustment. -/
noncomputable abbrev adjusted (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (σ : State V) : State V :=
  ⟨σ.M, newX E w σ, σ.r⟩

theorem Grows.adjusted (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) {a b : V}
    (ha : Outer E w σ a) (h : Grows E w σ a b) : Grows E w (adjusted E w σ) a b :=
  ⟨h.1, h.2.1, h.2.2.trans (newX_add hB hinv.matching ha ⟨a, ha, h⟩).symm⟩

/-- Every alternating path of the tree survives the weight adjustment. -/
def AltPath.adjusted (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) {n : ℕ}
    (P : AltPath E w σ n) : AltPath E w (adjusted E w σ) n where
  p := P.p
  zero := P.zero
  inj := P.inj
  even_step i hi he := (P.even_step i hi he).adjusted hB hinv
    ⟨i + 1, P.take (i + 1) (by omega), he.add_one, by simp [AltPath.take]⟩
  odd_step := P.odd_step

theorem Outer.adjusted (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) {c : V}
    (h : Outer E w σ c) : Outer E w (adjusted E w σ) c := by
  obtain ⟨n, P, hn, rfl⟩ := h
  exact ⟨n, P.adjusted hB hinv, hn, rfl⟩

theorem Inner.adjusted (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) {b : V}
    (h : Inner E w σ b) : Inner E w (adjusted E w σ) b := by
  obtain ⟨a, ha, hab⟩ := h
  exact ⟨a, ha.adjusted hB hinv, hab.adjusted hB hinv ha⟩

end Steps

/-! ### Termination -/

section Termination

variable [DecidableEq V] [Fintype V] {side : V → Bool}

/-- The unmatched vertices of positive weight. -/
def unmatchedPos (σ : State V) : Finset V := univ.filter fun v => v ∉ cover σ.M ∧ 0 < σ.x v

variable (E w) in
/-- The vertices of the tree. -/
noncomputable def reachSet (σ : State V) : Finset V := by
  classical exact univ.filter fun v => Outer E w σ v ∨ Inner E w σ v

variable (E w) in
/-- `0` if the tree has an outer vertex of weight `0` other than the root, `1` otherwise. -/
noncomputable def zeroFlag (σ : State V) : ℕ := by
  classical exact if ∃ c, Outer E w σ c ∧ c ≠ σ.r ∧ σ.x c = 0 then 0 else 1

/-- `0` if the root is admissible, `1` otherwise. -/
noncomputable def rootFlag (σ : State V) : ℕ := by
  classical exact if Valid σ then 0 else 1

variable (E w) in
/-- The termination measure, compared lexicographically. -/
noncomputable def measure (σ : State V) : ℕ × ℕ × ℕ × ℕ :=
  ((unmatchedPos σ).card, rootFlag σ, (univ \ reachSet E w σ).card, zeroFlag E w σ)

/-- The lexicographic order on four natural numbers. -/
def Lex4 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem lex4_wellFounded : WellFounded Lex4 :=
  wellFounded_lt.prod_lex (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt))

omit [Fintype V] in
theorem mem_unmatchedPos [Fintype V] {σ : State V} {v : V} :
    v ∈ unmatchedPos σ ↔ v ∉ cover σ.M ∧ 0 < σ.x v := by
  simp [unmatchedPos]

omit [DecidableEq V] in
theorem mem_reachSet {σ : State V} {v : V} :
    v ∈ reachSet E w σ ↔ Outer E w σ v ∨ Inner E w σ v := by
  unfold reachSet; simp

omit [Fintype V] in
theorem rootFlag_of_valid {σ : State V} (h : Valid σ) : rootFlag σ = 0 := by
  simp [rootFlag, h]

omit [Fintype V] in
theorem rootFlag_of_not_valid {σ : State V} (h : ¬ Valid σ) : rootFlag σ = 1 := by
  simp [rootFlag, h]

theorem zeroFlag_eq_zero {σ : State V} {c : V} (hc : Outer E w σ c) (hcr : c ≠ σ.r)
    (hx : σ.x c = 0) : zeroFlag E w σ = 0 := by
  have : ∃ c, Outer E w σ c ∧ c ≠ σ.r ∧ σ.x c = 0 := ⟨c, hc, hcr, hx⟩
  simp [zeroFlag, this]

theorem zeroFlag_eq_one {σ : State V} (h : ∀ c, Outer E w σ c → c ≠ σ.r → σ.x c ≠ 0) :
    zeroFlag E w σ = 1 := by
  have : ¬ ∃ c, Outer E w σ c ∧ c ≠ σ.r ∧ σ.x c = 0 := fun ⟨c, hc, hcr, hx⟩ => h c hc hcr hx
  simp [zeroFlag, this]

/-- Reversing a tight augmenting path from the root removes the root from the unmatched
vertices of positive weight and adds none. -/
theorem card_unmatchedPos_augment {σ : State V} (hv : Valid σ) (P : AugPath E σ.M σ.x)
    (h0 : P.p 0 = σ.r) (r' : V) :
    (unmatchedPos (⟨P.reverse, σ.x, r'⟩ : State V)).card < (unmatchedPos σ).card := by
  have hsub : unmatchedPos (⟨P.reverse, σ.x, r'⟩ : State V) ⊆ (unmatchedPos σ).erase σ.r := by
    intro v hv'
    obtain ⟨hvc, hvx⟩ := mem_unmatchedPos.mp hv'
    refine mem_erase.mpr ⟨fun h => hvc (h ▸ h0 ▸ P.start_mem_cover_reverse), ?_⟩
    exact mem_unmatchedPos.mpr ⟨fun h => hvc (P.mem_cover_reverse h hvx), hvx⟩
  calc _ ≤ ((unmatchedPos σ).erase σ.r).card := card_le_card hsub
    _ < _ := card_erase_lt_of_mem (mem_unmatchedPos.mpr hv)

/-- **Each step decreases the measure.** -/
theorem measure_lt (hB : IsBipartite E side) {σ τ : State V} (hinv : Inv E w σ)
    (h : Step E w σ τ) : Lex4 (measure E w τ) (measure E w σ) := by
  cases h with
  | augment hv P h0 ht r' =>
    exact Prod.Lex.left _ _ (card_unmatchedPos_augment hv P h0 r')
  | reroot hv r' hr' hx =>
    refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
    rw [rootFlag_of_not_valid hv, rootFlag_of_valid ⟨hr', hx⟩]
    exact Nat.zero_lt_one
  | adjust hv hI hO =>
    change Lex4 (measure E w (adjusted E w σ)) (measure E w σ)
    have hΔ := delta_nonneg hinv
    -- no unmatched vertex gains weight
    have hsub : unmatchedPos (adjusted E w σ) ⊆ unmatchedPos σ := by
      intro v hv'
      obtain ⟨hvc, hvx⟩ := mem_unmatchedPos.mp hv'
      refine mem_unmatchedPos.mpr ⟨hvc, ?_⟩
      by_cases hO' : Outer E w σ v
      · change 0 < newX E w σ v at hvx
        rw [newX_outer hO'] at hvx; linarith
      · by_cases hI' : Inner E w σ v
        · exact absurd (hI v hI') hvc
        · change 0 < newX E w σ v at hvx
          rwa [newX_outside hO' hI'] at hvx
    have hc1 := card_le_card hsub
    -- the tree never shrinks
    have hreach : reachSet E w σ ⊆ reachSet E w (adjusted E w σ) := by
      intro v hv'
      rcases mem_reachSet.mp hv' with h | h
      · exact mem_reachSet.mpr (Or.inl (h.adjusted hB hinv))
      · exact mem_reachSet.mpr (Or.inr (h.adjusted hB hinv))
    have hc3 : (univ \ reachSet E w (adjusted E w σ)).card ≤ (univ \ reachSet E w σ).card :=
      card_le_card (sdiff_subset_sdiff (subset_refl _) hreach)
    simp only [measure, Lex4, Prod.lex_def]
    by_cases hr : 0 < newX E w σ σ.r
    · have hv' : Valid (adjusted E w σ) := ⟨hv.1, hr⟩
      rw [rootFlag_of_valid hv', rootFlag_of_valid hv]
      have key : (univ \ reachSet E w (adjusted E w σ)).card < (univ \ reachSet E w σ).card ∨
          zeroFlag E w (adjusted E w σ) = 0 ∧ zeroFlag E w σ = 1 := by
        rcases delta_cases σ with hd | ⟨e, he, ⟨a, b, rfl, ha, hbO, hbI⟩, hd⟩
        · -- `Δ = Δ₁`: an outer vertex other than the root reaches weight `0`
          right
          obtain ⟨v, hvO, hvx⟩ := exists_mem_eq_inf' (s := outerSet E w σ)
            ⟨σ.r, mem_outerSet.mpr (outer_root σ)⟩ σ.x
          have hvO := mem_outerSet.mp hvO
          have hv0 : newX E w σ v = 0 := by
            rw [newX_outer hvO, hd]; unfold delta1; rw [hvx]; ring
          have hvr : v ≠ σ.r := fun h => by rw [h] at hv0; exact hr.ne' hv0
          exact ⟨zeroFlag_eq_zero (hvO.adjusted hB hinv) hvr hv0, zeroFlag_eq_one hO⟩
        · -- `Δ = Δ₂`: the edge `ab` becomes tight and `b` joins the tree
          left
          have hab : a ≠ b := fun h => hbO (h ▸ ha)
          have hnotM : s(a, b) ∉ σ.M := by
            intro hm
            obtain ⟨a', b', heq, ha', hb'⟩ :=
              matched_pair hB hinv hv hm (Sym2.mem_mk_left _ _) (Or.inl ha)
            rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · exact hbI hb'
            · exact hbO ha'
          have hgrow : Grows E w (adjusted E w σ) a b := by
            refine ⟨he, hnotM, ?_⟩
            change w s(a, b) = newX E w σ a + newX E w σ b
            rw [newX_outer ha, newX_outside hbO hbI, hd, pot_mk _ hab]; ring
          refine card_lt_card ⟨sdiff_subset_sdiff (subset_refl _) hreach, fun hsub' => ?_⟩
          have hb : b ∈ univ \ reachSet E w σ := mem_sdiff.mpr ⟨mem_univ _, fun h =>
            (mem_reachSet.mp h).elim hbO hbI⟩
          have := mem_sdiff.mp (hsub' hb)
          exact this.2 (mem_reachSet.mpr (Or.inr ⟨a, ha.adjusted hB hinv, hgrow⟩))
      omega
    · -- the root reaches weight `0`
      have hlt : (unmatchedPos (adjusted E w σ)).card < (unmatchedPos σ).card := by
        refine card_lt_card ⟨hsub, fun h' => ?_⟩
        have := mem_unmatchedPos.mp (h' (mem_unmatchedPos.mpr hv))
        exact hr this.2
      exact Or.inl hlt

/-- **Termination of Algorithm 17.6 on bipartite graphs.** No infinite sequence of steps
starts from a state satisfying the invariants. -/
theorem step_wellFounded (hB : IsBipartite E side) :
    WellFounded (fun τ σ : State V => Inv E w σ ∧ Step E w σ τ) :=
  Subrelation.wf (fun h => measure_lt hB h.1 h.2)
    (InvImage.wf (measure E w) lex4_wellFounded)

/-- Runs preserve the invariants. -/
theorem inv_of_run (hB : IsBipartite E side) {σ τ : State V}
    (h : Relation.ReflTransGen (Step E w) σ τ) (hinv : Inv E w σ) : Inv E w τ := by
  induction h with
  | refl => exact hinv
  | tail _ hst ih => exact hst.inv hB ih

/-- No infinite run: every sequence of steps from a state with the invariants is finite. -/
theorem no_infinite_run (hB : IsBipartite E side) {f : ℕ → State V} (h0 : Inv E w (f 0))
    (hf : ∀ n, Step E w (f n) (f (n + 1))) : False := by
  have hinv : ∀ n, Inv E w (f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hf n).inv hB ih
  obtain ⟨n, hn⟩ := (step_wellFounded (E := E) (w := w) hB).not_rel_apply_succ f
  exact hn ⟨hinv n, hf n⟩

end Termination

/-! ### Correctness -/

section Correctness

variable [DecidableEq V] [Fintype V] {side : V → Bool}

/-- **When no step applies, every unmatched vertex has weight `0`** (the termination
condition stated after Algorithm 17.6). -/
theorem unmatched_zero_of_terminal (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ)
    (hterm : ∀ τ, ¬ Step E w σ τ) : ∀ v, v ∉ cover σ.M → σ.x v = 0 := by
  intro u hu
  by_contra hxu
  have hpos : 0 < σ.x u := lt_of_le_of_ne (hinv.nonneg u) (Ne.symm hxu)
  by_cases hv : Valid σ
  · by_cases hI : ∀ b, Inner E w σ b → b ∈ cover σ.M
    · by_cases hO : ∀ c, Outer E w σ c → c ≠ σ.r → σ.x c ≠ 0
      · exact hterm _ (Step.adjust hv hI hO)
      · push Not at hO
        obtain ⟨c, hc, hcr, hx⟩ := hO
        obtain ⟨P, h0, ht⟩ := exists_aug_of_outer_zero hinv hv hc hcr hx
        exact hterm _ (Step.augment hv P h0 ht σ.r)
    · push Not at hI
      obtain ⟨b, hb, hbM⟩ := hI
      obtain ⟨P, h0, ht⟩ := exists_aug_of_inner hB hinv hv hb hbM
      exact hterm _ (Step.augment hv P h0 ht σ.r)
  · exact hterm _ (Step.reroot hv u hu hpos)

/-- **Correctness.** When no step applies, the matching is a maximum-weight matching. -/
theorem isMaxWeight_of_terminal (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ)
    (hterm : ∀ τ, ¬ Step E w σ τ) : IsMaxWeight E w σ.M :=
  isMaxWeight_of_vertex_certificate σ.x hB.loopless hinv.matching hinv.nonneg hinv.feasible
    hinv.tight (unmatched_zero_of_terminal hB hinv hterm)

/-- From every state with the invariants some run reaches a state where no step applies. -/
theorem exists_terminal_of_inv (hB : IsBipartite E side) {σ : State V} (hinv : Inv E w σ) :
    ∃ τ, Relation.ReflTransGen (Step E w) σ τ ∧ Inv E w τ ∧ ∀ ρ, ¬ Step E w τ ρ := by
  revert hinv
  refine (step_wellFounded (E := E) (w := w) hB).induction σ
    (C := fun σ => Inv E w σ → ∃ τ, Relation.ReflTransGen (Step E w) σ τ ∧ Inv E w τ ∧
      ∀ ρ, ¬ Step E w τ ρ) ?_
  intro σ ih hinv
  by_cases h : ∃ ρ, Step E w σ ρ
  · obtain ⟨ρ, hρ⟩ := h
    obtain ⟨τ, hrun, hτ, hterm⟩ := ih ρ ⟨hinv, hρ⟩ (hρ.inv hB hinv)
    exact ⟨τ, Relation.ReflTransGen.head hρ hrun, hτ, hterm⟩
  · push Not at h
    exact ⟨σ, .refl, hinv, h⟩

variable (E w) in
/-- **Step 1 of Algorithm 17.6** over `ℚ`: `xᵢ = max(0, maxⱼ wᵢⱼ) / 2`. -/
noncomputable def initX (v : V) : ℚ := (E.filter (v ∈ ·)).fold max 0 w / 2

variable (E w) in
/-- The initial state `M = ∅`, `x = initX`, with root `r`. -/
noncomputable def init (r : V) : State V := ⟨∅, initX E w, r⟩

omit [Fintype V] in
theorem le_fold_incident {e : Sym2 V} (he : e ∈ E) {v : V} (hv : v ∈ e) :
    w e ≤ (E.filter (v ∈ ·)).fold max 0 w :=
  (le_fold_max _).mpr (Or.inr ⟨e, mem_filter.mpr ⟨he, hv⟩, le_rfl⟩)

omit [Fintype V] in
theorem inv_init (hB : IsBipartite E side) (r : V) : Inv E w (init E w r) where
  matching := IsMatching.empty E
  nonneg v := div_nonneg ((le_fold_max _).mpr (Or.inl le_rfl)) zero_le_two
  feasible e he := by
    induction e using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := fun h => hB a b he (h ▸ rfl)
      have h1 := le_fold_incident (w := w) he (Sym2.mem_mk_left a b)
      have h2 := le_fold_incident (w := w) he (Sym2.mem_mk_right a b)
      change w s(a, b) ≤ pot (initX E w) s(a, b)
      rw [pot_mk _ hab, initX, initX]
      linarith
  tight e he := absurd he (notMem_empty e)

/-- **Algorithm 17.6 on a bipartite graph.** Started from `M = ∅` and the weights of step 1,
with any root: every run is finite, a terminal state is reachable, and the matching of every
reachable terminal state is a maximum-weight matching. -/
theorem algorithm_correct (hB : IsBipartite E side) (r : V) :
    (¬ ∃ f : ℕ → State V, f 0 = init E w r ∧ ∀ n, Step E w (f n) (f (n + 1))) ∧
      (∃ τ, Relation.ReflTransGen (Step E w) (init E w r) τ ∧ ∀ ρ, ¬ Step E w τ ρ) ∧
      ∀ τ, Relation.ReflTransGen (Step E w) (init E w r) τ → (∀ ρ, ¬ Step E w τ ρ) →
        IsMaxWeight E w τ.M := by
  refine ⟨fun ⟨f, h0, hf⟩ => no_infinite_run hB (h0 ▸ inv_init hB r) hf, ?_, ?_⟩
  · obtain ⟨τ, hrun, -, hterm⟩ := exists_terminal_of_inv hB (inv_init (w := w) hB r)
    exact ⟨τ, hrun, hterm⟩
  · intro τ hrun hterm
    exact isMaxWeight_of_terminal hB (inv_of_run hB hrun (inv_init hB r)) hterm

theorem exists_terminal_run (hB : IsBipartite E side) (r : V) :
    ∃ τ, Relation.ReflTransGen (Step E w) (init E w r) τ ∧ (∀ ρ, ¬ Step E w τ ρ) ∧
      IsMaxWeight E w τ.M := by
  obtain ⟨τ, hrun, hτ, hterm⟩ := exists_terminal_of_inv hB (inv_init (w := w) hB r)
  exact ⟨τ, hrun, hterm, isMaxWeight_of_terminal hB hτ hterm⟩

end Correctness

/-! ### Egerváry's theorem: strong duality on bipartite graphs -/

section Duality

variable [DecidableEq V] [Fintype V] {side : V → Bool}

omit [Fintype V] in
/-- Weak duality for vertex weights: a matching weighs at most `∑ yᵥ` for any feasible
nonnegative `y`. -/
theorem weight_le_sum {M : Finset (Sym2 V)} [Fintype V] (hM : IsMatching E M) {y : V → ℚ}
    (hy : ∀ v, 0 ≤ y v) (hf : ∀ e ∈ E, w e ≤ pot y e) : weight w M ≤ ∑ v, y v :=
  calc weight w M ≤ ∑ e ∈ M, pot y e := sum_le_sum fun e he => hf e (hM.subset he)
    _ = ∑ v ∈ cover M, y v := sum_pot hM y
    _ ≤ ∑ v, y v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => hy v

omit [Fintype V] in
theorem weight_eq_sum [Fintype V] {M : Finset (Sym2 V)} (hM : IsMatching E M) {x : V → ℚ}
    (ht : ∀ e ∈ M, w e = pot x e) (hz : ∀ v, v ∉ cover M → x v = 0) :
    weight w M = ∑ v, x v := by
  rw [weight, sum_congr rfl ht, sum_pot hM]
  exact sum_subset (subset_univ _) fun v _ hv => hz v hv

omit [Fintype V] in
/-- **Existence of optimal dual variables.** On a bipartite graph some matching and some
nonnegative feasible vertex weights satisfy complementary slackness. -/
theorem exists_vertex_certificate [Finite V] (hB : IsBipartite E side) :
    ∃ M x, IsMatching E M ∧ (∀ v, 0 ≤ x v) ∧ (∀ e ∈ E, w e ≤ pot x e) ∧
      (∀ e ∈ M, w e = pot x e) ∧ ∀ v, v ∉ cover M → x v = 0 := by
  have := Fintype.ofFinite V
  cases isEmpty_or_nonempty V with
  | inl hV =>
    refine ⟨∅, 0, IsMatching.empty E, fun _ => le_rfl, fun e _ => ?_, by simp,
      fun v => isEmptyElim v⟩
    induction e using Sym2.ind with
    | mk a b => exact isEmptyElim a
  | inr hV =>
    obtain ⟨r⟩ := hV
    obtain ⟨τ, -, hτ, hterm⟩ := exists_terminal_of_inv hB (inv_init (w := w) hB r)
    exact ⟨τ.M, τ.x, hτ.matching, hτ.nonneg, hτ.feasible, hτ.tight,
      unmatched_zero_of_terminal hB hτ hterm⟩

/-- **Egerváry's theorem.** On a bipartite graph the maximum weight of a matching equals the
minimum of `∑ xᵥ` over nonnegative vertex weights satisfying Eq. (17.7). -/
theorem strong_duality (hB : IsBipartite E side) :
    ∃ M x, IsMaxWeight E w M ∧ (∀ v, 0 ≤ x v) ∧ (∀ e ∈ E, w e ≤ pot x e) ∧
      weight w M = ∑ v, x v ∧
      ∀ y : V → ℚ, (∀ v, 0 ≤ y v) → (∀ e ∈ E, w e ≤ pot y e) → ∑ v, x v ≤ ∑ v, y v := by
  obtain ⟨M, x, hM, hx, hf, ht, hz⟩ := exists_vertex_certificate (w := w) hB
  have heq := weight_eq_sum hM ht hz
  exact ⟨M, x, isMaxWeight_of_vertex_certificate x hB.loopless hM hx hf ht hz, hx, hf, heq,
    fun y hy hfy => heq ▸ weight_le_sum hM hy hfy⟩

/-- **Complementary slackness for every optimum.** If `M` is any maximum-weight matching and
`y` any optimal dual, then every edge of `M` is tight and every vertex left unmatched by `M`
has weight `0`. -/
theorem slack_of_isMaxWeight (hB : IsBipartite E side) {M : Finset (Sym2 V)}
    (hM : IsMaxWeight E w M) {y : V → ℚ} (hy : ∀ v, 0 ≤ y v) (hf : ∀ e ∈ E, w e ≤ pot y e)
    (hopt : ∀ z : V → ℚ, (∀ v, 0 ≤ z v) → (∀ e ∈ E, w e ≤ pot z e) → ∑ v, y v ≤ ∑ v, z v) :
    (∀ e ∈ M, w e = pot y e) ∧ ∀ v, v ∉ cover M → y v = 0 := by
  obtain ⟨M₀, x, hM₀, hx, hfx, heq, -⟩ := strong_duality (w := w) hB
  have hw : weight w M = ∑ v, y v := le_antisymm (weight_le_sum hM.1 hy hf)
    ((hopt x hx hfx).trans (heq ▸ hM.2 M₀ hM₀.1))
  have hsplit := sum_sdiff (f := y) (subset_univ (cover M))
  have hpot := sum_pot hM.1 y
  have h1 : ∀ e ∈ M, 0 ≤ pot y e - w e := fun e he => by linarith [hf e (hM.1.subset he)]
  have h2 : ∀ v ∈ univ \ cover M, 0 ≤ y v := fun v _ => hy v
  have hzero : ∑ e ∈ M, (pot y e - w e) + ∑ v ∈ univ \ cover M, y v = 0 := by
    rw [sum_sub_distrib, hpot, ← weight]
    linarith
  rw [add_eq_zero_iff_of_nonneg (sum_nonneg h1) (sum_nonneg h2)] at hzero
  refine ⟨fun e he => ?_, fun v hv => ?_⟩
  · have := (sum_eq_zero_iff_of_nonneg h1).mp hzero.1 e he
    linarith
  · exact (sum_eq_zero_iff_of_nonneg h2).mp hzero.2 v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)

end Duality

/-! ### `Δ₂` as printed in Eq. (17.10) -/

section BookDelta2

/-- The example graph: root `0`, inner vertices `1, 3`, outer vertices `2, 4`, and an extra
edge `23` from an outer to an inner vertex. -/
def d2Graph : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(0, 3), s(3, 4), s(2, 3)}

/-- The weights: `9` on the edge `23`, `10` elsewhere. -/
def d2Weight (e : Sym2 (Fin 5)) : ℚ := if e = s(2, 3) then 9 else 10

/-- The matching `{12, 34}`. -/
def d2M : Finset (Sym2 (Fin 5)) := {s(1, 2), s(3, 4)}

/-- The vertex weights `x = (10, 0, 10, 0, 10)`. -/
def d2X : Fin 5 → ℚ := ![10, 0, 10, 0, 10]

/-- The state with root `0`. -/
def d2State : State (Fin 5) := ⟨d2M, d2X, 0⟩

/-- The two sides `{0, 2, 4}` and `{1, 3}`. -/
def d2Side (v : Fin 5) : Bool := decide (v = 1 ∨ v = 3)

theorem d2_bipartite : IsBipartite d2Graph d2Side := by
  intro a b h
  simp only [d2Graph, mem_insert, mem_singleton, Sym2.eq_iff] at h
  fin_cases a <;> fin_cases b <;> simp_all [d2Side]

theorem d2_matching : IsMatching d2Graph d2M := by
  refine ⟨by decide, ?_⟩
  intro e he f hf v hve hvf
  simp only [d2M, mem_insert, mem_singleton] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    first
    | rfl
    | (rw [Sym2.mem_iff] at hve hvf
       rcases hve with rfl | rfl <;> rcases hvf with h | h <;> exact absurd h (by decide))

theorem d2_grows (a b : Fin 5) (h : s(a, b) = s(0, 1) ∨ s(a, b) = s(0, 3)) :
    Grows d2Graph d2Weight d2State a b := by
  rcases h with h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨by decide, by decide, ?_⟩ <;> norm_num [d2Weight, d2State, d2X]

theorem d2_outer (v : Fin 5) : Outer d2Graph d2Weight d2State v ↔ v = 0 ∨ v = 2 ∨ v = 4 := by
  constructor
  · intro h
    have := h.side d2_bipartite d2_matching
    fin_cases v <;> simp_all [d2Side, d2State]
  · rintro (rfl | rfl | rfl)
    · exact outer_root d2State
    · exact (outer_root d2State).grow d2_bipartite d2_matching (d2_grows 0 1 (Or.inl rfl))
        (by decide)
    · exact (outer_root d2State).grow d2_bipartite d2_matching (d2_grows 0 3 (Or.inr rfl))
        (by decide)

theorem d2_inner (v : Fin 5) : Inner d2Graph d2Weight d2State v ↔ v = 1 ∨ v = 3 := by
  constructor
  · intro h
    have := h.side d2_bipartite d2_matching
    fin_cases v <;> simp_all [d2Side, d2State]
  · rintro (rfl | rfl)
    · exact ⟨0, outer_root d2State, d2_grows 0 1 (Or.inl rfl)⟩
    · exact ⟨0, outer_root d2State, d2_grows 0 3 (Or.inr rfl)⟩

/-- **`Δ₂` of Eq. (17.10) need not create a tight edge.** In the example the tree has outer
vertices `{0, 2, 4}` and inner vertices `{1, 3}` and spans the graph. The only non-tight edge
at an outer vertex is the outer-inner edge `23`, of slack `1`, so Eq. (17.10) gives `Δ₂ = 1`
while `Δ₁ = 10`. Adjusting by `Δ = min(Δ₁, Δ₂) = 1` changes no slack of an edge: exactly the
same edges are tight before and after, contrary to step 6(b) of Algorithm 17.6. The steps of
this file take `Δ₂` over edges leaving the tree instead; here there are none, so `Δ = Δ₁`. -/
theorem book_delta2_no_new_tight_edge :
    (∀ v, Outer d2Graph d2Weight d2State v ↔ v = 0 ∨ v = 2 ∨ v = 4) ∧
      (∀ v, Inner d2Graph d2Weight d2State v ↔ v = 1 ∨ v = 3) ∧
      (∀ e ∈ d2Graph, (∃ a ∈ e, a = 0 ∨ a = 2 ∨ a = 4) →
        d2Weight e ≠ pot d2X e → e = s(2, 3)) ∧
      pot d2X s(2, 3) - d2Weight s(2, 3) = 1 ∧
      (∀ e ∈ d2Graph, d2Weight e = pot (adjust {0, 2, 4} {1, 3} 1 d2X) e ↔
        d2Weight e = pot d2X e) ∧
      (∀ e ∈ d2Graph, ¬ Leaving d2Graph d2Weight d2State e) := by
  refine ⟨d2_outer, d2_inner, ?_, ?_, ?_, ?_⟩
  · intro e he _ hne
    simp only [d2Graph, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; apply hne; rw [pot_mk _ (by decide)]; norm_num [d2Weight, d2X])
  · rw [pot_mk _ (by decide)]; norm_num [d2Weight, d2X]
  · intro e he
    simp only [d2Graph, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      rw [pot_mk _ (by decide), pot_mk _ (by decide)] <;> norm_num [d2Weight, d2X, adjust]
  · rintro e - ⟨a, b, rfl, ha, hbO, hbI⟩
    rw [d2_outer] at hbO
    rw [d2_inner] at hbI
    fin_cases b <;> simp_all

end BookDelta2

end Bipartite

end Edmonds
