/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Blossom.Duality
import Mathlib.Tactic.IntervalCases

/-!
# Maximum-weight matching on bipartite graphs

On a bipartite graph the blossom weights of Algorithm 17.6 are not needed. A feasible dual solution
with weights `z_B` on vertex sets becomes one with vertex weights alone: add `z_B` to every
vertex on the smaller side of `B`. An edge inside `B` has one end on that side, so it stays
covered, and the smaller side has at most `⌊|B| / 2⌋` vertices, so the objective does not grow.
Applied to the optimal dual of `FTQCLean.Binary.Matching.Blossom.Duality` this gives Egerváry's
theorem.

The algorithm itself is treated on all graphs in `FTQCLean.Binary.Matching.Blossom.Termination`
(`Edmonds.Blossom.algorithm_correct`). The planted tree is described here by the *tight alternating
paths* from the root: the outer vertices are the root and the vertices reached by a matched edge,
the inner vertices those reached by a tight unmatched edge from an outer vertex.

## Main results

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
  appears, contrary to the text after Subroutine 17.4. `Edmonds.Blossom.delta` therefore takes
  `Δ₂` over the edges leaving the tree.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Definitions 17.4–17.5, Subroutines 17.4, 17.5, Algorithm 17.6).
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

/-! ### Egerváry's theorem: strong duality on bipartite graphs -/

section Duality

variable [DecidableEq V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ} {side : V → Bool}

/-- The smaller side of a vertex set `B`. -/
def smallSide (side : V → Bool) (B : Finset V) : Finset V :=
  B.filter fun v => side v = decide (2 * (B.filter (side · = true)).card ≤ B.card)

omit [DecidableEq V] in
theorem card_smallSide_le (side : V → Bool) (B : Finset V) :
    (smallSide side B).card ≤ B.card / 2 := by
  have h := B.card_filter_add_card_filter_not (side · = true)
  simp only [Bool.not_eq_true] at h
  unfold smallSide
  by_cases hc : 2 * (B.filter (side · = true)).card ≤ B.card
  · simp only [hc, decide_true]; omega
  · simp only [hc, decide_false]; omega

/-- The vertex weights `xᵥ + ∑ z_B` over the sets `B` with `v` on their smaller side. -/
def vertexDual (side : V → Bool) (d : Dual V) : Dual V :=
  ⟨fun v => d.x v + ∑ B ∈ d.sets, if v ∈ smallSide side B then d.z B else 0, ∅, 0⟩

theorem vertexDual_feasible (hB : IsBipartite E side) {d : Dual V} (hd : d.Feasible E w) :
    (vertexDual side d).Feasible E w := by
  refine ⟨fun v => add_nonneg (hd.x_nonneg v) (sum_nonneg fun B hB => ?_), by simp [vertexDual],
    fun e he => (hd.cover e he).trans ?_⟩
  · split_ifs
    exacts [hd.z_nonneg B hB, le_rfl]
  induction e using Sym2.ind with
  | mk a b =>
    have hs := hB a b he
    have hab : a ≠ b := fun h => hs (h ▸ rfl)
    simp only [Dual.load, vertexDual, pot_mk _ hab, filter_empty, sum_empty, add_zero, sum_filter]
    have key : ∑ B ∈ d.sets, (if s(a, b).toFinset ⊆ B then d.z B else 0) ≤
        ∑ B ∈ d.sets, ((if a ∈ smallSide side B then d.z B else 0) +
          if b ∈ smallSide side B then d.z B else 0) := by
      refine sum_le_sum fun B hBd => ?_
      have hz := hd.z_nonneg B hBd
      by_cases hin : s(a, b).toFinset ⊆ B
      · have ha : a ∈ B := hin (by simp)
        have hb : b ∈ B := hin (by simp)
        simp only [hin, smallSide, mem_filter, ha, hb, true_and, ite_true]
        generalize decide (2 * (B.filter (side · = true)).card ≤ B.card) = c
        cases hsa : side a <;> cases hsb : side b <;> cases c <;> simp_all
      · simp only [hin, ite_false]
        split_ifs <;> linarith
    rw [sum_add_distrib] at key
    linarith

theorem vertexDual_objective_le [Fintype V] {d : Dual V} (hd : d.Feasible E w) :
    (vertexDual side d).objective ≤ d.objective := by
  simp only [Dual.objective, vertexDual, sum_empty, add_zero, sum_add_distrib]
  rw [sum_comm]
  gcongr with B hB
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_smallSide_le side B) (hd.z_nonneg B hB)

/-- Vertex weights alone, as dual variables. -/
theorem feasible_vertex {y : V → ℚ} (hy : ∀ v, 0 ≤ y v) (hf : ∀ e ∈ E, w e ≤ pot y e) :
    (⟨y, ∅, 0⟩ : Dual V).Feasible E w :=
  ⟨hy, by simp, by simpa [Dual.load] using hf⟩

/-- **Existence of optimal dual variables.** On a bipartite graph some matching and some
nonnegative feasible vertex weights satisfy complementary slackness. -/
theorem exists_vertex_certificate [Finite V] (hB : IsBipartite E side) :
    ∃ M x, IsMatching E M ∧ (∀ v, 0 ≤ x v) ∧ (∀ e ∈ E, w e ≤ pot x e) ∧
      (∀ e ∈ M, w e = pot x e) ∧ ∀ v, v ∉ cover M → x v = 0 := by
  have := Fintype.ofFinite V
  obtain ⟨d, hd, -, M, hM, heq⟩ := exists_optimal_dual hB.loopless w
  have hf := vertexDual_feasible hB hd
  have hs := slack_of_optimal hB.loopless hM hf
    ((weight_le_objective hB.loopless hM hf).antisymm (heq ▸ vertexDual_objective_le hd))
  exact ⟨M, _, hM, hf.x_nonneg, by simpa [Dual.load, vertexDual] using hf.cover,
    by simpa [Dual.load, vertexDual] using hs.tight, hs.unmatched⟩

variable [Fintype V]

/-- **Egerváry's theorem.** On a bipartite graph the maximum weight of a matching equals the
minimum of `∑ xᵥ` over nonnegative vertex weights satisfying Eq. (17.7). -/
theorem strong_duality (hB : IsBipartite E side) :
    ∃ M x, IsMaxWeight E w M ∧ (∀ v, 0 ≤ x v) ∧ (∀ e ∈ E, w e ≤ pot x e) ∧
      weight w M = ∑ v, x v ∧
      ∀ y : V → ℚ, (∀ v, 0 ≤ y v) → (∀ e ∈ E, w e ≤ pot y e) → ∑ v, x v ≤ ∑ v, y v := by
  obtain ⟨M, x, hM, hx, hf, ht, hz⟩ := exists_vertex_certificate (w := w) hB
  have heq : weight w M = ∑ v, x v := by
    simpa [Dual.objective] using weight_eq_objective hM (feasible_vertex hx hf)
      ⟨by simpa [Dual.load] using ht, hz, by simp⟩
  exact ⟨M, x, isMaxWeight_of_vertex_certificate x hB.loopless hM hx hf ht hz, hx, hf, heq,
    fun y hy hfy => heq ▸ by
      simpa [Dual.objective] using weight_le_objective hB.loopless hM (feasible_vertex hy hfy)⟩

/-- **Complementary slackness for every optimum.** If `M` is any maximum-weight matching and
`y` any optimal dual, then every edge of `M` is tight and every vertex left unmatched by `M`
has weight `0`. -/
theorem slack_of_isMaxWeight (hB : IsBipartite E side) {M : Finset (Sym2 V)}
    (hM : IsMaxWeight E w M) {y : V → ℚ} (hy : ∀ v, 0 ≤ y v) (hf : ∀ e ∈ E, w e ≤ pot y e)
    (hopt : ∀ z : V → ℚ, (∀ v, 0 ≤ z v) → (∀ e ∈ E, w e ≤ pot z e) → ∑ v, y v ≤ ∑ v, z v) :
    (∀ e ∈ M, w e = pot y e) ∧ ∀ v, v ∉ cover M → y v = 0 := by
  obtain ⟨M₀, x, hM₀, hx, hfx, heq, -⟩ := strong_duality (w := w) hB
  have hle : ∑ v, y v ≤ weight w M := (hopt x hx hfx).trans (heq ▸ hM.2 M₀ hM₀.1)
  have hd := feasible_vertex hy hf
  have hs := slack_of_optimal hB.loopless hM.1 hd
    ((weight_le_objective hB.loopless hM.1 hd).antisymm (by simpa [Dual.objective] using hle))
  exact ⟨by simpa [Dual.load] using hs.tight, hs.unmatched⟩

end Duality

/-! ### The planted tree on a bipartite graph -/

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

variable (E w) in
/-- An edge from an outer vertex to a vertex outside the tree. -/
def Leaving (σ : State V) (e : Sym2 V) : Prop :=
  ∃ a b, e = s(a, b) ∧ Outer E w σ a ∧ ¬ Outer E w σ b ∧ ¬ Inner E w σ b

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

/-- The alternating path `0, b, c` of the example. -/
theorem d2_path (b c : Fin 5) (h : s(0, b) = s(0, 1) ∨ s(0, b) = s(0, 3)) (hbc : s(b, c) ∈ d2M)
    (hne : (0 : Fin 5) ≠ b ∧ (0 : Fin 5) ≠ c ∧ b ≠ c) : Outer d2Graph d2Weight d2State c := by
  refine ⟨3, ⟨fun i => if i = 0 then 0 else if i = 1 then b else c, rfl, ?_, ?_, ?_⟩,
    by decide, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := hne
    intro i j hi hj
    interval_cases i <;> interval_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  · intro i hi he
    have : i < 2 := by omega
    interval_cases i
    · exact d2_grows 0 b h
    · exact absurd he (by decide)
  · intro i hi ho
    have : i < 2 := by omega
    interval_cases i
    · exact absurd ho (by decide)
    · exact hbc

theorem d2_outer (v : Fin 5) : Outer d2Graph d2Weight d2State v ↔ v = 0 ∨ v = 2 ∨ v = 4 := by
  constructor
  · intro h
    have := h.side d2_bipartite d2_matching
    fin_cases v <;> simp_all [d2Side, d2State]
  · rintro (rfl | rfl | rfl)
    exacts [outer_root d2State, d2_path 1 2 (Or.inl rfl) (by decide) (by decide),
      d2_path 3 4 (Or.inr rfl) (by decide) (by decide)]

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
