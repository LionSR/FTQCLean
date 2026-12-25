/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.ShortestCycle
import FTQCLean.Clifford.TCount.CycleObstruction

/-!
# A shortest cycle of blocks obstructs the sharing floor

Mazumder (arXiv:2610.01024v3, Conjecture 40, "dichotomy for the sharing floor") conjectures
that a product of `CCZ` gates on a linear 3-uniform pattern of blocks attains the sharing floor
`2n + 1` exactly when the incidence graph of qubits and blocks is a forest. This file proves the
"only if" direction for every pattern except those whose triangles of blocks are all fully
crossed:

* `TCount.not_liftable_of_not_isAcyclic`: if the incidence graph `TCount.incGraph` has a cycle
  and `¬ TCount.TrianglesFullyCrossed`, the quartic lifting system has no solution.
* `TCount.Circuit.tCount_ge_of_not_isAcyclic`: then every Hadamard-free `{CNOT, X, T}` circuit
  with clean ancillas implementing the product exactly needs at least `2n + 3` `T` gates.

The proof takes a shortest cycle of the incidence graph (`TCount.SCycle`). Its length is
`2k`, with `k` blocks, and `k = 2` contradicts linearity. For `k = 3` the cycle is a triangle,
and some triangle with an uncrossed pair is handled by `TCount.not_liftable_of_triangle`. For
`k = 4` and `k ≥ 5` the non-adjacencies required by `TCount.not_liftable_of_square` and
`TCount.not_liftable_of_cycle` hold because any of them would close a shorter cycle
(`TCount.SCycle.twostep`, `threestep`, `fourstep`).

Not proved here: the patterns all of whose triangles are fully crossed (for example the Fano
plane, whose exact value 19 was found by computer search only), and the "if" direction for
forests beyond the chains and layers in `ChainExact.lean` and `Construction.lean`.
-/

namespace TCount

open SimpleGraph Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The incidence relation of qubits and blocks. -/
def incRel (blocks : Finset (Finset D)) : D ⊕ Finset D → D ⊕ Finset D → Prop
  | .inl d, .inr B => B ∈ blocks ∧ d ∈ B
  | _, _ => False

/-- The incidence graph: qubits and blocks, a qubit joined to the blocks containing it. -/
def incGraph (blocks : Finset (Finset D)) : SimpleGraph (D ⊕ Finset D) :=
  SimpleGraph.fromRel (incRel blocks)

variable {blocks : Finset (Finset D)}

omit [Fintype D] [DecidableEq D] in
@[simp] lemma incGraph_adj_inl_inr {d : D} {B : Finset D} :
    (incGraph blocks).Adj (.inl d) (.inr B) ↔ B ∈ blocks ∧ d ∈ B := by
  simp [incGraph, incRel]

omit [Fintype D] [DecidableEq D] in
@[simp] lemma incGraph_adj_inr_inl {d : D} {B : Finset D} :
    (incGraph blocks).Adj (.inr B) (.inl d) ↔ B ∈ blocks ∧ d ∈ B := by
  simp [incGraph, incRel]

omit [Fintype D] [DecidableEq D] in
@[simp] lemma incGraph_not_adj_inl {d d' : D} : ¬ (incGraph blocks).Adj (.inl d) (.inl d') := by
  simp [incGraph, incRel]

omit [Fintype D] [DecidableEq D] in
@[simp] lemma incGraph_not_adj_inr {B B' : Finset D} :
    ¬ (incGraph blocks).Adj (.inr B) (.inr B') := by
  simp [incGraph, incRel]

omit [Fintype D] [DecidableEq D] in
lemma exists_third {B : Finset D} (h3 : B.card = 3) (x y : D) : ∃ z ∈ B, z ≠ x ∧ z ≠ y := by
  classical
  by_contra h
  have hsub : B ⊆ {x, y} := by
    intro z hz
    by_contra hz'
    simp only [mem_insert, mem_singleton, not_or] at hz'
    exact h ⟨z, hz, hz'.1, hz'.2⟩
  have h1 := card_le_card hsub
  have h2 := card_le_two (a := x) (b := y)
  omega

omit [Fintype D] in
lemma eq_triple {B : Finset D} (h3 : B.card = 3) {x y z : D} (hx : x ∈ B) (hy : y ∈ B)
    (hz : z ∈ B) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : B = {x, y, z} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [h3, card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩]

namespace SCycle

variable (S : SCycle (incGraph blocks))

omit [Fintype D] [DecidableEq D] in
lemma parity (h0 : ∃ d, S.c 0 = .inl d) (n : ℕ) :
    (∃ d, S.c (2 * n) = .inl d) ∧ ∃ B, S.c (2 * n + 1) = .inr B := by
  have step1 : ∀ m, (∃ d, S.c m = .inl d) → ∃ B, S.c (m + 1) = .inr B := by
    intro m ⟨d, hd⟩
    have := S.adj m
    rw [hd] at this
    rcases h : S.c (m + 1) with d' | B
    · rw [h] at this; exact absurd this incGraph_not_adj_inl
    · exact ⟨B, rfl⟩
  have step2 : ∀ m, (∃ B, S.c m = .inr B) → ∃ d, S.c (m + 1) = .inl d := by
    intro m ⟨B, hB⟩
    have := S.adj m
    rw [hB] at this
    rcases h : S.c (m + 1) with d' | B'
    · exact ⟨d', rfl⟩
    · rw [h] at this; exact absurd this incGraph_not_adj_inr
  induction n with
  | zero => exact ⟨h0, step1 0 h0⟩
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have hl : ∃ d, S.c (2 * (n + 1)) = .inl d := by rw [e]; exact step2 _ ih.2
    exact ⟨hl, step1 _ hl⟩

omit [Fintype D] [DecidableEq D] in
lemma even_g (h0 : ∃ d, S.c 0 = .inl d) : ∃ k, S.g = 2 * k := by
  obtain ⟨d, hd⟩ := h0
  rcases Nat.even_or_odd S.g with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, by omega⟩
  · obtain ⟨B, hB⟩ := (S.parity ⟨d, hd⟩ k).2
    have := S.per 0
    rw [zero_add, hk, hB, hd] at this
    exact absurd this Sum.inr_ne_inl

omit [Fintype D] [DecidableEq D] in
lemma ne_of_pos {a b : ℕ} (hab : a < b) (hb : b < a + S.g) : S.c a ≠ S.c b := by
  have := S.ne_of_lt (a := a) (m := b - a) (by omega) (by omega)
  rwa [show a + (b - a) = b by omega] at this

end SCycle

/-- Labels of a shortest cycle `v_0, B_0, v_1, B_1, …` of the incidence graph, with `t_n` the
third qubit of the block `B_n`. -/
structure Labels (S : SCycle (incGraph blocks)) where
  /-- Number of blocks. -/
  k : ℕ
  /-- Qubits. -/
  v : ℕ → D
  /-- Blocks. -/
  B : ℕ → Finset D
  /-- Third qubits. -/
  t : ℕ → D
  hg : S.g = 2 * k
  hv : ∀ n, S.c (2 * n) = .inl (v n)
  hB : ∀ n, S.c (2 * n + 1) = .inr (B n)
  mem : ∀ n, B n ∈ blocks
  vmem : ∀ n, v n ∈ B n
  vmem' : ∀ n, v (n + 1) ∈ B n
  tmem : ∀ n, t n ∈ B n
  tv : ∀ n, t n ≠ v n
  tv' : ∀ n, t n ≠ v (n + 1)

omit [Fintype D] [DecidableEq D] in
/-- Every shortest cycle starting at a qubit has labels. -/
lemma Labels.nonempty (h3 : ∀ B ∈ blocks, B.card = 3) (S : SCycle (incGraph blocks))
    (h0 : ∃ d, S.c 0 = .inl d) : Nonempty (Labels S) := by
  classical
  obtain ⟨k, hk⟩ := S.even_g h0
  choose v hv using fun n => (S.parity h0 n).1
  choose B hB using fun n => (S.parity h0 n).2
  have adj1 : ∀ n, B n ∈ blocks ∧ v n ∈ B n := by
    intro n; have := S.adj (2 * n); rwa [hv, hB, incGraph_adj_inl_inr] at this
  have adj2 : ∀ n, v (n + 1) ∈ B n := by
    intro n; have := S.adj (2 * n + 1)
    rw [hB, show 2 * n + 1 + 1 = 2 * (n + 1) by ring, hv, incGraph_adj_inr_inl] at this
    exact this.2
  choose t ht using fun n => exists_third (h3 _ (adj1 n).1) (v n) (v (n + 1))
  exact ⟨⟨k, v, B, t, hk, hv, hB, fun n => (adj1 n).1, fun n => (adj1 n).2, adj2,
    fun n => (ht n).1, fun n => (ht n).2.1, fun n => (ht n).2.2⟩⟩

namespace Labels

variable {S : SCycle (incGraph blocks)} (L : Labels S)

omit [Fintype D] [DecidableEq D] in
lemma posV {p n : ℕ} (h : p = 2 * n) : S.c p = .inl (L.v n) := h ▸ L.hv n

omit [Fintype D] [DecidableEq D] in
lemma posB {p n : ℕ} (h : p = 2 * n + 1) : S.c p = .inr (L.B n) := h ▸ L.hB n

omit [Fintype D] [DecidableEq D] in
lemma vne {i j : ℕ} (hij : i < j) (hj : j < i + L.k) : L.v i ≠ L.v j := by
  intro h
  apply S.ne_of_pos (a := 2 * i) (b := 2 * j) (by omega) (by rw [L.hg]; omega)
  rw [L.hv, L.hv, h]

omit [Fintype D] [DecidableEq D] in
lemma vper (n : ℕ) : L.v (n + L.k) = L.v n := by
  have := S.per (2 * n)
  rw [L.hg, show 2 * n + 2 * L.k = 2 * (n + L.k) by ring, L.hv, L.hv] at this
  exact Sum.inl_injective this

omit [Fintype D] [DecidableEq D] in
lemma Bper (n : ℕ) : L.B (n + L.k) = L.B n := by
  have := S.per (2 * n + 1)
  rw [L.hg, show 2 * n + 1 + 2 * L.k = 2 * (n + L.k) + 1 by ring, L.hB, L.hB] at this
  exact Sum.inr_injective this

omit [Fintype D] in
lemma triple (h3 : ∀ B ∈ blocks, B.card = 3) (hk : 2 ≤ L.k) (n : ℕ) :
    ({L.v n, L.v (n + 1), L.t n} : Finset D) ∈ blocks := by
  rw [← eq_triple (h3 _ (L.mem n)) (L.vmem n) (L.vmem' n) (L.tmem n)
    (L.vne (by omega) (by omega)) (L.tv n).symm (L.tv' n).symm]
  exact L.mem n

omit [Fintype D] [DecidableEq D] in
lemma aVB {p n : ℕ} (h : p = 2 * n) {B' : Finset D} (hB : B' ∈ blocks) (hv : L.v n ∈ B') :
    (incGraph blocks).Adj (S.c p) (.inr B') := by
  rw [L.posV h]; exact incGraph_adj_inl_inr.mpr ⟨hB, hv⟩

omit [Fintype D] [DecidableEq D] in
lemma aBV {p n : ℕ} (h : p = 2 * n) {B' : Finset D} (hB : B' ∈ blocks) (hv : L.v n ∈ B') :
    (incGraph blocks).Adj (.inr B') (S.c p) := by
  rw [L.posV h]; exact incGraph_adj_inr_inl.mpr ⟨hB, hv⟩

omit [Fintype D] [DecidableEq D] in
lemma aBx {p n : ℕ} (h : p = 2 * n + 1) {x : D} (hx : x ∈ L.B n) :
    (incGraph blocks).Adj (S.c p) (.inl x) := by
  rw [L.posB h]; exact incGraph_adj_inr_inl.mpr ⟨L.mem n, hx⟩

omit [Fintype D] [DecidableEq D] in
lemma axB {p n : ℕ} (h : p = 2 * n + 1) {x : D} (hx : x ∈ L.B n) :
    (incGraph blocks).Adj (.inl x) (S.c p) := by
  rw [L.posB h]; exact incGraph_adj_inl_inr.mpr ⟨L.mem n, hx⟩

omit [Fintype D] [DecidableEq D] in
lemma ne_inlV {p n : ℕ} (h : p = 2 * n) {x : D} (hx : x ≠ L.v n) : (.inl x) ≠ S.c p := by
  rw [L.posV h]; exact fun e => hx (Sum.inl_injective e)

omit [Fintype D] [DecidableEq D] in
lemma ne_inrB {p n : ℕ} (h : p = 2 * n + 1) {B' : Finset D} (hB : B' ≠ L.B n) :
    (.inr B') ≠ S.c p := by
  rw [L.posB h]; exact fun e => hB (Sum.inr_injective e)

/-- **A shortest cycle of four blocks** satisfies the hypotheses of
`TCount.not_liftable_of_square`, so the quartic lifting system has no solution. -/
theorem not_liftable_four (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1) (hk : L.k = 4) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  have hg : S.g = 8 := by rw [L.hg, hk]
  have hv4 : L.v 4 = L.v 0 := by have := L.vper 0; rwa [hk] at this
  have hB4 : L.B 4 = L.B 0 := by have := L.Bper 0; rwa [hk] at this
  have hvne : ∀ i j, i < j → j < 4 → L.v i ≠ L.v j := fun i j h1 h2 =>
    L.vne h1 (by omega)
  have tri := L.triple h3 (by omega)
  have h0 : ({L.v 3, L.v 0, L.t 3} : Finset D) ∈ blocks := by rw [← hv4]; exact tri 3
  have t30 : L.t 3 ≠ L.v 0 := by rw [← hv4]; exact L.tv' 3
  -- the six non-adjacencies
  have n1 : ¬ Adjacent blocks (L.t 3) (L.t 2) := by
    rintro ⟨B', hB', h1, h2⟩
    exact S.fourstep (a := 5) (m := 2) (L.aBx (n := 2) (by norm_num) (L.tmem 2))
      (incGraph_adj_inl_inr.mpr ⟨hB', h2⟩) (incGraph_adj_inr_inl.mpr ⟨hB', h1⟩)
      (L.axB (n := 3) (by norm_num) (L.tmem 3)) (L.ne_inlV (n := 3) (by norm_num) (L.tv' 2))
      (fun _ => L.ne_inlV (n := 3) (by norm_num) (L.tv 3)) le_rfl (by omega)
  have n3 : ¬ Adjacent blocks (L.t 3) (L.t 0) := by
    rintro ⟨B', hB', h1, h2⟩
    have ht0 : L.t 0 ∈ L.B 4 := by rw [hB4]; exact L.tmem 0
    exact S.fourstep (a := 7) (m := 2) (L.aBx (n := 3) (by norm_num) (L.tmem 3))
      (incGraph_adj_inl_inr.mpr ⟨hB', h1⟩) (incGraph_adj_inr_inl.mpr ⟨hB', h2⟩)
      (L.axB (n := 4) (by norm_num) ht0) (L.ne_inlV (n := 4) (by norm_num) (L.tv' 3))
      (fun _ => L.ne_inlV (n := 4) (by norm_num) (by rw [hv4]; exact L.tv 0)) le_rfl (by omega)
  have n2 : ¬ Adjacent blocks (L.v 2) (L.t 3) := by
    rintro ⟨B', hB', h1, h2⟩
    by_cases he : B' = L.B 2
    · subst he
      have := S.twostep (a := 5) (m := 2) (L.aBx (n := 2) (by norm_num) h2)
        (L.axB (n := 3) (by norm_num) (L.tmem 3)) le_rfl (by omega)
      exact L.ne_inlV (n := 3) (by norm_num) (L.tv 3) this.2
    · exact S.threestep (a := 4) (m := 3) (L.aVB (n := 2) (by norm_num) hB' h1)
        (incGraph_adj_inr_inl.mpr ⟨hB', h2⟩) (L.axB (n := 3) (by norm_num) (L.tmem 3))
        (L.ne_inrB (n := 2) (by norm_num) he) (by norm_num) (by omega)
  have n6 : ¬ Adjacent blocks (L.v 1) (L.t 2) := by
    rintro ⟨B', hB', h1, h2⟩
    by_cases he : B' = L.B 1
    · subst he
      have := S.twostep (a := 3) (m := 2) (L.aBx (n := 1) (by norm_num) h2)
        (L.axB (n := 2) (by norm_num) (L.tmem 2)) le_rfl (by omega)
      exact L.ne_inlV (n := 2) (by norm_num) (L.tv 2) this.2
    · exact S.threestep (a := 2) (m := 3) (L.aVB (n := 1) (by norm_num) hB' h1)
        (incGraph_adj_inr_inl.mpr ⟨hB', h2⟩) (L.axB (n := 2) (by norm_num) (L.tmem 2))
        (L.ne_inrB (n := 1) (by norm_num) he) (by norm_num) (by omega)
  have n4 : ¬ Adjacent blocks (L.v 1) (L.t 3) := by
    rintro ⟨B', hB', h1, h2⟩
    have hc : S.c (7 + 3) = .inl (L.v 1) := by
      rw [show 7 + 3 = 2 + S.g by omega, S.per]; exact L.hv 1
    exact S.threestep (a := 7) (m := 3) (L.aBx (n := 3) (by norm_num) (L.tmem 3))
      (incGraph_adj_inl_inr.mpr ⟨hB', h2⟩)
      (by rw [hc]; exact incGraph_adj_inr_inl.mpr ⟨hB', h1⟩)
      (L.ne_inlV (n := 4) (by norm_num) (L.tv' 3)) (by norm_num) (by omega)
  have n5 : ¬ Adjacent blocks (L.v 2) (L.t 0) := by
    rintro ⟨B', hB', h1, h2⟩
    exact S.threestep (a := 1) (m := 3) (L.aBx (n := 0) (by norm_num) (L.tmem 0))
      (incGraph_adj_inl_inr.mpr ⟨hB', h2⟩) (L.aBV (n := 2) (by norm_num) hB' h1)
      (L.ne_inlV (n := 1) (by norm_num) (L.tv' 0)) (by norm_num) (by omega)
  exact not_liftable_of_square hlin h0 (tri 0) (tri 1) (tri 2)
    (hvne 0 3 (by norm_num) (by norm_num)).symm (L.tv 3).symm t30.symm
    (hvne 0 1 (by norm_num) (by norm_num)) (L.tv 0).symm (L.tv' 0).symm
    (hvne 1 2 (by norm_num) (by norm_num)) (L.tv 1).symm (L.tv' 1).symm
    (hvne 2 3 (by norm_num) (by norm_num)) (L.tv 2).symm (L.tv' 2).symm
    n1 n2 n3 n4 n5 n6

omit [Fintype D] [DecidableEq D] in
/-- In a shortest cycle of `k ≥ 5` blocks, the third qubit of the block `B_{k-1}` is adjacent
to none of `v_1, …, v_{k-2}`. -/
lemma t_not_adj (hk : 5 ≤ L.k) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ L.k - 2) :
    ¬ Adjacent blocks (L.t (L.k - 1)) (L.v i) := by
  classical
  have hg := L.hg
  rintro ⟨B', hB', h1, h2⟩
  have htk : L.t (L.k - 1) ≠ L.v L.k := by
    have := L.tv' (L.k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
  rcases Nat.lt_or_ge i 2 with hi2 | hi2
  · obtain rfl : i = 1 := by omega
    have hc : S.c (2 * L.k - 1 + 3) = .inl (L.v 1) := by
      rw [show 2 * L.k - 1 + 3 = 2 + S.g by omega, S.per]; exact L.hv 1
    exact S.threestep (a := 2 * L.k - 1) (m := 3) (L.aBx (n := L.k - 1) (by omega) (L.tmem _))
      (incGraph_adj_inl_inr.mpr ⟨hB', h1⟩)
      (by rw [hc]; exact incGraph_adj_inr_inl.mpr ⟨hB', h2⟩)
      (L.ne_inlV (n := L.k) (by omega) htk) (by norm_num) (by omega)
  · by_cases he : B' = L.B i
    · subst he
      obtain ⟨hm, hy⟩ := S.twostep (a := 2 * i + 1) (m := 2 * L.k - 2 - 2 * i)
        (L.aBx (n := i) rfl h1) (L.axB (n := L.k - 1) (by omega) (L.tmem _)) (by omega)
        (by omega)
      exact L.ne_inlV (n := L.k - 1) (by omega) (L.tv (L.k - 1)) hy
    · exact S.threestep (a := 2 * i) (m := 2 * L.k - 1 - 2 * i) (L.aVB (n := i) rfl hB' h2)
        (incGraph_adj_inr_inl.mpr ⟨hB', h1⟩) (L.axB (n := L.k - 1) (by omega) (L.tmem _))
        (L.ne_inrB (n := i) rfl he) (by omega) (by omega)

/-- **A shortest cycle of at least five blocks** satisfies the hypotheses of
`TCount.not_liftable_of_cycle`, so the quartic lifting system has no solution. -/
theorem not_liftable_five (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1) (hk : 5 ≤ L.k) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  have hg := L.hg
  have tri := L.triple h3 (by omega)
  have hvk : L.v L.k = L.v 0 := by have := L.vper 0; rwa [zero_add] at this
  have hsub : L.k - 1 + 1 = L.k := by omega
  have hC0 : ({L.t (L.k - 1), L.v 0, L.v (L.k - 1)} : Finset D) ∈ blocks := by
    have := tri (L.k - 1)
    rw [hsub, hvk] at this
    rwa [show ({L.t (L.k - 1), L.v 0, L.v (L.k - 1)} : Finset D) =
      {L.v (L.k - 1), L.v 0, L.t (L.k - 1)} by ext; simp only [mem_insert, mem_singleton]; tauto]
  have hww : ¬ Adjacent blocks (L.t 0) (L.t (L.k - 2)) := by
    rintro ⟨B', hB', h1, h2⟩
    have hc : S.c (2 * L.k - 3 + 4) = .inr (L.B 0) := by
      rw [show 2 * L.k - 3 + 4 = 1 + S.g by omega, S.per]; exact L.hB 0
    have ht : L.t (L.k - 2) ≠ L.v (L.k - 1) := by
      have := L.tv' (L.k - 2); rwa [show L.k - 2 + 1 = L.k - 1 by omega] at this
    exact S.fourstep (a := 2 * L.k - 3) (m := 4) (L.aBx (n := L.k - 2) (by omega) (L.tmem _))
      (incGraph_adj_inl_inr.mpr ⟨hB', h2⟩) (incGraph_adj_inr_inl.mpr ⟨hB', h1⟩)
      (by rw [hc]; exact incGraph_adj_inl_inr.mpr ⟨L.mem 0, L.tmem 0⟩)
      (L.ne_inlV (n := L.k - 1) (by omega) ht) (fun h => absurd h (by norm_num)) (by norm_num)
      (by omega)
  have huu : ¬ Adjacent blocks (L.v 1) (L.v (L.k - 2)) := by
    rintro ⟨B', hB', h1, h2⟩
    have := S.twostep (a := 2) (m := 2 * L.k - 6) (L.aVB (n := 1) rfl hB' h1)
      (L.aBV (n := L.k - 2) (by omega) hB' h2) (by omega) (by omega)
    omega
  refine not_liftable_of_cycle hlin L.v (fun i => L.t (i - 1)) (L.t (L.k - 1)) (L.k - 1)
    (by omega) hC0 (fun i hi1 hi => ?_) ?_ (L.tv _) (L.vne (by omega) (by omega))
    (fun i hi1 hi => L.vne (by omega) (by omega)) (fun i _ _ => (L.tv _).symm)
    (fun i hi1 _ => ?_) (fun i hi1 hi => L.t_not_adj hk hi1 (by omega)) ?_ ?_
  · have := tri (i - 1); rwa [Nat.sub_add_cancel hi1] at this
  · have := L.tv' (L.k - 1); rwa [hsub, hvk] at this
  · have := L.tv' (i - 1); rw [Nat.sub_add_cancel hi1] at this; exact this.symm
  · simpa [show L.k - 1 - 1 = L.k - 2 by omega] using hww
  · simpa [show L.k - 1 - 1 = L.k - 2 by omega] using huu

end Labels

/-- Three blocks `{a,b,c}, {a,d,e}, {b,d,f}` forming a triangle, labelled as in
`TCount.not_liftable_of_triangle`. -/
def IsTriangle (blocks : Finset (Finset D)) (a b c d e f : D) : Prop :=
  ({a, b, c} : Finset D) ∈ blocks ∧ ({a, d, e} : Finset D) ∈ blocks ∧
    ({b, d, f} : Finset D) ∈ blocks ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ d ∧ a ≠ e ∧ d ≠ e ∧ b ≠ d ∧
    b ≠ f ∧ d ≠ f ∧ c ≠ e ∧ e ≠ b

/-- The pattern has a triangle of blocks, and in every triangle each corner is adjacent to the
third qubit of the opposite block (every triangle is fully crossed). -/
def TrianglesFullyCrossed (blocks : Finset (Finset D)) : Prop :=
  (∃ a b c d e f, IsTriangle blocks a b c d e f) ∧
    ∀ a b c d e f, IsTriangle blocks a b c d e f → Adjacent blocks a f

omit [Fintype D] in
lemma Labels.triangle (h3 : ∀ B ∈ blocks, B.card = 3) {S : SCycle (incGraph blocks)}
    (L : Labels S) (hk : L.k = 3) :
    IsTriangle blocks (L.v 1) (L.v 0) (L.t 0) (L.v 2) (L.t 1) (L.t 2) := by
  have hg := L.hg
  have tri := L.triple h3 (by omega)
  have hv3 : L.v 3 = L.v 0 := by have := L.vper 0; rwa [hk] at this
  have t2 : L.t 2 ≠ L.v 0 := by rw [← hv3]; exact L.tv' 2
  have hvne : ∀ i j, i < j → j < 3 → L.v i ≠ L.v j := fun i j h1 h2 => L.vne h1 (by omega)
  refine ⟨?_, tri 1, ?_, (hvne 0 1 (by norm_num) (by norm_num)).symm, (L.tv' 0).symm,
    (L.tv 0).symm, hvne 1 2 (by norm_num) (by norm_num), (L.tv 1).symm, (L.tv' 1).symm,
    hvne 0 2 (by norm_num) (by norm_num), t2.symm, (L.tv 2).symm, ?_, ?_⟩
  · rw [(triple_perm _ _ _).1]; exact tri 0
  · have := tri 2
    rw [hv3] at this
    rwa [show ({L.v 0, L.v 2, L.t 2} : Finset D) = {L.v 2, L.v 0, L.t 2} from
      (triple_perm _ _ _).1]
  · intro he
    have h1 : L.t 0 ∈ L.B 1 := he ▸ L.tmem 1
    have := S.twostep (a := 1) (m := 2) (L.aBx (n := 0) (by norm_num) (L.tmem 0))
      (L.axB (n := 1) (by norm_num) h1) le_rfl (by omega)
    exact L.ne_inlV (n := 1) (by norm_num) (L.tv' 0) this.2
  · intro he
    have h1 : L.v 0 ∈ L.B 1 := he ▸ L.tmem 1
    have hadj : (incGraph blocks).Adj (S.c 0) (S.c (0 + 3)) := by
      rw [L.posB (p := 0 + 3) (n := 1) (by norm_num)]; exact L.aVB (n := 0) rfl (L.mem 1) h1
    have := S.chord hadj (by norm_num) (by omega)
    omega

/-- **The "only if" direction of the dichotomy for the sharing floor, except for fully crossed
triangles** (new; arXiv:2610.01024v3, Conjecture 40, conjectures the full statement). Let the
`CCZ` blocks form a linear 3-uniform hypergraph whose incidence graph of qubits and blocks is
not a forest. Unless the pattern has triangles of blocks and all of them are fully crossed, the
quartic lifting system has no solution. -/
theorem not_liftable_of_not_isAcyclic (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcyc : ¬ (incGraph blocks).IsAcyclic) (hfc : ¬ TrianglesFullyCrossed blocks) :
    ¬ QuarticLiftable (cubicForm (blockForm blocks)) := by
  obtain ⟨S₀⟩ := SCycle.nonempty_of_not_isAcyclic hcyc
  obtain ⟨S, hS⟩ : ∃ S : SCycle (incGraph blocks), ∃ d, S.c 0 = .inl d := by
    rcases h : S₀.c 0 with d | B
    · exact ⟨S₀, d, h⟩
    · refine ⟨S₀.shift 1, ?_⟩
      have := S₀.adj 0
      rw [h] at this
      rcases h' : S₀.c (0 + 1) with d | B'
      · exact ⟨d, h'⟩
      · rw [h'] at this; exact absurd this incGraph_not_adj_inr
  obtain ⟨L⟩ := Labels.nonempty h3 S hS
  have hg := L.hg
  have h3g := S.three
  rcases Nat.lt_or_ge L.k 3 with hk | hk
  · -- two blocks sharing two qubits
    exfalso
    have hk2 : L.k = 2 := by omega
    have hv2 : L.v 2 = L.v 0 := by have := L.vper 0; rwa [hk2] at this
    have hB : L.B 0 ≠ L.B 1 := by
      intro he
      apply S.ne_of_pos (a := 1) (b := 3) (by norm_num) (by omega)
      rw [L.posB (n := 0) rfl, L.posB (n := 1) rfl, he]
    have hsub : ({L.v 0, L.v 1} : Finset D) ⊆ L.B 0 ∩ L.B 1 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨L.vmem 0, hv2 ▸ L.vmem' 1⟩
      · exact mem_inter.mpr ⟨L.vmem' 0, L.vmem 1⟩
    have := (card_le_card hsub).trans (hlin _ (L.mem 0) _ (L.mem 1) hB)
    rw [card_pair (L.vne (by norm_num) (by omega))] at this
    omega
  rcases Nat.lt_or_ge L.k 4 with hk4 | hk4
  · have hk3 : L.k = 3 := by omega
    have htri := L.triangle h3 hk3
    have : ∃ a b c d e f, IsTriangle blocks a b c d e f ∧ ¬ Adjacent blocks a f := by
      by_contra hne
      apply hfc
      refine ⟨⟨_, _, _, _, _, _, htri⟩, fun a b c d e f ht => ?_⟩
      by_contra hadj
      exact hne ⟨a, b, c, d, e, f, ht, hadj⟩
    obtain ⟨a, b, c, d, e, f, ⟨h1, h2, h3', hab, hac, hbc, had, hae, hde, hbd, hbf, hdf, hce,
      heb⟩, haf⟩ := this
    exact not_liftable_of_triangle hlin h1 h2 h3' hab hac hbc had hae hde hbd hbf hdf hce heb haf
  rcases Nat.lt_or_ge L.k 5 with hk5 | hk5
  · exact L.not_liftable_four h3 hlin (by omega)
  · exact L.not_liftable_five h3 hlin hk5

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {C : List (Gate (D ⊕ A))}

/-- **A `CCZ` pattern whose incidence graph is not a forest misses the sharing floor**, unless
its triangles of blocks are all fully crossed (new; the "only if" direction of
arXiv:2610.01024v3, Conjecture 40, outside that case). For a linear 3-uniform pattern covering
the `n` data qubits, every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing
`∏_B CCZ_B` exactly needs at least `2n + 3` `T` gates. -/
theorem tCount_ge_of_not_isAcyclic (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hC : Implements C (cczPhase blocks))
    (hcyc : ¬ (incGraph blocks).IsAcyclic) (hfc : ¬ TrianglesFullyCrossed blocks) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_liftable hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)
    (not_liftable_of_not_isAcyclic h3 hlin hcyc hfc)

end Circuit

end TCount
