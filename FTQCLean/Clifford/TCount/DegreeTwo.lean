/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.GirthObstruction
import FTQCLean.Clifford.TCount.ForestConstruction

/-!
# `CCZ` patterns in which every qubit lies in at most two blocks

For a linear 3-uniform pattern of `CCZ` blocks covering the `n` data qubits, in which every
qubit lies in at most two blocks, the Hadamard-free `T`-count with clean ancillas is

* exactly `2n + 1` (the sharing floor of arXiv:2610.01024v3) when the blocks admit a leaf order
  (`TCount.Circuit.leafOrder_tCount_eq`), and
* at least `2n + 3` when the incidence graph of qubits and blocks has a cycle
  (`TCount.Circuit.degreeTwo_tCount_ge`): such a pattern has no fully crossed triangle
  (`TCount.not_trianglesFullyCrossed`), so `TCount.Circuit.tCount_ge_of_not_isAcyclic` applies.

A forest admits a leaf order (`TCount.exists_leafOrder`, via `TCount.exists_leaf`: otherwise the
bipartite graph of blocks and shared qubits has minimum degree two and so a cycle). Hence
`TCount.Circuit.degreeTwo_floor_iff`: the sharing floor `2n + 1` is attained if and only if the
incidence graph is a forest. This settles arXiv:2610.01024v3, Conjecture 40 ("dichotomy for the
sharing floor"), for patterns in which every qubit lies in at most two blocks.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D] {blocks : Finset (Finset D)}

omit [Fintype D] in
lemma eq_of_two_mem (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    {B B' : Finset D} (hB : B ∈ blocks) (hB' : B' ∈ blocks) {x y : D} (hxy : x ≠ y)
    (hx : x ∈ B) (hx' : x ∈ B') (hy : y ∈ B) (hy' : y ∈ B') : B = B' := by
  by_contra hne
  have hsub : ({x, y} : Finset D) ⊆ B ∩ B' := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hx, hx'⟩
    · exact mem_inter.mpr ⟨hy, hy'⟩
  have := (card_le_card hsub).trans (hlin B hB B' hB' hne)
  rw [card_pair hxy] at this
  omega

omit [Fintype D] in
/-- **If every qubit lies in at most two blocks, no triangle is fully crossed.** -/
lemma not_trianglesFullyCrossed
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2) : ¬ TrianglesFullyCrossed blocks := by
  rintro ⟨⟨a, b, c, d, e, f, ht⟩, hall⟩
  obtain ⟨B, hB, haB, hfB⟩ := hall _ _ _ _ _ _ ht
  obtain ⟨h1, h2, h3, hab, hac, hbc, had, hae, hde, hbd, hbf, hdf, hce, heb⟩ := ht
  have hb2 : b ∉ ({a, d, e} : Finset D) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨Ne.symm hab, hbd, Ne.symm heb⟩
  have h12 : ({a, b, c} : Finset D) ≠ {a, d, e} := fun h => hb2 (h ▸ by simp)
  -- the blocks through `a`
  have hBa : B = {a, b, c} ∨ B = {a, d, e} := by
    by_contra hne
    simp only [not_or] at hne
    have hsub : ({B, {a, b, c}, {a, d, e}} : Finset (Finset D)) ⊆ blocks.filter (a ∈ ·) := by
      intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hB, haB⟩
      · exact mem_filter.mpr ⟨h1, by simp⟩
      · exact mem_filter.mpr ⟨h2, by simp⟩
    have := (card_le_card hsub).trans (hdeg a)
    rw [card_insert_of_notMem (by simp [hne.1, hne.2]), card_pair h12] at this
    omega
  rcases hBa with rfl | rfl
  · -- `f` lies in `{a,b,c}` and `{b,d,f}`, which share `b`
    have e13 := eq_of_two_mem hlin h1 h3 hbf (by simp) (by simp) hfB (by simp)
    have hd1 : d ∈ ({a, b, c} : Finset D) := e13 ▸ by simp
    exact h12 (eq_of_two_mem hlin h1 h2 had (by simp) (by simp) hd1 (by simp))
  · have e23 := eq_of_two_mem hlin h2 h3 hdf (by simp) (by simp) hfB (by simp)
    exact hb2 (e23 ▸ by simp)

/-- `v` lies in a block of the pattern other than `B`. -/
def InOther (blocks : Finset (Finset D)) (B : Finset D) (v : D) : Prop :=
  ∃ B' ∈ blocks, B' ≠ B ∧ v ∈ B'

omit [Fintype D] [DecidableEq D] in
/-- **A forest of blocks has a leaf block**: if the incidence graph is acyclic, some block has
at most one qubit that lies in another block. The bipartite graph of blocks and qubits lying in
two blocks would otherwise have minimum degree two, hence at least as many edges as vertices,
hence a cycle. -/
lemma exists_leaf [Finite D] (hacyc : (incGraph blocks).IsAcyclic) (hne : blocks.Nonempty) :
    ∃ B ∈ blocks, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → InOther blocks B x → ¬ InOther blocks B y := by
  classical
  have := Fintype.ofFinite D
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_not] at hcon
  let S : Finset D := univ.filter fun v => ∃ B ∈ blocks, ∃ B' ∈ blocks, B ≠ B' ∧ v ∈ B ∧ v ∈ B'
  let W := {v // v ∈ S} ⊕ {B // B ∈ blocks}
  let r : W → W → Prop := fun w w' => match w, w' with
    | .inl v, .inr B => v.val ∈ B.val
    | _, _ => False
  let H : SimpleGraph W := SimpleGraph.fromRel r
  let f : H →g incGraph blocks := ⟨fun w => match w with
      | .inl v => .inl v.val
      | .inr B => .inr B.val, by
    intro w w' h
    rcases w with v | B <;> rcases w' with v' | B'
    · simp [H, r] at h
    · exact incGraph_adj_inl_inr.mpr ⟨B'.property, by simpa [H, r] using h⟩
    · exact incGraph_adj_inr_inl.mpr ⟨B.property, by simpa [H, r] using h⟩
    · simp [H, r] at h⟩
  have hf : Function.Injective f := by
    intro w w' h
    rcases w with v | B <;> rcases w' with v' | B' <;> simp_all [f]
  have hH : H.IsAcyclic := SimpleGraph.IsAcyclic.comap f hf hacyc
  have hdeg : ∀ w, 2 ≤ H.degree w := by
    intro w
    rcases w with v | B
    · obtain ⟨B, hB, B', hB', hBB, hvB, hvB'⟩ := (mem_filter.mp v.property).2
      have hsub : ({.inr ⟨B, hB⟩, .inr ⟨B', hB'⟩} : Finset W) ⊆ H.neighborFinset (.inl v) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> simpa [H, r]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans ?_ (card_le_card hsub)
      rw [card_pair (fun h => hBB (congrArg Subtype.val (Sum.inr_injective h)))]
    · obtain ⟨x, hx, y, hy, hxy, ⟨B₁, hB₁, hne₁, hx₁⟩, ⟨B₂, hB₂, hne₂, hy₂⟩⟩ :=
        hcon B.val B.property
      have hxS : x ∈ S :=
        mem_filter.mpr ⟨mem_univ _, B.val, B.property, B₁, hB₁, Ne.symm hne₁, hx, hx₁⟩
      have hyS : y ∈ S :=
        mem_filter.mpr ⟨mem_univ _, B.val, B.property, B₂, hB₂, Ne.symm hne₂, hy, hy₂⟩
      have hsub : ({.inl ⟨x, hxS⟩, .inl ⟨y, hyS⟩} : Finset W) ⊆ H.neighborFinset (.inr B) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl <;> simpa [H, r]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans ?_ (card_le_card hsub)
      rw [card_pair (fun h => hxy (congrArg Subtype.val (Sum.inl_injective h)))]
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hle : (univ : Finset W).card • 2 ≤ ∑ w, H.degree w :=
    card_nsmul_le_sum _ _ _ fun w _ => hdeg w
  rw [hsum, smul_eq_mul, card_univ] at hle
  obtain ⟨B, hB⟩ := hne
  have : Nonempty W := ⟨.inr ⟨B, hB⟩⟩
  obtain ⟨w, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le (G := H) (by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    omega)
  exact hH c hc

omit [Fintype D] in
lemma exists_labels {B : Finset D} (h3 : B.card = 3)
    (hleaf : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → InOther blocks B x → ¬ InOther blocks B y) :
    ∃ q a b, B = {q, a, b} ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧ ¬ InOther blocks B a ∧
      ¬ InOther blocks B b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
  by_cases hx : InOther blocks {x, y, z} x
  · exact ⟨x, y, z, rfl, hxy, hxz, hyz, hleaf x (by simp) y (by simp) hxy hx,
      hleaf x (by simp) z (by simp) hxz hx⟩
  by_cases hy : InOther blocks {x, y, z} y
  · refine ⟨y, x, z, by ext; simp; tauto, Ne.symm hxy, hyz, hxz, hx, ?_⟩
    exact hleaf y (by simp) z (by simp) hyz hy
  · by_cases hz : InOther blocks {x, y, z} z
    · exact ⟨z, x, y, by ext; simp; tauto, Ne.symm hxz, Ne.symm hyz, hxy, hx, hy⟩
    · exact ⟨x, y, z, rfl, hxy, hxz, hyz, hy, hz⟩

omit [Fintype D] [DecidableEq D] in
lemma incGraph_mono {blocks' : Finset (Finset D)} (h : blocks' ⊆ blocks) :
    incGraph blocks' ≤ incGraph blocks := by
  intro u w huw
  rcases u with d | B <;> rcases w with d' | B'
  · exact absurd huw incGraph_not_adj_inl
  · exact incGraph_adj_inl_inr.mpr ⟨h (incGraph_adj_inl_inr.mp huw).1,
      (incGraph_adj_inl_inr.mp huw).2⟩
  · exact incGraph_adj_inr_inl.mpr ⟨h (incGraph_adj_inr_inl.mp huw).1,
      (incGraph_adj_inr_inl.mp huw).2⟩
  · exact absurd huw incGraph_not_adj_inr

omit [Fintype D] in
/-- **A forest in which every qubit lies in at most two blocks admits a leaf order.** -/
lemma exists_leafOrder [Finite D] (h3 : ∀ B ∈ blocks, B.card = 3)
    (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2) (hacyc : (incGraph blocks).IsAcyclic) :
    ∃ l : List (D × D × D), LeafOrder l ∧ blocksL l = blocks ∧
      (∀ v, cnt v l = (blocks.filter (v ∈ ·)).card) ∧
      ∀ v, v ∈ qubitsL l ↔ ∃ B ∈ blocks, v ∈ B := by
  induction hn : blocks.card generalizing blocks with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    exact ⟨[], trivial, rfl, fun v => rfl, fun v => by simp [qubitsL]⟩
  | succ n ih =>
    obtain ⟨B, hB, hleaf⟩ := exists_leaf hacyc (card_pos.mp (by omega))
    obtain ⟨q, a, b, rfl, hqa, hqb, hab, ha, hb⟩ := exists_labels (h3 _ hB) hleaf
    set B := ({q, a, b} : Finset D) with hBdef
    have hsub : blocks.erase B ⊆ blocks := erase_subset _ _
    obtain ⟨l, hl, hbl, hcnt, hq⟩ := ih (blocks := blocks.erase B)
      (fun B' hB' => h3 B' (hsub hB'))
      (fun v => (card_le_card (filter_subset_filter _ hsub)).trans (hdeg v))
      (hacyc.anti (incGraph_mono hsub)) (by rw [card_erase_of_mem hB, hn]; rfl)
    have hnew : ∀ x, ¬ InOther blocks B x → x ∉ qubitsL l := by
      intro x hx hxl
      obtain ⟨B', hB', hxB'⟩ := (hq x).mp hxl
      exact hx ⟨B', hsub hB', (mem_erase.mp hB').1, hxB'⟩
    have hfil : ∀ v, ((blocks.erase B).filter (v ∈ ·)).card + (if v ∈ B then 1 else 0) =
        (blocks.filter (v ∈ ·)).card := by
      intro v
      rw [filter_erase]
      split_ifs with hv
      · have hmem : B ∈ blocks.filter (v ∈ ·) := by simp [hB, hv]
        rw [card_erase_of_mem hmem]
        have := card_pos.mpr ⟨B, hmem⟩
        omega
      · rw [erase_eq_of_notMem (s := blocks.filter (v ∈ ·)) (a := B) (by simp [hv]), add_zero]
    have hmemB : ∀ v, v ∈ B ↔ v = q ∨ v = a ∨ v = b := fun v => by simp [hBdef]
    refine ⟨(q, a, b) :: l, ⟨hl, hqa, hqb, hab, hnew a ha, hnew b hb, ?_⟩, ?_, fun v => ?_,
      fun v => ?_⟩
    · have := hfil q; rw [ite_eq_left (by simp [hBdef])] at this
      have := hdeg q; rw [hcnt]; omega
    · rw [blocksL, List.map_cons, List.toFinset_cons]
      change insert B (blocksL l) = blocks
      rw [hbl, insert_erase hB]
    · rw [cnt, hcnt, ← hfil v, add_comm]
      congr 1
      exact if_congr (hmemB v).symm rfl rfl
    · simp only [qubitsL, mem_insert, hq]
      constructor
      · rintro (h | h | h | ⟨B', hB', hvB'⟩)
        · exact ⟨B, hB, by rw [hmemB]; tauto⟩
        · exact ⟨B, hB, by rw [hmemB]; tauto⟩
        · exact ⟨B, hB, by rw [hmemB]; tauto⟩
        · exact ⟨B', hsub hB', hvB'⟩
      · rintro ⟨B', hB', hvB'⟩
        by_cases he : B' = B
        · subst he; rw [hmemB] at hvB'; tauto
        · exact Or.inr (Or.inr (Or.inr ⟨B', mem_erase.mpr ⟨he, hB'⟩, hvB'⟩))

namespace Circuit

variable {A : Type*} [DecidableEq A] [Nonempty D] {C : List (Gate (D ⊕ A))}

/-- **A pattern in which every qubit lies in at most two blocks and whose incidence graph has a
cycle misses the sharing floor by at least two** (new; the "only if" direction of
arXiv:2610.01024v3, Conjecture 40, for such patterns). Every Hadamard-free `{CNOT, X, T}` circuit
with clean ancillas implementing `∏_B CCZ_B` exactly needs at least `2n + 3` `T` gates. -/
theorem degreeTwo_tCount_ge (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2)
    (hC : Implements C (cczPhase blocks)) (hcyc : ¬ (incGraph blocks).IsAcyclic) :
    2 * Fintype.card D + 3 ≤ tCount C :=
  tCount_ge_of_not_isAcyclic h3 hlin hcov hC hcyc (not_trianglesFullyCrossed hlin hdeg)

/-- **The dichotomy for the sharing floor when every qubit lies in at most two blocks** (new;
arXiv:2610.01024v3, Conjecture 40, for such patterns). Let the `CCZ` blocks be three-element
sets, pairwise sharing at most one qubit, covering the `n` data qubits, each qubit in at most
two blocks. Some Hadamard-free `{CNOT, X, T}` circuit (one clean ancilla) implements
`∏_B CCZ_B` exactly with `2n + 1` `T` gates (the sharing floor, a lower bound for all such
circuits with clean ancillas) if and only if the incidence graph of qubits and blocks is a
forest. Otherwise every such circuit needs at least `2n + 3` (`degreeTwo_tCount_ge`). -/
theorem degreeTwo_floor_iff (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) (hdeg : ∀ v : D, (blocks.filter (v ∈ ·)).card ≤ 2) :
    (∃ C : List (Gate (D ⊕ Unit)),
      Implements C (cczPhase blocks) ∧ tCount C = 2 * Fintype.card D + 1) ↔
    (incGraph blocks).IsAcyclic := by
  constructor
  · rintro ⟨C, hC, hcount⟩
    by_contra hcyc
    have := degreeTwo_tCount_ge h3 hlin hcov hdeg hC hcyc
    omega
  · intro hacyc
    obtain ⟨l, hl, hbl, -, hq⟩ := exists_leafOrder h3 hdeg hacyc
    have := (leafOrder_tCount_eq hl fun p => (hq p).mpr (hcov p)).1
    rwa [hbl] at this

end Circuit

end TCount
