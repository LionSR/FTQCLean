/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.Construction

/-!
# Splicing along a forest of `CCZ` blocks in which every qubit lies in at most two blocks

Mazumder (arXiv:2610.01024v3, Proposition 39) splices the seven-term polynomials of `CCZ`
blocks along a forest and meets the sharing floor `2n + 1` when every block has at most three
neighbours in the forest. This file proves the case in which every qubit lies in at most two
blocks, with the blocks given in a leaf order (`TCount.LeafOrder`): each new block `(q, a, b)`
brings two new qubits `a, b`, and `q` is new or lies in exactly one earlier block.

* `TCount.leafOrder_terms`: a phase polynomial with exactly `2n + 1` odd coefficients.
* `TCount.Circuit.leafOrder_tCount_eq`: the minimum Hadamard-free `T`-count with clean ancillas
  is exactly `2n + 1`.

The construction (`TCount.build`) keeps, for every qubit in exactly one block, a *port*: two
terms `c₁ [m]` and `c₂ [x_v ⊕ m]` with odd coefficients. A block attached at `q` is lifted by
the port form `m` of `q`; its terms `-[m]` and `[x_q ⊕ m]` combine with the port into even
terms, so it adds four odd terms. A new component is lifted by a spare form whose term cancels
its correction, and adds six. No collision between the parities of different blocks has to be
excluded: the count is exact by construction.

With `TCount.Circuit.tCount_ge_of_not_isAcyclic` (no triangle is fully crossed when every qubit
lies in at most two blocks) this decides the sharing floor for such patterns, up to the graph
fact, not formalized here, that a forest admits a leaf order.
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] in
/-- The qubits of a list of triples. -/
def qubitsL : List (D × D × D) → Finset D
  | [] => ∅
  | (q, a, b) :: l => insert q (insert a (insert b (qubitsL l)))

omit [Fintype D] in
/-- The number of triples containing `v`. -/
def cnt (v : D) : List (D × D × D) → ℕ
  | [] => 0
  | (q, a, b) :: l => (if v = q ∨ v = a ∨ v = b then 1 else 0) + cnt v l

omit [Fintype D] in
/-- The qubits in exactly one triple. -/
def freeL (l : List (D × D × D)) : Finset D := (qubitsL l).filter fun v => cnt v l = 1

omit [Fintype D] in
/-- A leaf order, newest triple first: each triple `(q, a, b)` has distinct qubits, `a` and `b`
are new, and `q` is new or lies in exactly one earlier triple. -/
def LeafOrder : List (D × D × D) → Prop
  | [] => True
  | (q, a, b) :: l => LeafOrder l ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧ a ∉ qubitsL l ∧ b ∉ qubitsL l ∧
      cnt q l ≤ 1

omit [Fintype D] in
lemma mem_qubitsL_iff (v : D) (l : List (D × D × D)) : v ∈ qubitsL l ↔ 0 < cnt v l := by
  induction l with
  | nil => simp [qubitsL, cnt]
  | cons t l ih =>
    obtain ⟨q, a, b⟩ := t
    simp only [qubitsL, cnt, mem_insert, ih]
    by_cases h : v = q ∨ v = a ∨ v = b
    · rw [ite_eq_left h]; exact ⟨fun _ => by omega, fun _ => by tauto⟩
    · rw [ite_eq_right h]; constructor
      · rintro (h' | h' | h' | h') <;> [exact absurd (Or.inl h') h;
          exact absurd (Or.inr (Or.inl h')) h; exact absurd (Or.inr (Or.inr h')) h; omega]
      · intro h'; right; right; right; omega

omit [Fintype D] in
lemma cnt_eq_zero {v : D} {l : List (D × D × D)} (h : v ∉ qubitsL l) : cnt v l = 0 := by
  have := (mem_qubitsL_iff v l).not.mp h; omega

omit [Fintype D] in
lemma freeL_root {q a b : D} {l : List (D × D × D)} (hq : q ∉ qubitsL l) (ha : a ∉ qubitsL l)
    (hb : b ∉ qubitsL l) :
    freeL ((q, a, b) :: l) = insert q (insert a (insert b (freeL l))) := by
  ext v
  simp only [freeL, mem_filter, mem_insert]
  simp only [qubitsL, cnt, mem_insert]
  by_cases h : v = q ∨ v = a ∨ v = b
  · have hv : v ∉ qubitsL l := by rcases h with rfl | rfl | rfl <;> assumption
    rw [ite_eq_left h, cnt_eq_zero hv]
    tauto
  · rw [ite_eq_right h, zero_add]
    simp only [not_or] at h
    simp only [h, false_or]

omit [Fintype D] in
lemma freeL_attach {q a b : D} {l : List (D × D × D)} (hq : q ∈ qubitsL l) (hc : cnt q l = 1)
    (ha : a ∉ qubitsL l) (hb : b ∉ qubitsL l) (hqa : q ≠ a) (hqb : q ≠ b) :
    freeL ((q, a, b) :: l) = insert a (insert b ((freeL l).erase q)) := by
  ext v
  simp only [freeL, mem_filter, mem_insert, mem_erase]
  simp only [qubitsL, cnt, mem_insert]
  by_cases h : v = q ∨ v = a ∨ v = b
  · rw [ite_eq_left h]
    rcases h with rfl | rfl | rfl
    · rw [hc]; simp [hqa, hqb]
    · rw [cnt_eq_zero ha]; simp
    · rw [cnt_eq_zero hb]; simp
  · rw [ite_eq_right h, zero_add]
    simp only [not_or] at h
    simp only [h, false_or, ne_eq, not_false_eq_true, true_and]

/-- The bookkeeping of the construction: committed terms `L`; for each free qubit `v` a port,
the two terms `c₁ v · [m v]` and `c₂ v · [x_v ⊕ m v]`; and a spare term `[s]`. -/
structure FState (D : Type*) where
  /-- Committed terms. -/
  L : List (Term D)
  /-- Port forms. -/
  m : D → Aff D
  /-- First port coefficients. -/
  c₁ : D → ZMod 8
  /-- Second port coefficients. -/
  c₂ : D → ZMod 8
  /-- The spare form. -/
  s : Aff D

/-- The construction, newest triple first. A new root `(q, a, b)` is the seven-term `CCZ`
polynomial lifted by the spare form, whose correction `-[s]` cancels the spare; its terms become
three ports and a new spare. A triple attached at the port of `q` is lifted by the port form:
its terms `-[m]`, `[x_q ⊕ m]` combine with the port into even terms, and the rest become two
ports and two committed terms. -/
def build : List (D × D × D) → FState D
  | [] => ⟨[], fun _ => 0, fun _ => 1, fun _ => 1, 0⟩
  | (q, a, b) :: l =>
    let S := build l
    if q ∈ qubitsL l then
      let ℓ := S.m q
      ⟨S.L ++ [⟨S.c₁ q - 1, ℓ⟩, ⟨S.c₂ q + 1, Aff.var q + ℓ⟩, ⟨1, Aff.var a + ℓ⟩,
          ⟨-1, Aff.var q + Aff.var b + ℓ⟩],
        Function.update (Function.update S.m a (Aff.var b + ℓ)) b (Aff.var q + Aff.var a + ℓ),
        Function.update (Function.update S.c₁ a 1) b (-1),
        Function.update (Function.update S.c₂ a (-1)) b 1, S.s⟩
    else
      let ℓ := S.s
      ⟨S.L,
        Function.update (Function.update (Function.update S.m q (Aff.var a + ℓ)) a
          (Aff.var b + ℓ)) b (Aff.var q + ℓ),
        Function.update (Function.update (Function.update S.c₁ q 1) a 1) b 1,
        Function.update (Function.update (Function.update S.c₂ q (-1)) a (-1)) b (-1),
        Aff.var q + Aff.var a + Aff.var b + ℓ⟩

/-- The value of the port of `v`. -/
def FState.port (S : FState D) (v : D) (x : D → ZMod 2) : ZMod 8 :=
  S.c₁ v * bitZ8 ((S.m v).eval x) + S.c₂ v * bitZ8 ((Aff.var v + S.m v).eval x)

lemma key7 (A B C Y : ZMod 2) :
    bitZ8 (A + Y) + bitZ8 (B + Y) - bitZ8 (B + C + Y) + bitZ8 (C + Y) - bitZ8 (A + B + Y)
      - bitZ8 (A + C + Y) + bitZ8 (A + B + C + Y) = four (A * B * C) + bitZ8 Y := by
  revert A B C Y; decide

lemma odd8_sub_one (c : ZMod 8) (h : odd8 c = 1) : odd8 (c - 1) = 0 := by
  rw [odd8_sub, h, odd8_one, sub_self]

lemma odd8_add_one (c : ZMod 8) (h : odd8 c = 1) : odd8 (c + 1) = 0 := by
  rw [odd8_add, h, odd8_one]; decide

/-- **The invariant of the construction.** -/
theorem build_spec (l : List (D × D × D)) (hl : LeafOrder l) :
    (∀ x, evalTerms (build l).L x + ∑ v ∈ freeL l, (build l).port v x +
      bitZ8 ((build l).s.eval x) = cczListPhase l x) ∧
    oddCount (build l).L + 2 * (freeL l).card = 2 * (qubitsL l).card ∧
    ∀ v ∈ freeL l, odd8 ((build l).c₁ v) = 1 ∧ odd8 ((build l).c₂ v) = 1 := by
  induction l with
  | nil =>
    refine ⟨fun x => ?_, by simp [build, oddCount, freeL, qubitsL], by simp [freeL, qubitsL]⟩
    simp only [build, evalTerms_nil, freeL, qubitsL, filter_empty, sum_empty, add_zero,
      Aff.eval_zero, zero_add, cczListPhase, List.map_nil, List.sum_nil]
    decide
  | cons t l ih =>
    obtain ⟨q, a, b⟩ := t
    obtain ⟨hl', hqa, hqb, hab, ha, hb, hc⟩ := hl
    obtain ⟨IH1, IH2, IH3⟩ := ih hl'
    set S := build l with hS
    by_cases hq : q ∈ qubitsL l
    · have hc1 : cnt q l = 1 := by have := (mem_qubitsL_iff q l).mp hq; omega
      have hF : q ∈ freeL l := mem_filter.mpr ⟨hq, hc1⟩
      have hbuild : build ((q, a, b) :: l) =
          ⟨S.L ++ [⟨S.c₁ q - 1, S.m q⟩, ⟨S.c₂ q + 1, Aff.var q + S.m q⟩, ⟨1, Aff.var a + S.m q⟩,
            ⟨-1, Aff.var q + Aff.var b + S.m q⟩],
          Function.update (Function.update S.m a (Aff.var b + S.m q)) b
            (Aff.var q + Aff.var a + S.m q),
          Function.update (Function.update S.c₁ a 1) b (-1),
          Function.update (Function.update S.c₂ a (-1)) b 1, S.s⟩ := by
        rw [build, ite_eq_left hq]
      rw [hbuild, freeL_attach hq hc1 ha hb hqa hqb]
      have haF : a ∉ insert b ((freeL l).erase q) := by
        simp only [mem_insert, mem_erase, not_or]
        exact ⟨hab, fun h => ha (mem_filter.mp h.2).1⟩
      have hbF : b ∉ (freeL l).erase q := fun h => hb (mem_filter.mp (mem_erase.mp h).2).1
      have hrest : ∀ v ∈ (freeL l).erase q, v ≠ a ∧ v ≠ b := by
        intro v hv
        have := (mem_filter.mp (mem_erase.mp hv).2).1
        exact ⟨fun h => ha (h ▸ this), fun h => hb (h ▸ this)⟩
      refine ⟨fun x => ?_, ?_, ?_⟩
      · rw [sum_insert haF, sum_insert hbF]
        have hsum : ∑ v ∈ (freeL l).erase q, FState.port ⟨S.L ++ [⟨S.c₁ q - 1, S.m q⟩,
            ⟨S.c₂ q + 1, Aff.var q + S.m q⟩, ⟨1, Aff.var a + S.m q⟩,
            ⟨-1, Aff.var q + Aff.var b + S.m q⟩],
            Function.update (Function.update S.m a (Aff.var b + S.m q)) b
              (Aff.var q + Aff.var a + S.m q),
            Function.update (Function.update S.c₁ a 1) b (-1),
            Function.update (Function.update S.c₂ a (-1)) b 1, S.s⟩ v x =
            ∑ v ∈ (freeL l).erase q, S.port v x := by
          refine sum_congr rfl fun v hv => ?_
          simp [FState.port, (hrest v hv).1, (hrest v hv).2]
        rw [hsum]
        have IH := IH1 x
        rw [← add_sum_erase _ _ hF] at IH
        have hph : cczListPhase ((q, a, b) :: l) x = four (x q * x a * x b) + cczListPhase l x := by
          simp [cczListPhase]
        rw [hph, ← IH]
        have k := key7 (x q) (x a) (x b) ((S.m q).eval x)
        simp only [FState.port, Function.update_apply, ite_eq_right hab,
          ite_eq_right (Ne.symm hab), ite_true,
          evalTerms_append, evalTerms_cons, evalTerms_nil, Term.eval, Aff.eval_add, Aff.eval_var]
        set y := (S.m q).eval x
        rw [show x a + (x b + y) = x a + x b + y by ring,
          show x b + (x q + x a + y) = x q + x a + x b + y by ring]
        linear_combination k
      · have hodd := IH3 q hF
        have h4 : oddCount ([⟨S.c₁ q - 1, S.m q⟩, ⟨S.c₂ q + 1, Aff.var q + S.m q⟩,
            ⟨1, Aff.var a + S.m q⟩, ⟨-1, Aff.var q + Aff.var b + S.m q⟩] : List (Term D)) = 2 := by
          simp [oddCount, odd8_sub_one _ hodd.1, odd8_add_one _ hodd.2,
            odd8_one, odd8_neg_one]
        have hQ : (qubitsL ((q, a, b) :: l)).card = (qubitsL l).card + 2 := by
          simp only [qubitsL]
          rw [card_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hq)),
            card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb]
        have hFc := card_pos.mpr ⟨q, hF⟩
        rw [oddCount_append, h4, card_insert_of_notMem haF, card_insert_of_notMem hbF,
          card_erase_of_mem hF, hQ]
        omega
      · intro v hv
        simp only [mem_insert] at hv
        rcases hv with rfl | rfl | hv
        · simp [hab, odd8_one, odd8_neg_one]
        · simp [odd8_one, odd8_neg_one]
        · have := IH3 v (mem_erase.mp hv).2
          simpa [Function.update_apply, (hrest v hv).1, (hrest v hv).2] using this
    · have hc0 : cnt q l = 0 := cnt_eq_zero hq
      have hbuild : build ((q, a, b) :: l) =
          ⟨S.L,
            Function.update (Function.update (Function.update S.m q (Aff.var a + S.s)) a
              (Aff.var b + S.s)) b (Aff.var q + S.s),
            Function.update (Function.update (Function.update S.c₁ q 1) a 1) b 1,
            Function.update (Function.update (Function.update S.c₂ q (-1)) a (-1)) b (-1),
            Aff.var q + Aff.var a + Aff.var b + S.s⟩ := by
        rw [build, ite_eq_right hq]
      rw [hbuild, freeL_root hq ha hb]
      have hFQ : ∀ v ∈ freeL l, v ∈ qubitsL l := fun v hv => (mem_filter.mp hv).1
      have hqF : q ∉ insert a (insert b (freeL l)) := by
        simp only [mem_insert, not_or]; exact ⟨hqa, hqb, fun h => hq (hFQ q h)⟩
      have haF : a ∉ insert b (freeL l) := by
        simp only [mem_insert, not_or]; exact ⟨hab, fun h => ha (hFQ a h)⟩
      have hbF : b ∉ freeL l := fun h => hb (hFQ b h)
      have hrest : ∀ v ∈ freeL l, v ≠ q ∧ v ≠ a ∧ v ≠ b := fun v hv =>
        ⟨fun h => hq (h ▸ hFQ v hv), fun h => ha (h ▸ hFQ v hv), fun h => hb (h ▸ hFQ v hv)⟩
      refine ⟨fun x => ?_, ?_, ?_⟩
      · rw [sum_insert hqF, sum_insert haF, sum_insert hbF]
        have hsum : ∑ v ∈ freeL l, FState.port ⟨S.L,
            Function.update (Function.update (Function.update S.m q (Aff.var a + S.s)) a
              (Aff.var b + S.s)) b (Aff.var q + S.s),
            Function.update (Function.update (Function.update S.c₁ q 1) a 1) b 1,
            Function.update (Function.update (Function.update S.c₂ q (-1)) a (-1)) b (-1),
            Aff.var q + Aff.var a + Aff.var b + S.s⟩ v x = ∑ v ∈ freeL l, S.port v x := by
          refine sum_congr rfl fun v hv => ?_
          simp [FState.port, (hrest v hv).1, (hrest v hv).2.1, (hrest v hv).2.2]
        rw [hsum]
        have IH := IH1 x
        have hph : cczListPhase ((q, a, b) :: l) x = four (x q * x a * x b) + cczListPhase l x := by
          simp [cczListPhase]
        rw [hph, ← IH]
        have k := key7 (x q) (x a) (x b) (S.s.eval x)
        simp only [FState.port, Function.update_apply, ite_eq_right hab, ite_eq_right (Ne.symm hab),
          ite_eq_right hqa, ite_eq_right (Ne.symm hqa), ite_eq_right hqb,
          ite_eq_right (Ne.symm hqb), ite_true,
          Aff.eval_add, Aff.eval_var]
        set y := S.s.eval x
        rw [show x q + (x a + y) = x q + x a + y by ring,
          show x a + (x b + y) = x a + x b + y by ring,
          show x b + (x q + y) = x q + x b + y by ring]
        linear_combination k
      · have hQ : (qubitsL ((q, a, b) :: l)).card = (qubitsL l).card + 3 := by
          simp only [qubitsL]
          rw [card_insert_of_notMem (by simp [hqa, hqb, hq]),
            card_insert_of_notMem (by simp [hab, ha]), card_insert_of_notMem hb]
        change oddCount S.L + _ = _
        rw [card_insert_of_notMem hqF, card_insert_of_notMem haF, card_insert_of_notMem hbF, hQ]
        omega
      · intro v hv
        simp only [mem_insert] at hv
        rcases hv with rfl | rfl | rfl | hv
        · simp [hqa, hqb, odd8_one, odd8_neg_one]
        · simp [hab, odd8_one, odd8_neg_one]
        · simp [odd8_one, odd8_neg_one]
        · have := IH3 v hv
          simpa [Function.update_apply, (hrest v hv).1, (hrest v hv).2.1, (hrest v hv).2.2]
            using this

omit [Fintype D] [DecidableEq D] in
lemma evalTerms_flatMap {ι : Type*} [Fintype D] (l : List ι) (f : ι → List (Term D))
    (x : D → ZMod 2) : evalTerms (l.flatMap f) x = (l.map fun i => evalTerms (f i) x).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, evalTerms_append, ih]

omit [Fintype D] [DecidableEq D] in
lemma oddCount_flatMap {ι : Type*} (l : List ι) (f : ι → List (Term D)) :
    oddCount (l.flatMap f) = (l.map fun i => oddCount (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.flatMap_cons, oddCount_append, ih]

/-- **Splicing along a forest in which every qubit lies in at most two blocks** (the
construction of arXiv:2610.01024v3, Proposition 39 / Lemma 39, for this case; proved here with
explicit bookkeeping of ports). For triples in a leaf order, the phase `∑ 4 x_q x_a x_b` has a
phase polynomial with exactly `2n + 1` odd coefficients, `n` the number of qubits. -/
theorem leafOrder_terms (l : List (D × D × D)) (hl : LeafOrder l) :
    ∃ L : List (Term D), oddCount L = 2 * (qubitsL l).card + 1 ∧
      ∀ x, evalTerms L x = cczListPhase l x + 0 := by
  obtain ⟨h1, h2, h3⟩ := build_spec l hl
  set S := build l
  let P : D → List (Term D) := fun v => [⟨S.c₁ v, S.m v⟩, ⟨S.c₂ v, Aff.var v + S.m v⟩]
  refine ⟨S.L ++ (freeL l).toList.flatMap P ++ [⟨1, S.s⟩], ?_, fun x => ?_⟩
  · have hP : ∀ v ∈ (freeL l).toList, oddCount (P v) = 2 := by
      intro v hv
      have := h3 v (mem_toList.mp hv)
      simp [P, oddCount, this.1, this.2]
    rw [oddCount_append, oddCount_append, oddCount_flatMap,
      List.map_congr_left hP, List.map_const', List.sum_replicate, length_toList]
    simp only [oddCount, List.countP_singleton, odd8_one, decide_true, ite_true, smul_eq_mul]
      at h2 ⊢
    omega
  · rw [evalTerms_append, evalTerms_append, evalTerms_flatMap, ← h1 x]
    have : ((freeL l).toList.map fun v => evalTerms (P v) x).sum = ∑ v ∈ freeL l, S.port v x := by
      rw [Finset.sum_map_toList]
      refine sum_congr rfl fun v _ => ?_
      simp [P, FState.port, Term.eval]
    rw [this]
    simp [Term.eval]

omit [Fintype D] in
/-- The block of a triple. -/
def tripleSet (t : D × D × D) : Finset D := {t.1, t.2.1, t.2.2}

omit [Fintype D] in
/-- The blocks of a list of triples. -/
def blocksL (l : List (D × D × D)) : Finset (Finset D) := (l.map tripleSet).toFinset

omit [Fintype D] in
lemma subset_qubitsL {l : List (D × D × D)} {B : Finset D} (hB : B ∈ l.map tripleSet) :
    B ⊆ qubitsL l := by
  induction l with
  | nil => simp at hB
  | cons t l ih =>
    obtain ⟨q, a, b⟩ := t
    simp only [List.map_cons, List.mem_cons] at hB
    rcases hB with rfl | hB
    · intro v hv; simp only [tripleSet, mem_insert, mem_singleton] at hv
      simp only [qubitsL, mem_insert]; tauto
    · exact (ih hB).trans fun v hv => by simp only [qubitsL, mem_insert]; tauto

omit [Fintype D] in
lemma exists_mem_of_qubitsL {l : List (D × D × D)} {v : D} (hv : v ∈ qubitsL l) :
    ∃ B ∈ l.map tripleSet, v ∈ B := by
  induction l with
  | nil => simp [qubitsL] at hv
  | cons t l ih =>
    obtain ⟨q, a, b⟩ := t
    simp only [qubitsL, mem_insert] at hv
    rcases hv with rfl | rfl | rfl | hv
    · exact ⟨_, List.mem_cons_self .., by simp [tripleSet]⟩
    · exact ⟨_, List.mem_cons_self .., by simp [tripleSet]⟩
    · exact ⟨_, List.mem_cons_self .., by simp [tripleSet]⟩
    · obtain ⟨B, hB, hvB⟩ := ih hv
      exact ⟨B, List.mem_cons_of_mem _ hB, hvB⟩

omit [Fintype D] in
/-- The blocks of a leaf order are three-element sets, pairwise sharing at most one qubit, and
listed without repetition. -/
lemma LeafOrder.blocks {l : List (D × D × D)} (hl : LeafOrder l) :
    (∀ B ∈ l.map tripleSet, B.card = 3) ∧ (l.map tripleSet).Nodup ∧
      ∀ B ∈ l.map tripleSet, ∀ B' ∈ l.map tripleSet, B ≠ B' → (B ∩ B').card ≤ 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨q, a, b⟩ := t
    obtain ⟨hl', hqa, hqb, hab, ha, hb, -⟩ := hl
    obtain ⟨I1, I2, I3⟩ := ih hl'
    have hN : (tripleSet (q, a, b)).card = 3 := by
      simp [tripleSet, card_insert_of_notMem, hqa, hqb, hab]
    have hint : ∀ B ∈ l.map tripleSet, (tripleSet (q, a, b) ∩ B).card ≤ 1 := by
      intro B hB
      have hsub : tripleSet (q, a, b) ∩ B ⊆ {q} := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
        have hvQ := subset_qubitsL hB hv2
        simp only [tripleSet, mem_insert, mem_singleton] at hv1 ⊢
        rcases hv1 with rfl | rfl | rfl
        · rfl
        · exact absurd hvQ ha
        · exact absurd hvQ hb
      exact (card_le_card hsub).trans (by simp)
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.mem_cons]
      rintro B (rfl | hB)
      · exact hN
      · exact I1 B hB
    · refine List.nodup_cons.mpr ⟨fun h => ha ?_, I2⟩
      exact subset_qubitsL h (by simp [tripleSet])
    · simp only [List.map_cons, List.mem_cons]
      rintro B (rfl | hB) B' (rfl | hB') hne
      · exact absurd rfl hne
      · exact hint B' hB'
      · rw [inter_comm]; exact hint B hB
      · exact I3 B hB B' hB' hne

omit [Fintype D] in
lemma LeafOrder.distinct {l : List (D × D × D)} (hl : LeafOrder l) {t : D × D × D} (ht : t ∈ l) :
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  induction l with
  | nil => simp at ht
  | cons s l ih =>
    obtain ⟨q, a, b⟩ := s
    obtain ⟨hl', hqa, hqb, hab, -⟩ := hl
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hqa, hqb, hab⟩
    · exact ih hl' ht

omit [Fintype D] in
lemma cczPhase_blocksL {l : List (D × D × D)} (hl : LeafOrder l) (x : D → ZMod 2) :
    cczPhase (blocksL l) x = cczListPhase l x := by
  obtain ⟨-, hnd, -⟩ := hl.blocks
  rw [cczPhase, blocksL, List.sum_toFinset _ hnd, cczListPhase, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨q, a, b⟩ := t
  obtain ⟨hqa, hqb, hab⟩ := hl.distinct ht
  simp [tripleSet, prod_insert, hqa, hqb, hab, mul_assoc]

namespace Circuit

/-- **Exact `T`-count of a forest of `CCZ` blocks in which every qubit lies in at most two
blocks** (the sharing floor of arXiv:2610.01024v3 is attained; the construction is that of its
Proposition 39 in this case). Let the blocks be given by triples in a leaf order (each new triple
`(q, a, b)` brings two new qubits `a, b`, and `q` is new or lies in exactly one earlier triple),
covering the `n` data qubits. Then some Hadamard-free `{CNOT, X, T}` circuit with one clean
ancilla implements `∏_B CCZ_B` exactly with `2n + 1` `T` gates, and every Hadamard-free circuit
with clean ancillas implementing it needs at least `2n + 1`. -/
theorem leafOrder_tCount_eq [Nonempty D] {l : List (D × D × D)} (hl : LeafOrder l)
    (hcov : ∀ p : D, p ∈ qubitsL l) :
    (∃ C : List (Gate (D ⊕ Unit)),
      Implements C (cczPhase (blocksL l)) ∧ tCount C = 2 * Fintype.card D + 1) ∧
    ∀ {A : Type} [DecidableEq A] (C : List (Gate (D ⊕ A))),
      Implements C (cczPhase (blocksL l)) → 2 * Fintype.card D + 1 ≤ tCount C := by
  obtain ⟨h3, -, hlin⟩ := hl.blocks
  have hQ : qubitsL l = univ := eq_univ_of_forall hcov
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨L, hodd, hL⟩ := leafOrder_terms l hl
    obtain ⟨himpl, hcount⟩ := realize_implements (L := L) (c := 0)
      (φ := cczPhase (blocksL l)) fun x => by rw [hL, cczPhase_blocksL hl]
    refine ⟨realize L, himpl, ?_⟩
    rw [hcount, hodd, hQ, card_univ]
  · refine sharing_floor (fun B hB => h3 B (List.mem_toFinset.mp hB))
      (fun B hB B' hB' => hlin B (List.mem_toFinset.mp hB) B' (List.mem_toFinset.mp hB'))
      (fun p => ?_) hC
    obtain ⟨B, hB, hpB⟩ := (exists_mem_of_qubitsL (hcov p))
    exact ⟨B, List.mem_toFinset.mpr hB, hpB⟩

end Circuit

end TCount
