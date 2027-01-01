/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.State
import Mathlib.Data.List.GetD

/-!
# Edmonds' algorithm with explicit data structures: paths in the tree

The parent edges of the implementation (`Edmonds.Blossom.Impl.Conc.par`) are followed from a
tree node to the root, giving the list of its ancestors (`Conc.chainL`, at most `|V|` of them).
This list is an alternating walk of Algorithm 17.6 (`Edmonds.Blossom.Impl.chainWalk`), and two
such lists share exactly a common prefix (`PChain.eq_of_getD_eq`), the path to the nearest
common ancestor, where the odd cycle of a blossom detection closes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Subroutines 17.1 and 17.5).
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V]

namespace Conc

/-- The parent of a tree node: the surface node of the outer end of its parent edge. -/
def parent (c : Conc V) (X : Finset V) : Finset V := c.top (c.par X).1

/-- The ancestors of a tree node, from the node towards the root, at most `f + 1` of them. -/
def ancL (c : Conc V) : ℕ → Finset V → List (Finset V)
  | 0, X => [X]
  | f + 1, X => if X = c.top c.r then [X] else X :: ancL c f (c.parent X)

/-- The ancestors of a tree node, from the root to the node. -/
def chainL (c : Conc V) (f : ℕ) (X : Finset V) : List (Finset V) := (c.ancL f X).reverse

/-- The nodes of a walk given as a list. -/
def nodeFn (L : List (Finset V)) (t : ℕ) : Finset V := L.getD t ∅

/-- The end in node `t` of the edge from node `t` to node `t + 1`: the parent end of the parent
edge of node `t + 1`. -/
def srcFn (c : Conc V) (L : List (Finset V)) (t : ℕ) : V := (c.par (L.getD (t + 1) ∅)).1

/-- The end in node `t + 1` of the edge from node `t` to node `t + 1`. -/
def tgtFn (c : Conc V) (L : List (Finset V)) (t : ℕ) : V := (c.par (L.getD (t + 1) ∅)).2

theorem chainL_zero (c : Conc V) (X : Finset V) : c.chainL 0 X = [X] := rfl

theorem chainL_succ (c : Conc V) (f : ℕ) (X : Finset V) :
    c.chainL (f + 1) X = if X = c.top c.r then [X] else c.chainL f (c.parent X) ++ [X] := by
  unfold chainL; rw [ancL]; split_ifs <;> simp

end Conc

/-- The common prefix length of two lists. -/
def cpl : List (Finset V) → List (Finset V) → ℕ
  | a :: l, b :: l' => if a = b then cpl l l' + 1 else 0
  | _, _ => 0

theorem cpl_spec : ∀ (L L' : List (Finset V)), cpl L L' ≤ L.length ∧ cpl L L' ≤ L'.length ∧
    (∀ s < cpl L L', L.getD s ∅ = L'.getD s ∅) ∧
    (cpl L L' < L.length → cpl L L' < L'.length → L.getD (cpl L L') ∅ ≠ L'.getD (cpl L L') ∅)
  | [], _ => by simp [cpl]
  | _ :: _, [] => by simp [cpl]
  | a :: l, b :: l' => by
    obtain ⟨h1, h2, h3, h4⟩ := cpl_spec l l'
    simp only [cpl]
    split_ifs with hab
    · refine ⟨by simp; omega, by simp; omega, fun s hs => ?_, fun hl hl' => ?_⟩
      · rcases s with _ | s
        · simp [hab]
        · simp only [List.getD_cons_succ]; exact h3 s (by omega)
      · simp only [List.getD_cons_succ]
        exact h4 (by simp at hl; omega) (by simp at hl'; omega)
    · simp [hab]

section Tree

variable [Fintype V] {E : Finset (Sym2 V)} {w : Sym2 V → ℚ} {c : Conc V} {rk : Finset V → ℕ}

/-- A list of tree nodes, each the parent of the next, none after the first the root. -/
def PChain (c : Conc V) (L : List (Finset V)) : Prop :=
  (∀ X ∈ L, X ∈ c.O ∨ X ∈ c.I) ∧ ∀ t, t + 1 < L.length →
    L.getD t ∅ = c.parent (L.getD (t + 1) ∅) ∧ L.getD (t + 1) ∅ ≠ c.top c.r

omit [DecidableEq V] [Fintype V] in
theorem getD_mem {L : List (Finset V)} {t : ℕ} (ht : t < L.length) : L.getD t ∅ ∈ L := by
  rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _

omit [Fintype V] in
theorem chainL_spec (hT : TreeOK E w c rk) : ∀ f X, (X ∈ c.O ∨ X ∈ c.I) →
    PChain c (c.chainL f X) ∧ 0 < (c.chainL f X).length ∧
      (c.chainL f X).getD ((c.chainL f X).length - 1) ∅ = X ∧
      ((c.chainL f X).getD 0 ∅ = c.top c.r ∨ (c.chainL f X).length = f + 1) := by
  intro f
  induction f with
  | zero =>
    intro X hX
    refine ⟨⟨fun Y hY => ?_, fun t ht => ?_⟩, by simp [Conc.chainL_zero], ?_, ?_⟩
    · rw [Conc.chainL_zero, List.mem_singleton] at hY; subst hY; exact hX
    · simp [Conc.chainL_zero] at ht
    · simp [Conc.chainL_zero]
    · simp [Conc.chainL_zero]
  | succ f ih =>
    intro X hX
    rw [Conc.chainL_succ]
    split_ifs with hXR
    · refine ⟨⟨fun Y hY => ?_, fun t ht => ?_⟩, by simp, by simp, by simp [hXR]⟩
      · rw [List.mem_singleton] at hY; subst hY; exact hX
      · simp at ht
    · obtain ⟨h1, h2, h3, h4⟩ := ih (c.parent X) (hT.lab X hX hXR)
      set L := c.chainL f (c.parent X) with hLdef
      refine ⟨⟨fun Y hY => ?_, fun t ht => ?_⟩, by simp, ?_, ?_⟩
      · rcases List.mem_append.mp hY with hY | hY
        · exact h1.1 Y hY
        · rw [List.mem_singleton] at hY; subst hY; exact hX
      · simp only [List.length_append, List.length_singleton] at ht
        by_cases ht' : t + 1 < L.length
        · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ ht']
          exact h1.2 t ht'
        · have htl : t + 1 = L.length := by omega
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
            htl, Nat.sub_self, List.getD_cons_zero, show t = L.length - 1 by omega, h3]
          exact ⟨rfl, hXR⟩
      · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
        rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
      · rcases h4 with h4 | h4
        · left; rw [List.getD_append _ _ _ _ h2, h4]
        · right; simp [h4]

namespace PChain

variable {L L' : List (Finset V)}

omit [DecidableEq V] [Fintype V] in
theorem rank_lt (hT : TreeOK E w c rk) (hL : PChain c L) {i j : ℕ} (hij : i < j)
    (hj : j < L.length) : rk (L.getD i ∅) < rk (L.getD j ∅) := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨h1, h2⟩ := hL.2 j hj
    have h3 := hT.rank _ (hL.1 _ (getD_mem hj)) h2
    rw [← Conc.parent, ← h1] at h3
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact (ih h (by omega)).trans h3
    · subst h; exact h3

omit [DecidableEq V] [Fintype V] in
theorem inj (hT : TreeOK E w c rk) (hL : PChain c L) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (h : L.getD i ∅ = L.getD j ∅) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd (hL.rank_lt hT hij hj) (by rw [h]; exact lt_irrefl _)
  · rfl
  · exact absurd (hL.rank_lt hT hij hi) (by rw [h]; exact lt_irrefl _)

theorem length_le (hinv : Inv E w c.abs) (hT : TreeOK E w c rk) (hL : PChain c L) :
    L.length ≤ Fintype.card V := by
  have : (range L.length).card ≤ c.S.card := by
    refine card_le_card_of_injOn (fun t => L.getD t ∅) (fun t ht => ?_) fun i hi j hj h => ?_
    · rcases hL.1 _ (getD_mem (mem_range.mp ht)) with h' | h'
      · exact hinv.O_sub h'
      · exact hinv.I_sub h'
    · exact hL.inj hT (mem_range.mp hi) (mem_range.mp hj) h
  rw [card_range] at this
  exact this.trans hinv.card_S_le

/-- The labels alternate along a chain from the root. -/
theorem lab (h : Rel E w c) (hT : TreeOK E w c rk) (hL : PChain c L)
    (h0 : L.getD 0 ∅ = c.top c.r) :
    ∀ t < L.length, (Even t → L.getD t ∅ ∈ c.O) ∧ (Odd t → L.getD t ∅ ∈ c.I) := by
  intro t
  induction t with
  | zero => intro _; rw [h0]; exact ⟨fun _ => hT.root, fun h' => absurd h' (by decide)⟩
  | succ t ih =>
    intro ht
    obtain ⟨hp, hR⟩ := hL.2 t ht
    have hY := hL.1 _ (getD_mem ht)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    refine ⟨fun he => ?_, fun ho => ?_⟩
    · have hto : Odd t := by rcases he with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
      rcases hY with hY | hY
      · exact hY
      · have := (hT.inner _ hY).1
        rw [← Conc.parent, ← hp] at this
        exact absurd (ih2 hto) (h.inv.OI _ this)
    · have hte : Even t := by rcases ho with ⟨a, ha⟩; exact ⟨a, by omega⟩
      rcases hY with hY | hY
      · have := (hT.outer _ hY hR).1
        rw [← Conc.parent, ← hp] at this
        exact absurd this (h.inv.OI _ (ih1 hte))
      · exact hY

omit [DecidableEq V] [Fintype V] in
/-- Two chains from the root agree up to any common node, which sits at the same position. -/
theorem eq_of_getD_eq (hL : PChain c L) (hL' : PChain c L') (h0 : L.getD 0 ∅ = c.top c.r)
    (h0' : L'.getD 0 ∅ = c.top c.r) :
    ∀ a < L.length, ∀ b < L'.length, L.getD a ∅ = L'.getD b ∅ →
      a = b ∧ ∀ s ≤ a, L.getD s ∅ = L'.getD s ∅ := by
  intro a
  induction a with
  | zero =>
    intro _ b hb heq
    rcases b with _ | b
    · exact ⟨rfl, fun s hs => by rw [Nat.le_zero.mp hs]; exact heq⟩
    · exact absurd (heq.symm.trans h0) (hL'.2 b hb).2
  | succ a ih =>
    intro ha b hb heq
    obtain ⟨hpa, hRa⟩ := hL.2 a ha
    rcases b with _ | b
    · exact absurd (heq.trans h0') hRa
    · obtain ⟨hpb, -⟩ := hL'.2 b hb
      have := ih (by omega) b (by omega) (by rw [hpa, hpb, heq])
      refine ⟨by omega, fun s hs => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hs) with hs | hs
      · exact this.2 s (by omega)
      · rw [hs, heq, this.1]

end PChain

/-- **The ancestors of a tree node** (Subroutine 17.5): with fuel at least `|V|`, the list
`chainL` runs from the root to the node, along parent edges. -/
theorem chain_spec (h : Rel E w c) (hT : TreeOK E w c rk) {f : ℕ}
    (hf : Fintype.card V ≤ f) {X : Finset V} (hX : X ∈ c.O ∨ X ∈ c.I) :
    PChain c (c.chainL f X) ∧ 0 < (c.chainL f X).length ∧
      (c.chainL f X).getD ((c.chainL f X).length - 1) ∅ = X ∧
      (c.chainL f X).getD 0 ∅ = c.top c.r := by
  obtain ⟨h1, h2, h3, h4⟩ := chainL_spec hT f X hX
  refine ⟨h1, h2, h3, h4.resolve_right fun h' => ?_⟩
  have := h1.length_le h.inv hT
  omega

/-- The parent edges along a chain from the root form an alternating walk of Algorithm 17.6. -/
def chainWalk (h : Rel E w c) (hT : TreeOK E w c rk) (L : List (Finset V)) (hL : PChain c L)
    (hlen : 0 < L.length) (h0 : L.getD 0 ∅ = c.top c.r) : Walk E w c.abs (L.length - 1) where
  node := Conc.nodeFn L
  src := c.srcFn L
  tgt := c.tgtFn L
  root := by
    change c.r ∈ L.getD 0 ∅
    rw [h0]; exact h.mem_top c.r
  lab i hi := hL.lab h hT h0 i (by omega)
  src_mem i hi := by
    change (c.par (L.getD (i + 1) ∅)).1 ∈ L.getD i ∅
    rw [(hL.2 i (by omega)).1]; exact h.mem_top _
  tgt_mem i hi := hT.mem _ (hL.1 _ (getD_mem (by omega))) (hL.2 i (by omega)).2
  edge_mem i hi := hT.edge _ (hL.1 _ (getD_mem (by omega))) (hL.2 i (by omega)).2
  tight i hi := by
    obtain ⟨hp, hR⟩ := hL.2 i (by omega)
    have hY := hL.1 _ (getD_mem (show i + 1 < L.length by omega))
    have hS : L.getD (i + 1) ∅ ∈ c.S := by
      rcases hY with hY | hY
      · exact h.inv.O_sub hY
      · exact h.inv.I_sub hY
    have hne : c.top (c.srcFn L i) ≠ c.top (c.tgtFn L i) := by
      change c.parent (L.getD (i + 1) ∅) ≠ c.top (c.par (L.getD (i + 1) ∅)).2
      rw [← hp, h.top_eq hS (hT.mem _ hY hR)]
      intro heq
      have := hL.inj hT (show i < L.length by omega) (show i + 1 < L.length by omega) heq
      omega
    rw [h.tight_iff hne, Conc.slk]
    have := hT.tight _ hY hR
    change c.x (c.par (L.getD (i + 1) ∅)).1 + c.x (c.par (L.getD (i + 1) ∅)).2 -
      w s((c.par (L.getD (i + 1) ∅)).1, (c.par (L.getD (i + 1) ∅)).2) = 0
    rw [this, sub_self]
  alt i hi := by
    obtain ⟨-, hR⟩ := hL.2 i (by omega)
    have hlab := hL.lab h hT h0 (i + 1) (by omega)
    change s((c.par (L.getD (i + 1) ∅)).1, (c.par (L.getD (i + 1) ∅)).2) ∈ c.abs.M ↔ Odd i
    rw [h.mk_mem_M]
    rcases Nat.even_or_odd i with he | ho
    · have hI := hlab.2 he.add_one
      have := (hT.inner _ hI).2
      refine ⟨fun h' => absurd (h.mate_symm _ _ h') this, fun h' => ?_⟩
      exact absurd he (Nat.not_even_iff_odd.mpr h')
    · have hO := hlab.1 ho.add_one
      have := (hT.outer _ hO hR).2
      exact ⟨fun _ => ho, fun _ => h.mate_symm _ _ this⟩

theorem chainWalk_simple (h : Rel E w c) (hT : TreeOK E w c rk) (L : List (Finset V))
    (hL : PChain c L) (hlen : 0 < L.length) (h0 : L.getD 0 ∅ = c.top c.r) :
    (chainWalk h hT L hL hlen h0).Simple := fun i hi j hj heq =>
  hL.inj hT (show i < L.length by omega) (show j < L.length by omega) heq

end Tree

/-! ### Chains with their operation count -/

section Costed

open Costed

namespace Conc

variable (c : Conc V)

/-- `parent`: a read of the parent edge and of the stack array. -/
def parentC (X : Finset V) : Costed (Finset V) := do
  let p ← op (c.par X)
  op (c.top p.1)

/-- `ancL`: at each node a read of the root's node, a comparison of nodes and `parentC`. -/
def ancLC : ℕ → Finset V → Costed (List (Finset V))
  | 0, X => op [X]
  | f + 1, X => do
    let tr ← op (c.top c.r)
    let e ← op (decide (X = tr))
    if e then op [X] else do
      let P ← c.parentC X
      let L ← ancLC f P
      op (X :: L)

theorem ancLC_val : ∀ f X, (c.ancLC f X).val = c.ancL f X
  | 0, _ => rfl
  | f + 1, X => by
    by_cases h : X = c.top c.r
    · simp [ancLC, ancL, h]
    · simp [ancLC, ancL, h, parentC, parent, ancLC_val f (c.top (c.par X).1)]

theorem ancLC_cost_le : ∀ f X, (c.ancLC f X).cost ≤ 5 * f + 1
  | 0, _ => by simp [ancLC]
  | f + 1, X => by
    have ih := ancLC_cost_le f (c.top (c.par X).1)
    by_cases h : X = c.top c.r
    · simp only [ancLC, bind_cost, op_cost, op_val, h, decide_true, ↓reduceIte]
      omega
    · simp only [ancLC, bind_cost, op_cost, bind_val, op_val, h, decide_false,
        Bool.false_eq_true, ↓reduceIte, parentC]
      omega

theorem length_ancL_le : ∀ f X, (c.ancL f X).length ≤ f + 1
  | 0, _ => by simp [ancL]
  | f + 1, X => by
    unfold ancL
    split_ifs
    · simp
    · have := length_ancL_le f (c.parent X)
      simp only [List.length_cons]
      omega

/-- `chainL`: `ancLC`, then a reversal in one pass. -/
def chainLC (f : ℕ) (X : Finset V) : Costed (List (Finset V)) := do
  let L ← c.ancLC f X
  foldlC (fun acc A => op (A :: acc)) L []

theorem chainLC_val (f : ℕ) (X : Finset V) : (c.chainLC f X).val = c.chainL f X := by
  simp [chainLC, chainL, ancLC_val]

theorem chainLC_cost_le (f : ℕ) (X : Finset V) : (c.chainLC f X).cost ≤ 7 * f + 3 := by
  have h1 := c.ancLC_cost_le f X
  have h2 := c.length_ancL_le f X
  have h3 := foldlC_cost_le (fun (acc : List (Finset V)) A => op (A :: acc))
    (l := c.ancL f X) (k := 1) (fun _ _ _ => le_refl 1) []
  simp only [chainLC, bind_cost, ancLC_val]
  omega

theorem length_chainL_le (f : ℕ) (X : Finset V) : (c.chainL f X).length ≤ f + 1 := by
  rw [chainL, List.length_reverse]; exact c.length_ancL_le f X

/-- The nodes of a list of nodes as an array, filled in one pass over the list. -/
def nodeArrC (L : List (Finset V)) : Costed (ℕ → Finset V) := ofListC L ∅

omit [DecidableEq V] in
theorem nodeArrC_val (L : List (Finset V)) : (nodeArrC L).val = nodeFn L := rfl

omit [DecidableEq V] in
theorem nodeArrC_cost (L : List (Finset V)) : (nodeArrC L).cost = L.length := rfl

/-- The ends in the parent of the parent edges along a list of nodes, as an array: the list after
its first node in one pass, then a read of the parent edge at each position. -/
def srcArrC (L : List (Finset V)) : Costed (ℕ → V) := do
  let g ← ofListC L.tail ∅
  tab (List.range L.length) fun t => do
    let p ← op (c.par (g t))
    pure p.1

/-- The ends in the node of the parent edges along a list of nodes, as an array. -/
def tgtArrC (L : List (Finset V)) : Costed (ℕ → V) := do
  let g ← ofListC L.tail ∅
  tab (List.range L.length) fun t => do
    let p ← op (c.par (g t))
    pure p.2

omit [DecidableEq V] in
theorem srcArrC_val (L : List (Finset V)) : (c.srcArrC L).val = c.srcFn L := by
  funext t
  simp [srcArrC, srcFn]

omit [DecidableEq V] in
theorem tgtArrC_val (L : List (Finset V)) : (c.tgtArrC L).val = c.tgtFn L := by
  funext t
  simp [tgtArrC, tgtFn]

omit [DecidableEq V] in
theorem srcArrC_cost_le (L : List (Finset V)) : (c.srcArrC L).cost ≤ 3 * L.length := by
  have := tab_cost_le (List.range L.length) (fun t => (do
    let p ← op (c.par (L.tail.getD t ∅))
    pure p.1 : Costed V)) (k := 1) fun _ _ => by simp
  simp only [srcArrC, bind_cost, ofListC_cost, ofListC_val, List.length_range,
    List.length_tail] at this ⊢
  omega

omit [DecidableEq V] in
theorem tgtArrC_cost_le (L : List (Finset V)) : (c.tgtArrC L).cost ≤ 3 * L.length := by
  have := tab_cost_le (List.range L.length) (fun t => (do
    let p ← op (c.par (L.tail.getD t ∅))
    pure p.2 : Costed V)) (k := 1) fun _ _ => by simp
  simp only [tgtArrC, bind_cost, ofListC_cost, ofListC_val, List.length_range,
    List.length_tail] at this ⊢
  omega

end Conc

/-- `cpl`: one comparison of nodes for each position of the common prefix and the next. -/
def cplC : List (Finset V) → List (Finset V) → Costed ℕ
  | A :: l, B :: l' => do
    let e ← op (decide (A = B))
    if e then do
      let k ← cplC l l'
      op (k + 1)
    else op 0
  | _, _ => op 0

theorem cplC_val : ∀ L L' : List (Finset V), (cplC L L').val = cpl L L'
  | A :: l, B :: l' => by
    by_cases h : A = B
    · simp [cplC, cpl, h, cplC_val l l']
    · simp [cplC, cpl, h]
  | [], _ => rfl
  | _ :: _, [] => rfl

theorem cplC_cost_le : ∀ L L' : List (Finset V), (cplC L L').cost ≤ 2 * L.length + 1
  | A :: l, B :: l' => by
    have ih := cplC_cost_le l l'
    by_cases h : A = B
    · simp only [cplC, bind_cost, op_cost, op_val, h, decide_true, ↓reduceIte,
        List.length_cons]
      omega
    · simp only [cplC, bind_cost, op_cost, op_val, h, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  | [], _ => by simp [cplC]
  | _ :: _, [] => by simp [cplC]

end Costed

end Impl

end Blossom

end Edmonds
