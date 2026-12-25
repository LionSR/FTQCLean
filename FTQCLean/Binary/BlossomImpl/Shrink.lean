/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Chain
import FTQCLean.Binary.BlossomImpl.Outer

/-!
# Edmonds' algorithm with explicit data structures: collapsing a blossom

Subroutine 17.5, case 3, and Subroutine 17.2 of Gottesman's Algorithm 17.6 (*Surviving as a
Quantum Computer in a Classical World*, 2026 draft, §17.2.2): a tight edge `ab` between two
different outer nodes closes, with the paths of parent edges from both nodes to their nearest
common ancestor, an odd cycle, which is collapsed into a new outer node.

`Edmonds.Blossom.Impl.shrink` finds the cycle from the two ancestor lists
(`Edmonds.Blossom.Impl.shrinkCyc`), pushes the new blossom on the stacks of its vertices, and
updates the slack arrays: the row of the new node at an old outer vertex merges the rows of the
outer nodes of the cycle. `Edmonds.Blossom.Impl.shrink_spec` proves that this is the step
`Edmonds.Blossom.Step.shrink`, keeps the invariants, and makes the vertices of the inner nodes of
the cycle outer, at least `(n_c - 1) / 2` of them for a cycle of length `n_c`.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- The odd cycle closed by the edge `ab` between the outer nodes of `a` and `b`: the ancestors
of both, from their nearest common ancestor on. -/
def shrinkCyc (c : Conc V) (f : ℕ) (a b : V) : Cyc V :=
  cycOf (Conc.nodeFn (c.chainL f (c.top a))) (Conc.nodeFn (c.chainL f (c.top b)))
    (c.srcFn (c.chainL f (c.top a))) (c.tgtFn (c.chainL f (c.top a)))
    (c.srcFn (c.chainL f (c.top b))) (c.tgtFn (c.chainL f (c.top b)))
    ((c.chainL f (c.top a)).length - 1) ((c.chainL f (c.top b)).length - 1) a b
    (cpl (c.chainL f (c.top a)) (c.chainL f (c.top b)) - 1)
    ((c.chainL f (c.top a)).length - 1 + 1 + ((c.chainL f (c.top b)).length - 1) -
      (cpl (c.chainL f (c.top a)) (c.chainL f (c.top b)) - 1))

/-- The tree after collapsing the cycle `cy`, before the slack arrays are updated: the new
blossom is pushed on the stack of each of its vertices and takes the parent edge of `C 0`. -/
def shrinkBase (c : Conc V) (cy : Cyc V) : Conc V :=
  { c with
    Ω := insert (cycSet cy) c.Ω
    z := Function.update c.z (cycSet cy) 0
    cyc := Function.update c.cyc (cycSet cy) cy
    S := insert (cycSet cy) (c.S \ cycNodes cy)
    O := insert (cycSet cy) (c.O \ cycNodes cy)
    I := c.I \ cycNodes cy
    stk := fun v => if c.top v ∈ cycNodes cy then cycSet cy :: c.stk v else c.stk v
    par := Function.update c.par (cycSet cy) (c.par (cy.C 0)) }

/-- The new outer vertices: those of the inner nodes of the cycle. -/
def shrinkU (c : Conc V) (cy : Cyc V) : List V :=
  vs.filter fun v => c.top v ∈ cycNodes cy ∧ c.top v ∈ c.I

/-- The row of the new blossom at an old outer vertex `v`: the best of the rows of the outer
nodes of the cycle. -/
def shrinkMerge (c : Conc V) (cy : Cyc V) (v : V) (X : Finset V) : Option V :=
  if X = cycSet cy then
    foldOpt (List.range cy.n) (fun k => cy.C k ∈ c.O) (fun k => c.row (cy.C k) v) (fun _ a => a)
      (fun a => c.slk w a v) none
  else none

/-- Collapsing the blossom closed by the tight edge `ab` (Subroutines 17.5, case 3, and 17.2). -/
def shrink (c : Conc V) (a b : V) : Conc V :=
  addOuter E w c (shrinkBase c (shrinkCyc c vs.length a b)) vs
    (shrinkU vs c (shrinkCyc c vs.length a b)) (shrinkMerge w c (shrinkCyc c vs.length a b))

section Spec

variable [Fintype V] {E w vs}

omit [Fintype V] in
theorem shrinkBase_top (c : Conc V) (cy : Cyc V) (v : V) :
    (shrinkBase c cy).top v = if c.top v ∈ cycNodes cy then cycSet cy else c.top v := by
  change (if c.top v ∈ cycNodes cy then cycSet cy :: c.stk v else c.stk v).headD {v} = _
  split_ifs <;> rfl

/-- A blossom containing a vertex lies inside its surface node. -/
theorem StackOK.sub_top {c : Conc V} (hs : StackOK c) (hinv : Inv E w c.abs) {B : Finset V}
    (hB : B ∈ c.Ω) {v : V} (hv : v ∈ B) : B ⊆ c.top v := by
  obtain ⟨Z, hZ, hBZ⟩ := hinv.inS B hB
  rw [hs.top_eq hinv hZ (hBZ hv)]
  exact hBZ

omit [Fintype V] in
/-- The odd cycles of a state have at least `(n - 1) / 2` inner nodes. -/
theorem _root_.Edmonds.Blossom.ShrinkData.card_inner {σ : State V} (hinv : Inv E w σ) {cy : Cyc V}
    (hd : ShrinkData E w σ cy) :
    (cy.n - 1) / 2 ≤ ((range cy.n).filter fun k => cy.C k ∈ σ.I).card := by
  classical
  have hn := hd.three
  have key : ∀ t < (cy.n - 1) / 2, cy.C (2 * t + 1) ∈ σ.O → cy.C (2 * t + 2) ∈ σ.I := by
    intro t ht hO
    have hk : 2 * t + 1 < cy.n := by omega
    have hnxt : nxt cy.n (2 * t + 1) = 2 * t + 2 := by rw [nxt_eq hk]; split_ifs <;> omega
    have hM : cy.edge (2 * t + 1) ∈ σ.M := (hd.alt _ hk).mpr ⟨t, rfl⟩
    have hb := hd.b_mem _ hk
    rw [hnxt] at hb
    have hne : cy.C (2 * t + 1) ≠ cy.C (2 * t + 2) := fun h =>
      absurd (hd.inj _ hk _ (by omega) h) (by omega)
    exact (hinv.medge _ hM _ (hd.C_S hinv hk) _ (hd.C_S hinv (by omega)) _
      (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _) (hd.a_mem _ hk) hb hne).1 hO
  refine le_trans ?_ (card_le_card_of_injOn (s := range ((cy.n - 1) / 2))
    (fun t => if cy.C (2 * t + 1) ∈ σ.I then 2 * t + 1 else 2 * t + 2) (fun t ht => ?_)
    fun t ht t' ht' h => ?_)
  · simp
  · simp only [coe_range, Set.mem_Iio] at ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    split_ifs with h
    · exact ⟨by omega, h⟩
    · refine ⟨by omega, key t ht ?_⟩
      rcases hd.lab _ (show 2 * t + 1 < cy.n by omega) with h' | h'
      · exact h'
      · exact absurd h' h
  · simp only at h
    split_ifs at h <;> omega

/-- The surface nodes of the vertices of a cycle of a state are its sub-nodes. -/
theorem _root_.Edmonds.Blossom.ShrinkData.top_mem_cycNodes {c : Conc V} (hR : Rel E w c)
    {cy : Cyc V} (hd : ShrinkData E w c.abs cy) (v : V) :
    c.top v ∈ cycNodes cy ↔ v ∈ cycSet cy := by
  constructor
  · intro h
    obtain ⟨k, hk, hkv⟩ := mem_cycNodes.mp h
    exact mem_cycSet.mpr ⟨k, hk, hkv ▸ hR.mem_top v⟩
  · intro h
    obtain ⟨k, hk, hvk⟩ := mem_cycSet.mp h
    exact mem_cycNodes.mpr ⟨k, hk, (hR.top_eq (hd.C_S hR.inv hk) hvk).symm⟩

theorem _root_.Edmonds.Blossom.ShrinkData.top_ne {c : Conc V} (hR : Rel E w c) {cy : Cyc V}
    (hd : ShrinkData E w c.abs cy) (v : V) : c.top v ≠ cycSet cy := fun h =>
  hd.notMem_S hR.inv (h ▸ hR.top_mem_S v)

theorem _root_.Edmonds.Blossom.ShrinkData.lab_of_mem {c : Conc V} {cy : Cyc V}
    (hd : ShrinkData E w c.abs cy)
    {X : Finset V} (hX : X ∈ cycNodes cy) : X ∈ c.O ∨ X ∈ c.I := by
  obtain ⟨k, hk, rfl⟩ := mem_cycNodes.mp hX
  exact hd.lab k hk

set_option linter.longDeclaration false in
/-- The odd cycle closed by a tight edge `ab` between two outer nodes, found by the slack array
of the node of `a`, is the cycle of a collapse step, and its first node has the least rank. -/
theorem shrink_cycle (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {rk : Finset V → ℕ}
    (hT : TreeOK E w c rk) {a b : V} (hX : c.top a ∈ c.O)
    (hb3 : c.best3 (c.top a) = some (a, b)) (hsl : c.slk w a b = 0) :
    ShrinkData E w c.abs (shrinkCyc c vs.length a b) ∧
      Step E w c.abs (shrunk c.abs (shrinkCyc c vs.length a b)) ∧
      ∀ t < (shrinkCyc c vs.length a b).n,
        rk ((shrinkCyc c vs.length a b).C 0) ≤ rk ((shrinkCyc c vs.length a b).C t) := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  have hS := hR.slack hO
  obtain ⟨hab, -, hbO, hbX⟩ := (hS.best3 _ hX).mem hb3
  have hv := hR.valid hr hxr
  have hf : Fintype.card V ≤ vs.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_card fun v _ => List.mem_toFinset.mpr (hvs v)
  set f := vs.length with hfdef
  set LX := c.chainL f (c.top a) with hLXdef
  set LY := c.chainL f (c.top b) with hLYdef
  obtain ⟨hLX, hLX0, hLXl, hLXr⟩ := chain_spec hR hT hf (Or.inl hX)
  obtain ⟨hLY, hLY0, hLYl, hLYr⟩ := chain_spec hR hT hf (Or.inl hbO)
  rw [← hLXdef] at hLX hLX0 hLXl hLXr
  rw [← hLYdef] at hLY hLY0 hLYl hLYr
  set p1 := LX.length - 1 with hp1def
  set p2 := LY.length - 1 with hp2def
  set Wu := chainWalk hR hT LX hLX hLX0 hLXr
  set Wv := chainWalk hR hT LY hLY hLY0 hLYr
  have hWu : Wu.node p1 = c.top a := hLXl
  have hWv : Wv.node p2 = c.top b := hLYl
  have hp1 : Even p1 := by
    by_contra h
    exact hR.inv.OI _ hX (hWu ▸ (Wu.lab p1 le_rfl).2 (Nat.not_even_iff_odd.mp h))
  have hp2 : Even p2 := by
    by_contra h
    exact hR.inv.OI _ hbO (hWv ▸ (Wv.lab p2 le_rfl).2 (Nat.not_even_iff_odd.mp h))
  obtain ⟨hc1, hc2, hc3, hc4⟩ := cpl_spec LX LY
  set ℓ := cpl LX LY with hℓdef
  have hℓ : 1 ≤ ℓ := by
    by_contra h
    have h0 : ℓ = 0 := by omega
    exact hc4 (by omega) (by omega) (by rw [h0, hLXr, hLYr])
  set i := ℓ - 1 with hidef
  set j := p1 + 1 + p2 - i with hjdef
  have hip1 : i ≤ p1 := by omega
  have hip2 : i ≤ p2 := by omega
  have hglue : ∀ t, glue Wu.node Wv.node p1 p2 t =
      if t ≤ p1 then LX.getD t ∅ else LY.getD (p1 + 1 + p2 - t) ∅ := fun t => rfl
  have hgij : glue Wu.node Wv.node p1 p2 i = glue Wu.node Wv.node p1 p2 j := by
    rw [hglue, hglue, ite_eq_left hip1, ite_eq_right (by omega), show p1 + 1 + p2 - j = i by omega]
    exact hc3 i (by omega)
  have noRep : ∀ {i1 i2}, i1 < i2 → i2 < j →
      glue Wu.node Wv.node p1 p2 i1 ≠ glue Wu.node Wv.node p1 p2 i2 := by
    intro i1 i2 h12 h2j heq
    rw [hglue, hglue] at heq
    split_ifs at heq with g1 g2 g2
    · exact absurd (hLX.inj hT (by omega) (by omega) heq) (by omega)
    · obtain ⟨h1, h2⟩ := hLX.eq_of_getD_eq hLY hLXr hLYr i1 (by omega) _ (by omega) heq
      exact hc4 (by omega) (by omega) (h2 ℓ (by omega))
    · omega
    · exact absurd (hLY.inj hT (by omega) (by omega) heq) (by omega)
  have key := shrink_of_walks hR.inv hv hE Wu Wv (chainWalk_simple hR hT LX hLX hLX0 hLXr)
    (chainWalk_simple hR hT LY hLY hLY0 hLYr) hp1 hp2 hab (hWu ▸ hR.mem_top a)
    (hWv ▸ hR.mem_top b) (by rw [hWu, hWv]; exact Ne.symm hbX)
    ((hR.tight_iff (Ne.symm hbX)).mpr hsl) (show i < j by omega) (show j ≤ p1 + 1 + p2 by omega)
    hgij noRep
  set cy := shrinkCyc c vs.length a b with hcydef
  have hcy : cycOf Wu.node Wv.node Wu.src Wu.tgt Wv.src Wv.tgt p1 p2 a b i j = cy := rfl
  rw [hcy] at key
  obtain ⟨-, hd, hstep⟩ := key
  refine ⟨hd, hstep, fun t ht => ?_⟩
  have hn : cy.n = j - i := rfl
  change rk (glue Wu.node Wv.node p1 p2 (i + 0)) ≤ rk (glue Wu.node Wv.node p1 p2 (i + t))
  rw [hglue, hglue, add_zero, ite_eq_left hip1]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    · exact (hLX.rank_lt hT (by omega) (by omega)).le
  · rw [hc3 i (by omega)]
    exact (hLY.rank_lt hT (by omega) (by omega)).le

/-- An outer node outside a cycle of a state whose parent is a node of the cycle has an outer
parent. -/
theorem shrink_child (hE : Loopless E) {c : Conc V} (hR : Rel E w c) {rk : Finset V → ℕ}
    (hT : TreeOK E w c rk) {cy : Cyc V} (hd : ShrinkData E w c.abs cy) {W : Finset V}
    (hW : W ∈ c.O) (hWr : W ≠ c.top c.r) (hWN : W ∉ cycNodes cy)
    (hpN : c.parent W ∈ cycNodes cy) : c.parent W ∉ c.I := by
  intro hpI
  obtain ⟨k, hk, hkp⟩ := mem_cycNodes.mp hpN
  have hk0 : k ≠ 0 := fun h => hR.inv.OI _ hd.zero (h ▸ hkp ▸ hpI)
  have hWS := hR.inv.O_sub hW
  have hkS := hd.C_S hR.inv hk
  have hme := (hT.outer W hW hWr).2
  have heM : s((c.par W).1, (c.par W).2) ∈ c.abs.M := by
    rw [Sym2.eq_swap]; exact hR.mk_mem_M.mpr hme
  have hpar1 : (c.par W).1 ∈ cy.C k := by rw [hkp]; exact hR.mem_top _
  have hpar2 : (c.par W).2 ∈ W := hT.mem W (Or.inl hW) hWr
  have hWk : W ≠ cy.C k := fun h => hWN (h ▸ mem_cycNodes.mpr ⟨k, hk, rfl⟩)
  have heX : ¬ (s((c.par W).1, (c.par W).2)).toFinset ⊆ cy.C k :=
    hR.inv.not_sub hkS hWS (Ne.symm hWk) (Sym2.mem_mk_right _ _) hpar2
  -- the matched cycle edge at `C k`
  obtain ⟨p, q, l, hl, hfM, hpC, hqC, hlk⟩ : ∃ p q l, l < cy.n ∧ s(p, q) ∈ c.abs.M ∧
      p ∈ cy.C k ∧ q ∈ cy.C l ∧ l ≠ k := by
    rcases Nat.even_or_odd k with hke | hko
    · have hk1 : k - 1 < cy.n := by omega
      have hko' : Odd (k - 1) := by rcases hke with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hnxt : nxt cy.n (k - 1) = k := by rw [nxt_eq hk1]; split_ifs <;> omega
      refine ⟨cy.b (k - 1), cy.a (k - 1), k - 1, hk1, ?_, ?_, hd.a_mem _ hk1, by omega⟩
      · rw [Sym2.eq_swap]; exact (hd.alt _ hk1).mpr hko'
      · have := hd.b_mem _ hk1; rwa [hnxt] at this
    · have hnxt := nxt_lt (n := cy.n) (i := k) hd.n_pos
      refine ⟨cy.a k, cy.b k, nxt cy.n k, hnxt, (hd.alt _ hk).mpr hko, hd.a_mem _ hk,
        hd.b_mem _ hk, nxt_ne_self (by have := hd.three; omega) hk⟩
  have hlS := hd.C_S hR.inv hl
  have hlk' : cy.C l ≠ cy.C k := fun h => hlk (hd.inj _ hl _ hk h)
  have hfX : ¬ (s(p, q)).toFinset ⊆ cy.C k :=
    hR.inv.not_sub hkS hlS (Ne.symm hlk') (Sym2.mem_mk_right _ _) hqC
  have heq := hR.inv.ext_unique hE hkS heM hfM (Sym2.mem_mk_left _ _) hpar1 heX
    (Sym2.mem_mk_left _ _) hpC hfX
  have h2 : (c.par W).2 ∈ s(p, q) := heq ▸ Sym2.mem_mk_right _ _
  rcases Sym2.mem_iff.mp h2 with h | h
  · exact hWk (hR.inv.node_eq hWS hkS hpar2 (h ▸ hpC))
  · exact hWN (mem_cycNodes.mpr ⟨l, hl, hR.inv.node_eq hlS hWS (h ▸ hqC) hpar2⟩)

/-- The stacks after collapsing a cycle of a state. -/
theorem shrink_stack {c : Conc V} (hR : Rel E w c) {cy : Cyc V} (hd : ShrinkData E w c.abs cy)
    (U : List V) (f : V → Finset V → Option V) :
    StackOK (addOuter E w c (shrinkBase c cy) vs U f) := by
  set B := cycSet cy
  set N := cycNodes cy
  have hmemN := hd.top_mem_cycNodes hR
  have hBtop := hd.top_ne hR
  refine ⟨fun v B' => ?_, fun v => ?_⟩
  · change B' ∈ (if c.top v ∈ N then B :: c.stk v else c.stk v) ↔ B' ∈ insert B c.Ω ∧ v ∈ B'
    rw [mem_insert]
    split_ifs with hv
    · rw [List.mem_cons, hR.stack.mem]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, (hmemN v).mp hv⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · rw [hR.stack.mem]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd ((hmemN v).mpr h2) hv
        · exact ⟨h1, h2⟩
  · change (if c.top v ∈ N then B :: c.stk v else c.stk v).Pairwise fun A B => B ⊂ A
    split_ifs with hv
    · refine List.pairwise_cons.mpr ⟨fun B' hB' => ?_, hR.stack.chain v⟩
      obtain ⟨h1, h2⟩ := (hR.stack.mem v B').mp hB'
      obtain ⟨k, hk, hkv⟩ := mem_cycNodes.mp hv
      refine ssubset_of_subset_of_ne ((hR.stack.sub_top hR.inv h1 h2).trans ?_) ?_
      · rw [← hkv]; exact hd.C_sub hk
      · intro h
        have : B ⊆ c.top v := h ▸ hR.stack.sub_top hR.inv h1 h2
        exact hBtop v (le_antisymm (hkv ▸ hd.C_sub hk) this)
    · exact hR.stack.chain v

/-- The ranks of the tree after collapsing a cycle: the new blossom takes the rank of its first
node. -/
def shrinkRank (rk : Finset V → ℕ) (cy : Cyc V) (W : Finset V) : ℕ :=
  if W = cycSet cy then rk (cy.C 0) else rk W

omit [Fintype V] in
theorem shrinkRank_self (rk : Finset V → ℕ) (cy : Cyc V) :
    shrinkRank rk cy (cycSet cy) = rk (cy.C 0) := ite_eq_left rfl

omit [Fintype V] in
theorem shrinkRank_of_ne (rk : Finset V → ℕ) (cy : Cyc V) {W : Finset V} (h : W ≠ cycSet cy) :
    shrinkRank rk cy W = rk W := ite_eq_right h

set_option linter.longDeclaration false in
/-- The tree after collapsing a cycle of a state. -/
theorem shrink_tree (hE : Loopless E) {c : Conc V} (hR : Rel E w c) {rk : Finset V → ℕ}
    (hT : TreeOK E w c rk) {cy : Cyc V} (hd : ShrinkData E w c.abs cy)
    (hrkC : ∀ t < cy.n, rk (cy.C 0) ≤ rk (cy.C t)) (U : List V) (f : V → Finset V → Option V) :
    TreeOK E w (addOuter E w c (shrinkBase c cy) vs U f) (shrinkRank rk cy) := by
  set c' := addOuter E w c (shrinkBase c cy) vs U f
  set B := cycSet cy with hBdef
  set N := cycNodes cy with hNdef
  have hBS : B ∉ c.S := hd.notMem_S hR.inv
  have hBtop := hd.top_ne hR
  have hC0N : cy.C 0 ∈ N := mem_cycNodes.mpr ⟨0, hd.n_pos, rfl⟩
  have hC0lab : cy.C 0 ∈ c.O ∨ cy.C 0 ∈ c.I := Or.inl hd.zero
  have htop' : ∀ v, c'.top v = if c.top v ∈ N then B else c.top v := shrinkBase_top c cy
  have hrk_lt : ∀ W, W ∈ c.O ∨ W ∈ c.I → W ≠ c.top c.r → c.parent W ∈ N →
      rk (cy.C 0) < rk W := by
    intro W hW hWr hpN
    obtain ⟨k, hk, hkp⟩ := mem_cycNodes.mp hpN
    exact (hrkC k hk).trans_lt (hkp ▸ hT.rank W hW hWr)
  have hparB : c'.par B = c.par (cy.C 0) := by
    change Function.update c.par B (c.par (cy.C 0)) B = _
    exact Function.update_self _ _ _
  have hparW : ∀ W, W ≠ B → c'.par W = c.par W := by
    intro W h
    change Function.update c.par B (c.par (cy.C 0)) W = _
    exact Function.update_of_ne h _ _
  have hO' : c'.O = insert B (c.O \ N) := rfl
  have hI' : c'.I = c.I \ N := rfl
  have hlab' : ∀ W, (W ∈ c'.O ∨ W ∈ c'.I) ↔ W = B ∨ ((W ∈ c.O ∨ W ∈ c.I) ∧ W ∉ N) := by
    intro W; rw [hO', hI']; simp only [mem_insert, mem_sdiff]; tauto
  have hroot' : c'.top c'.r = if c.top c.r ∈ N then B else c.top c.r := htop' c.r
  have hB_case : B ≠ c'.top c'.r → cy.C 0 ≠ c.top c.r := by
    intro h h0
    rw [hroot', ite_eq_left (h0 ▸ hC0N)] at h
    exact h rfl
  have hpC0 : ∀ _ : cy.C 0 ≠ c.top c.r, c.top (c.par (cy.C 0)).1 ∉ N := by
    intro h0 hpN
    obtain ⟨k, hk, hkp⟩ := mem_cycNodes.mp hpN
    have h1 := hT.rank _ hC0lab h0
    have h2 := hrkC k hk
    rw [hkp] at h2
    exact absurd (h1.trans_le h2) (lt_irrefl _)
  have hold : ∀ W, W ≠ B → W ∉ N → (W ∈ c.O ∨ W ∈ c.I) →
      W ≠ c'.top c'.r → W ≠ c.top c.r := by
    intro W hWB hWN _ hW h
    rw [hroot'] at hW
    split_ifs at hW with hrN
    · exact hWN (h ▸ hrN)
    · exact hW h
  have hlabS : ∀ W, W ∈ c.O ∨ W ∈ c.I → W ≠ B := fun W hW h =>
    hBS (h ▸ hW.elim (fun h' => hR.inv.O_sub h') fun h' => hR.inv.I_sub h')
  refine ⟨?_, fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_,
    fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW => ?_⟩
  · rw [hroot', hO']
    split_ifs with h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hT.root, h⟩)
  · rcases (hlab' W).mp hW with rfl | ⟨hWl, hWN⟩
    · rw [hparB]
      exact hd.C_sub hd.n_pos (hT.mem _ hC0lab (hB_case hWr))
    · rw [hparW W (hlabS W hWl)]
      exact hT.mem W hWl (hold W (hlabS W hWl) hWN hWl hWr)
  · rw [hlab', htop']
    rcases (hlab' W).mp hW with rfl | ⟨hWl, hWN⟩
    · rw [hparB, ite_eq_right (hpC0 (hB_case hWr))]
      exact Or.inr ⟨hT.lab _ hC0lab (hB_case hWr), hpC0 (hB_case hWr)⟩
    · rw [hparW W (hlabS W hWl)]
      split_ifs with hpN
      · exact Or.inl rfl
      · exact Or.inr ⟨hT.lab W hWl (hold W (hlabS W hWl) hWN hWl hWr), hpN⟩
  · rw [htop']
    rcases (hlab' W).mp hW with rfl | ⟨hWl, hWN⟩
    · have h0 := hB_case hWr
      rw [hparB, ite_eq_right (hpC0 h0), shrinkRank_self, shrinkRank_of_ne _ _ (hBtop _)]
      exact hT.rank _ hC0lab h0
    · have hWB := hlabS W hWl
      have hWr' := hold W hWB hWN hWl hWr
      rw [hparW W hWB, shrinkRank_of_ne _ _ hWB]
      split_ifs with hpN
      · rw [shrinkRank_self]; exact hrk_lt W hWl hWr' hpN
      · rw [shrinkRank_of_ne _ _ (hBtop _)]; exact hT.rank W hWl hWr'
  · rcases (hlab' W).mp hW with rfl | ⟨hWl, hWN⟩
    · rw [hparB]; exact hT.edge _ hC0lab (hB_case hWr)
    · rw [hparW W (hlabS W hWl)]; exact hT.edge W hWl (hold W (hlabS W hWl) hWN hWl hWr)
  · rcases (hlab' W).mp hW with rfl | ⟨hWl, hWN⟩
    · rw [hparB]; exact hT.tight _ hC0lab (hB_case hWr)
    · rw [hparW W (hlabS W hWl)]; exact hT.tight W hWl (hold W (hlabS W hWl) hWN hWl hWr)
  · rw [htop', hI']
    rw [hO'] at hW
    rcases mem_insert.mp hW with rfl | hW'
    · have h0 := hB_case hWr
      rw [hparB, ite_eq_right (hpC0 h0)]
      exact ⟨mem_sdiff.mpr ⟨(hT.outer _ hd.zero h0).1, hpC0 h0⟩, (hT.outer _ hd.zero h0).2⟩
    · obtain ⟨hWO, hWN⟩ := mem_sdiff.mp hW'
      have hWB := hlabS W (Or.inl hWO)
      have hWr' := hold W hWB hWN (Or.inl hWO) hWr
      rw [hparW W hWB]
      split_ifs with hpN
      · exact absurd (hT.outer W hWO hWr').1 (shrink_child hE hR hT hd hWO hWr' hWN hpN)
      · exact ⟨mem_sdiff.mpr ⟨(hT.outer W hWO hWr').1, hpN⟩, (hT.outer W hWO hWr').2⟩
  · rw [hI'] at hW
    obtain ⟨hWI, hWN⟩ := mem_sdiff.mp hW
    have hWB := hlabS W (Or.inr hWI)
    rw [htop', hO', hparW W hWB]
    split_ifs with hpN
    · exact ⟨mem_insert_self _ _, (hT.inner W hWI).2⟩
    · exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨(hT.inner W hWI).1, hpN⟩), (hT.inner W hWI).2⟩

theorem shrink_H1 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {cy : Cyc V}
    (hd : ShrinkData E w c.abs cy) (v : V) :
    (shrinkBase c cy).top v ∈ (shrinkBase c cy).O ↔ c.top v ∈ c.O ∨ v ∈ shrinkU vs c cy := by
  have hN_lab : ∀ X ∈ cycNodes cy, X ∈ c.O ∨ X ∈ c.I := fun X hX => hd.lab_of_mem hX
  have hBtop := hd.top_ne hR
  rw [shrinkBase_top]
  simp only [shrinkBase, shrinkU, List.mem_filter, hvs, true_and, decide_eq_true_eq,
    mem_insert, mem_sdiff]
  split_ifs with hv
  · simp only [true_or, true_iff]
    rcases hN_lab _ hv with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hv, h⟩
  · have := hBtop v
    tauto

theorem shrink_H2 {c : Conc V} (hR : Rel E w c) {cy : Cyc V} :
    ∀ u ∈ shrinkU vs c cy, c.top u ∉ c.O := by
  intro u hu
  simp only [shrinkU, List.mem_filter, decide_eq_true_eq] at hu
  exact fun h => hR.inv.OI _ h hu.2.2

set_option linter.longDeclaration false in
/-- The slack arrays after collapsing a cycle of a state. -/
theorem shrink_slack (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty)
    {cy : Cyc V} (hd : ShrinkData E w c.abs cy) :
    SlackOK E w (addOuter E w c (shrinkBase c cy) vs (shrinkU vs c cy) (shrinkMerge w c cy)) := by
  have hS := hR.slack hO
  have hBS : cycSet cy ∉ c.S := hd.notMem_S hR.inv
  have hBtop := hd.top_ne hR
  have H3 : ∀ X ∈ c.O, X ∈ (shrinkBase c cy).O → ∀ a,
      (shrinkBase c cy).top a = X ↔ c.top a = X := by
    intro X hXO hX' a'
    have hXN : X ∉ cycNodes cy := by
      rcases mem_insert.mp hX' with h | h
      · exact absurd (h ▸ hR.inv.O_sub hXO) hBS
      · exact (mem_sdiff.mp h).2
    rw [shrinkBase_top]
    split_ifs with h
    · constructor
      · intro h'; exact absurd (h' ▸ hR.inv.O_sub hXO) hBS
      · intro h'; exact absurd (h' ▸ h) hXN
    · exact Iff.rfl
  have H6 : ∀ X ∈ (shrinkBase c cy).O, X ∉ c.O → ∀ v, v ∉ shrinkU vs c cy →
      (shrinkBase c cy).top v ∈ (shrinkBase c cy).O → (shrinkBase c cy).top v ≠ X →
      IsArg (shrinkMerge w c cy v X)
        (fun a => s(a, v) ∈ E ∧ (shrinkBase c cy).top a = X ∧ a ∉ shrinkU vs c cy)
        fun a => c.slk w a v := by
    intro X hX' hXO v hvU hv hvX
    have hXB : X = cycSet cy := by
      rcases mem_insert.mp hX' with h | h
      · exact h
      · exact absurd (mem_sdiff.mp h).1 hXO
    subst hXB
    rw [shrinkBase_top] at hvX hv
    have hvN : c.top v ∉ cycNodes cy := fun h => hvX (ite_eq_left h)
    rw [ite_eq_right hvN] at hv
    have hvO : c.top v ∈ c.O := by
      rcases mem_insert.mp hv with h | h
      · exact absurd h (hBtop v)
      · exact (mem_sdiff.mp h).1
    unfold shrinkMerge
    rw [ite_eq_left rfl]
    have hg : ∀ k ∈ List.range cy.n, cy.C k ∈ c.O → IsArg (c.row (cy.C k) v)
        (fun a => s(a, v) ∈ E ∧ c.top a = cy.C k) fun a => c.slk w a v := by
      intro k hk hkO
      exact hS.row _ hkO v hvO fun h => hvN (h ▸ mem_cycNodes.mpr ⟨k, List.mem_range.mp hk, rfl⟩)
    refine (isArg_foldOpt (P := fun _ => False) (o := none) (fun _ h => h) (List.range cy.n)
      (fun k => cy.C k ∈ c.O) (g := fun k => c.row (cy.C k) v) (h := fun _ a => a) hg).congr
      fun a' => ?_
    rw [shrinkBase_top]
    simp only [false_or, shrinkU, List.mem_filter, hvs, true_and, decide_eq_true_eq,
      List.mem_range]
    constructor
    · rintro ⟨k, hk, hkO, a'', ⟨he, ha⟩, rfl⟩
      have hN' : c.top a'' ∈ cycNodes cy := ha ▸ mem_cycNodes.mpr ⟨k, hk, rfl⟩
      exact ⟨he, ite_eq_left hN', fun h => hR.inv.OI _ (ha ▸ hkO) (ha ▸ h.2)⟩
    · rintro ⟨he, ha, hU⟩
      have hN' : c.top a' ∈ cycNodes cy := by
        by_contra h; rw [ite_eq_right h] at ha; exact hBtop a' ha
      obtain ⟨k, hk, hkt⟩ := mem_cycNodes.mp hN'
      refine ⟨k, hk, ?_, a', ⟨he, hkt.symm⟩, rfl⟩
      rcases hd.lab k hk with h | h
      · exact h
      · exact absurd ⟨hN', hkt ▸ h⟩ hU
  exact slackOK_addOuter hvs rfl (shrink_H1 hvs hR hd) (shrink_H2 hR) H3 H6 hS

/-- At least `(n_c - 1) / 2` sub-nodes of a cycle of length `n_c` are inner. -/
theorem shrink_card (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V} (hR : Rel E w c)
    {cy : Cyc V} (hd : ShrinkData E w c.abs cy) : cy.n ≤ 2 * (shrinkU vs c cy).length + 1 := by
  have hcard : (cy.n - 1) / 2 ≤ ((range cy.n).filter fun k => cy.C k ∈ c.I).card :=
    hd.card_inner hR.inv
  have hsub : ((range cy.n).filter fun k => cy.C k ∈ c.I).biUnion cy.C ⊆
      (shrinkU vs c cy).toFinset := by
    intro v hv
    obtain ⟨k, hk, hvk⟩ := mem_biUnion.mp hv
    obtain ⟨hk', hkI⟩ := mem_filter.mp hk
    have htv := hR.top_eq (hd.C_S hR.inv (mem_range.mp hk')) hvk
    simp only [shrinkU, List.mem_toFinset, List.mem_filter, hvs, true_and, decide_eq_true_eq]
    exact ⟨htv ▸ mem_cycNodes.mpr ⟨k, mem_range.mp hk', rfl⟩, htv ▸ hkI⟩
  have hbu := card_le_card_biUnion (s := (range cy.n).filter fun k => cy.C k ∈ c.I) (f := cy.C)
    (fun k hk k' hk' hkk => disjoint_left.mpr fun v hv hv' => hkk (hd.idx hR.inv
      (mem_range.mp (mem_filter.mp hk).1) (mem_range.mp (mem_filter.mp hk').1) hv hv'))
    fun k hk => hR.inv.wf.node_nonempty (hR.inv.S_node _ (hd.C_S hR.inv
      (mem_range.mp (mem_filter.mp hk).1)))
  have hU := card_le_card hsub
  rw [List.toFinset_card_of_nodup (show (shrinkU vs c cy).Nodup from hnd.filter _)] at hU
  have hodd := hd.odd
  rcases hodd with ⟨q, hq⟩
  omega

/-- **Collapsing a blossom.** On a state with the invariants and an admissible tree, a tight
edge `ab` found by the slack array of the outer node of `a`, the arrays after `shrink` represent
the step `Edmonds.Blossom.Step.shrink`, keep the invariants, and make the vertices of the inner
nodes of the cycle outer, at least `(n_c - 1) / 2` of them. -/
theorem shrink_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {a b : V}
    (hX : c.top a ∈ c.O) (hb3 : c.best3 (c.top a) = some (a, b)) (hsl : c.slk w a b = 0) :
    Rel E w (shrink E w vs c a b) ∧ Step E w c.abs (shrink E w vs c a b).abs ∧
      outN (shrink E w vs c a b).abs + (shrinkU vs c (shrinkCyc c vs.length a b)).length =
        outN c.abs ∧
      (shrinkCyc c vs.length a b).n ≤
        2 * (shrinkU vs c (shrinkCyc c vs.length a b)).length + 1 := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  obtain ⟨rk, hT⟩ := hR.tree hO
  obtain ⟨hd, hstep, hrkC⟩ := shrink_cycle hE hvs hnd hR hr hxr hT hX hb3 hsl
  have hstep' : Step E w c.abs (shrink E w vs c a b).abs := hstep
  have hRel : Rel E w (shrink E w vs c a b) :=
    ⟨hstep'.inv hE hR.inv, hR.mate_symm, shrink_stack hR hd _ _,
      fun _ => ⟨_, shrink_tree hE hR hT hd hrkC _ _⟩, fun _ => shrink_slack hvs hR hO hd⟩
  exact ⟨hRel, hstep', outN_add (hnd.filter _) (fun _ => hR.mem_Overt)
    (fun _ => hRel.mem_Overt) (shrink_H1 hvs hR hd) (shrink_H2 hR), shrink_card hvs hnd hR hd⟩

end Spec

/-! ### Collapsing with its operation count -/

section Costed

open Costed

/-- An end of the `t`-th edge of the cycle of `cycOf`, read from the arrays of the two walks. -/
def cycEndC (s1 s2 : ℕ → V) (x : V) (p1 p2 i t : ℕ) : Costed V := do
  let lt ← op (decide (i + t < p1))
  if lt then op (s1 (i + t)) else do
    let eq ← op (decide (i + t = p1))
    if eq then pure x else op (s2 (p1 + 1 + p2 - 1 - (i + t)))

/-- The `t`-th sub-node of the cycle of `cycOf`, read from the arrays of the two walks. -/
def cycNodeC (nu nv : ℕ → Finset V) (p1 p2 i t : ℕ) : Costed (Finset V) := do
  let le ← op (decide (i + t ≤ p1))
  if le then op (nu (i + t)) else op (nv (p1 + 1 + p2 - (i + t)))

/-- `cycOf` as arrays: its length, then one pass over its positions for the array of its
sub-nodes and for each of the two arrays of the ends of its edges. -/
def cycArrC (nu nv : ℕ → Finset V) (su tu sv tv : ℕ → V) (p1 p2 : ℕ) (a0 b0 : V) (i j : ℕ) :
    Costed (Cyc V) := do
  let n ← op (j - i)
  let C ← tab (List.range n) (cycNodeC nu nv p1 p2 i)
  let A ← tab (List.range n) (cycEndC su tv a0 p1 p2 i)
  let B ← tab (List.range n) (cycEndC tu sv b0 p1 p2 i)
  pure ⟨n, C, A, B⟩

omit [DecidableEq V] in
theorem cycArrC_val (nu nv : ℕ → Finset V) (su tu sv tv : ℕ → V) (p1 p2 : ℕ) (a0 b0 : V)
    (i j : ℕ) :
    (cycArrC nu nv su tu sv tv p1 p2 a0 b0 i j).val = cycOf nu nv su tu sv tv p1 p2 a0 b0 i j := by
  simp only [cycArrC, bind_val, op_val, pure_val, tab_val, cycOf, glue]
  congr 1
  · funext t
    by_cases h : i + t ≤ p1 <;> simp [cycNodeC, h]
  · funext t
    by_cases h : i + t < p1 <;> by_cases h' : i + t = p1 <;> simp [cycEndC, h, h']
  · funext t
    by_cases h : i + t < p1 <;> by_cases h' : i + t = p1 <;> simp [cycEndC, h, h']

omit [DecidableEq V] in
theorem cycEndC_cost_le (s1 s2 : ℕ → V) (x : V) (p1 p2 i t : ℕ) :
    (cycEndC s1 s2 x p1 p2 i t).cost ≤ 3 := by
  simp only [cycEndC, bind_cost, op_cost]
  split
  · simp
  · simp only [bind_cost, op_cost]
    split <;> simp

omit [DecidableEq V] in
theorem cycNodeC_cost_le (nu nv : ℕ → Finset V) (p1 p2 i t : ℕ) :
    (cycNodeC nu nv p1 p2 i t).cost ≤ 2 := by
  simp only [cycNodeC, bind_cost, op_cost]
  split <;> simp

omit [DecidableEq V] in
theorem cycArrC_cost_le (nu nv : ℕ → Finset V) (su tu sv tv : ℕ → V) (p1 p2 : ℕ) (a0 b0 : V)
    (i j : ℕ) : (cycArrC nu nv su tu sv tv p1 p2 a0 b0 i j).cost ≤ 11 * (j - i) + 1 := by
  have h1 := tab_cost_le (List.range (j - i)) (cycNodeC nu nv p1 p2 i) (k := 2)
    fun t _ => cycNodeC_cost_le nu nv p1 p2 i t
  have h2 := tab_cost_le (List.range (j - i)) (cycEndC su tv a0 p1 p2 i) (k := 3)
    fun t _ => cycEndC_cost_le su tv a0 p1 p2 i t
  have h3 := tab_cost_le (List.range (j - i)) (cycEndC tu sv b0 p1 p2 i) (k := 3)
    fun t _ => cycEndC_cost_le tu sv b0 p1 p2 i t
  simp only [List.length_range] at h1 h2 h3
  simp only [cycArrC, bind_cost, op_cost, op_val, pure_cost]
  omega

/-- `shrinkCyc` with its operation count: the two ancestor lists, their common prefix, the arrays
of their nodes and parent edges, and the cycle. -/
def shrinkCycC (c : Conc V) (f : ℕ) (a b : V) : Costed (Cyc V) := do
  let ta ← op (c.top a)
  let tb ← op (c.top b)
  let La ← c.chainLC f ta
  let Lb ← c.chainLC f tb
  let k ← cplC La Lb
  let nu ← Conc.nodeArrC La
  let nv ← Conc.nodeArrC Lb
  let su ← c.srcArrC La
  let tu ← c.tgtArrC La
  let sv ← c.srcArrC Lb
  let tv ← c.tgtArrC Lb
  let p1 ← op (La.length - 1)
  let p2 ← op (Lb.length - 1)
  let i ← op (k - 1)
  let j ← op (p1 + 1 + p2 - i)
  cycArrC nu nv su tu sv tv p1 p2 a b i j

theorem shrinkCycC_val (c : Conc V) (f : ℕ) (a b : V) :
    (shrinkCycC c f a b).val = shrinkCyc c f a b := by
  simp only [shrinkCycC, bind_val, op_val, Conc.chainLC_val, cplC_val, Conc.nodeArrC_val,
    Conc.srcArrC_val, Conc.tgtArrC_val, cycArrC_val, shrinkCyc]

theorem shrinkCycC_cost_le (c : Conc V) (f : ℕ) (a b : V) :
    (shrinkCycC c f a b).cost ≤ 60 * (f + 1) := by
  simp only [shrinkCycC, bind_cost, op_cost, op_val, Conc.chainLC_val, cplC_val,
    Conc.nodeArrC_val, Conc.srcArrC_val, Conc.tgtArrC_val, Conc.nodeArrC_cost]
  set La := c.chainL f (c.top a)
  set Lb := c.chainL f (c.top b)
  have hA : La.length ≤ f + 1 := c.length_chainL_le f (c.top a)
  have hB : Lb.length ≤ f + 1 := c.length_chainL_le f (c.top b)
  have e1 := c.chainLC_cost_le f (c.top a)
  have e2 := c.chainLC_cost_le f (c.top b)
  have e3 := cplC_cost_le La Lb
  have e4 := c.srcArrC_cost_le La
  have e5 := c.tgtArrC_cost_le La
  have e6 := c.srcArrC_cost_le Lb
  have e7 := c.tgtArrC_cost_le Lb
  have e8 := cycArrC_cost_le (Conc.nodeFn La) (Conc.nodeFn Lb) (c.srcFn La) (c.tgtFn La)
    (c.srcFn Lb) (c.tgtFn Lb) (La.length - 1) (Lb.length - 1) a b (cpl La Lb - 1)
    (La.length - 1 + 1 + (Lb.length - 1) - (cpl La Lb - 1))
  omega

/-- The vertex set of a cycle: the union of its sub-nodes, one write a vertex. -/
def cycSetC (cy : Cyc V) : Costed (Finset V) :=
  foldlC (fun acc t => do
    let X ← op (cy.C t)
    union acc X) (List.range cy.n) ∅

theorem cycSetC_val (cy : Cyc V) : (cycSetC cy).val = cycSet cy := by
  simp only [cycSetC, foldlC_val, bind_val, op_val, Costed.union_val]
  rw [foldl_union_eq, empty_union, Costed.toFinset_range, cycSet]

theorem cycSetC_cost_le [Fintype V] (cy : Cyc V)
    (hdisj : ∀ t < cy.n, ∀ t' < cy.n, ∀ v, v ∈ cy.C t → v ∈ cy.C t' → t = t') :
    (cycSetC cy).cost ≤ Fintype.card V + 2 * cy.n := by
  have h := foldlC_cost_le_sum (fun acc t => (do
    let X ← op (cy.C t)
    union acc X : Costed (Finset V))) (l := List.range cy.n) (g := fun t => (cy.C t).card + 1)
    (fun _ t _ => by simp only [bind_cost, op_cost, Costed.union_cost, op_val]; omega) ∅
  rw [sum_map_range] at h
  have hsum : ∑ t ∈ range cy.n, (cy.C t).card = (cycSet cy).card := by
    rw [cycSet, card_biUnion]
    intro t ht t' ht' hne
    exact disjoint_left.mpr fun v hv hv' => hne (hdisj t (mem_range.mp ht) t' (mem_range.mp ht')
      v hv hv')
  have hle := card_le_univ (cycSet cy)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at h
  change (cycSetC cy).cost ≤ _ at h
  omega

/-- The marks of the nodes of a cycle: one write for each node. -/
def shrinkMarkC (cy : Cyc V) : Costed (Finset V → Bool) :=
  patch (cycNodes cy) (fun _ => op true) fun _ => false

theorem shrinkMarkC_val (cy : Cyc V) (X : Finset V) :
    (shrinkMarkC cy).val X = decide (X ∈ cycNodes cy) := by
  by_cases h : X ∈ cycNodes cy <;> simp [shrinkMarkC, h]

theorem shrinkMarkC_cost_le (cy : Cyc V) : (shrinkMarkC cy).cost ≤ 2 * cy.n := by
  have h := patch_cost_le (cycNodes cy) (fun _ => op true) (fun _ => false) (k := 1)
    fun _ _ => le_refl 1
  have h2 : (cycNodes cy).card ≤ cy.n := card_image_le.trans (card_range _).le
  change (shrinkMarkC cy).cost ≤ _ at h
  omega

/-- The new stack of a vertex: the new blossom pushed if its node is marked. -/
def shrinkStkC (c : Conc V) (B : Finset V) (mk : Finset V → Bool) (v : V) :
    Costed (List (Finset V)) := do
  let t ← op (c.top v)
  let m ← op (mk t)
  if m then op (B :: c.stk v) else op (c.stk v)

/-- `shrinkBase` with its operation count, from the vertex set `B` of the cycle and the marks of
its nodes. -/
def shrinkBaseC (c : Conc V) (cy : Cyc V) (B : Finset V) (mk : Finset V → Bool) :
    Costed (Conc V) := do
  let Ω' ← op (insert B c.Ω)
  let z' ← op (Function.update c.z B 0)
  let cyc' ← op (Function.update c.cyc B cy)
  let S1 ← sdiff c.S (cycNodes cy)
  let O1 ← sdiff c.O (cycNodes cy)
  let I' ← sdiff c.I (cycNodes cy)
  let S' ← op (insert B S1)
  let O' ← op (insert B O1)
  let stk' ← tab vs (shrinkStkC c B mk)
  let C0 ← op (cy.C 0)
  let p0 ← op (c.par C0)
  let par' ← op (Function.update c.par B p0)
  pure { c with
    Ω := Ω', z := z', cyc := cyc', S := S', O := O', I := I', stk := stk', par := par' }

/-- The test for a new outer vertex: its node is a marked inner node. -/
def shrinkUTest (c : Conc V) (mk : Finset V → Bool) (v : V) : Costed Bool := do
  let t ← op (c.top v)
  let m ← op (mk t)
  let bI ← op (decide (t ∈ c.I))
  op (m && bI)

/-- `shrinkMerge` with its operation count: a comparison of nodes, then a pass over the cycle. -/
def shrinkMergeC (c : Conc V) (cy : Cyc V) (B : Finset V) (v : V) (X : Finset V) :
    Costed (Option V) := do
  let e ← op (decide (X = B))
  if e then
    foldOptC (List.range cy.n) (fun k => do
        let Y ← op (cy.C k)
        op (decide (Y ∈ c.O))) (fun k => do
        let Y ← op (cy.C k)
        op (c.row Y v)) (fun _ a => a) (fun a => c.slkC w a v) none
  else op none

/-- `shrink` with its operation count. -/
def shrinkC (c : Conc V) (a b : V) : Costed (Conc V) := do
  let cy ← shrinkCycC c vs.length a b
  let B ← cycSetC cy
  let mk ← shrinkMarkC cy
  let c1 ← shrinkBaseC vs c cy B mk
  let Ul ← filterC (shrinkUTest c mk) vs
  addOuterC E w c c1 vs Ul {B} (shrinkMergeC w c cy B)

theorem shrinkBaseC_val (c : Conc V) (cy : Cyc V) :
    (shrinkBaseC vs c cy (cycSet cy) (shrinkMarkC cy).val).val = shrinkBase c cy := by
  simp only [shrinkBaseC, bind_val, op_val, Costed.sdiff_val, tab_val, pure_val, shrinkBase]
  congr 1
  funext v
  by_cases h : c.top v ∈ cycNodes cy <;> simp [shrinkStkC, shrinkMarkC_val, h]

theorem shrinkUTest_filter (c : Conc V) (cy : Cyc V) :
    (filterC (shrinkUTest c (shrinkMarkC cy).val) vs).val = shrinkU vs c cy := by
  simp only [filterC_val, shrinkU]
  congr 1
  funext v
  by_cases h1 : c.top v ∈ cycNodes cy <;> by_cases h2 : c.top v ∈ c.I <;>
    simp [shrinkUTest, shrinkMarkC_val, h1, h2]

theorem shrinkMergeC_val (c : Conc V) (cy : Cyc V) (v : V) (X : Finset V) :
    (shrinkMergeC w c cy (cycSet cy) v X).val = shrinkMerge w c cy v X := by
  by_cases h : X = cycSet cy
  · simp only [shrinkMergeC, shrinkMerge, h, bind_val, op_val, decide_true, ↓reduceIte]
    rw [foldOptC_val (R' := fun k => cy.C k ∈ c.O) _ _ _ _ _ _ fun _ => rfl]
    simp
  · simp [shrinkMergeC, shrinkMerge, h]

theorem shrinkC_val {c : Conc V} {a b : V}
    (hB : cycSet (shrinkCyc c vs.length a b) ∉ c.O) :
    (shrinkC E w vs c a b).val = shrink E w vs c a b := by
  simp only [shrinkC, bind_val, shrinkCycC_val, cycSetC_val]
  rw [shrinkBaseC_val, shrinkUTest_filter]
  rw [addOuterC_val (base := shrinkMerge w c (shrinkCyc c vs.length a b)) _
    fun v X => shrinkMergeC_val w c _ v X]
  · rfl
  · ext X
    simp only [mem_singleton, shrinkBase, mem_sdiff, mem_insert]
    constructor
    · rintro rfl; exact ⟨Or.inl rfl, hB⟩
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h.1 h'

theorem shrinkMergeC_cost_le (c : Conc V) (cy : Cyc V) (B : Finset V) (v : V) (X : Finset V) :
    (shrinkMergeC w c cy B v X).cost ≤ 17 * cy.n + 2 := by
  have h := foldOptC_cost_le (List.range cy.n) (fun k => (do
        let Y ← op (cy.C k)
        op (decide (Y ∈ c.O)) : Costed Bool)) (fun k => (do
        let Y ← op (cy.C k)
        op (c.row Y v) : Costed (Option V))) (fun _ a => a) (fun a => c.slkC w a v) none
    (kr := 2) (kg := 2) (kf := 5) (fun _ _ => by simp) (fun _ _ => by simp) fun _ => by simp
  simp only [List.length_range] at h
  simp only [shrinkMergeC, bind_cost, op_cost]
  split
  · omega
  · simp

theorem shrinkBaseC_cost_le (c : Conc V) (cy : Cyc V) (B : Finset V) (mk : Finset V → Bool) :
    (shrinkBaseC vs c cy B mk).cost ≤ 3 * cy.n + 4 * vs.length + 8 := by
  have h1 := tab_cost_le vs (shrinkStkC c B mk) (k := 3) fun v _ => by
    simp only [shrinkStkC, bind_cost, op_cost]
    split <;> simp
  have h2 : (cycNodes cy).card ≤ cy.n := card_image_le.trans (card_range _).le
  simp only [shrinkBaseC, bind_cost, op_cost, sdiff_cost, pure_cost]
  omega

theorem shrinkC_cost_le [Fintype V] (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    {c : Conc V} (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {a b : V}
    (hX : c.top a ∈ c.O) (hb3 : c.best3 (c.top a) = some (a, b)) (hsl : c.slk w a b = 0) :
    (shrinkC E w vs c a b).cost ≤
      400 * vs.length * ((shrinkU vs c (shrinkCyc c vs.length a b)).length + 1) := by
  obtain ⟨rk, hT⟩ := hR.tree ⟨_, hr⟩
  obtain ⟨hd, -, -⟩ := shrink_cycle hE hvs hnd hR hr hxr hT hX hb3 hsl
  have hnc := shrink_card hvs hnd hR hd
  have hn1 : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hV := card_le_length hvs
  have hO := hR.card_O_le hvs
  simp only [shrinkC, bind_cost, shrinkCycC_val, cycSetC_val]
  set cy := shrinkCyc c vs.length a b
  set u := (shrinkU vs c cy).length
  have e1 := shrinkCycC_cost_le c vs.length a b
  have e2 := cycSetC_cost_le cy fun t ht t' ht' v hv hv' => hd.idx hR.inv ht ht' hv hv'
  have e3 := shrinkMarkC_cost_le cy
  have e4 := shrinkBaseC_cost_le vs c cy (cycSet cy) (shrinkMarkC cy).val
  have e5 := filterC_cost_le (shrinkUTest c (shrinkMarkC cy).val) (l := vs) (k := 4)
    fun _ _ => by simp [shrinkUTest]
  have e6 := addOuterC_cost_le (E := E) (w := w) (c := c)
    (c1 := (shrinkBaseC vs c cy (cycSet cy) (shrinkMarkC cy).val).val)
    (Ul := (filterC (shrinkUTest c (shrinkMarkC cy).val) vs).val) (N := {cycSet cy})
    (baseC := shrinkMergeC w c cy (cycSet cy)) (u := u) (k := 1) (kb := 17 * cy.n + 2) rfl
    (le_of_eq (by rw [shrinkUTest_filter])) hO (by simp)
    fun v X => shrinkMergeC_cost_le w c cy _ v X
  have f1 : vs.length * (1 * (17 * cy.n + 2 + 20)) ≤ vs.length * (34 * u + 39) :=
    Nat.mul_le_mul_left _ (by omega)
  have f2 : u ≤ vs.length * u := Nat.le_mul_of_pos_left u hn1
  linarith

end Costed

end Impl

end Blossom

end Edmonds
