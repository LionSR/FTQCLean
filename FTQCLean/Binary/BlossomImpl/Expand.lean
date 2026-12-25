/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomImpl.Chain
import FTQCLean.Binary.BlossomImpl.Outer

/-!
# Edmonds' algorithm with explicit data structures: expanding a blossom

Subroutine 17.3 and step 6(c) of Gottesman's Algorithm 17.6 (*Surviving as a Quantum Computer in
a Classical World*, 2026 draft, §17.2.2): an inner blossom `B` of weight `0` is replaced by its
sub-nodes; those on the even path from the sub-node entered by the parent edge of `B` to its base
sub-node are labelled alternately inner and outer.

`Edmonds.Blossom.Impl.expand` finds the entered sub-node and the base (the sub-node whose two
cycle edges are unmatched) by scanning the cycle, pops `B` from the stacks of its vertices, and
writes the parent edges of the path. `Edmonds.Blossom.Impl.expand_spec` proves that this is the
step `Edmonds.Blossom.Step.expand` and keeps the invariants.
-/

namespace Edmonds

namespace Blossom

namespace Impl

open Finset

variable {V : Type*} [DecidableEq V]

/-- The base of a blossom is the only sub-node whose two cycle edges are unmatched. -/
theorem fitsAt_base_unique {M : Finset (Sym2 V)} {B : Finset V} {cy : Cyc V} {j₀ : ℕ}
    (hfit : FitsAt M B cy j₀) {j : ℕ} (hj : j < cy.n) (h1 : cy.edge (prv cy.n j) ∉ M)
    (h2 : cy.edge j ∉ M) : j = j₀ := by
  obtain ⟨hj₀, halt, -⟩ := hfit
  by_contra hne
  have h0 : off cy.n j₀ j ≠ 0 := fun h => hne ((off_eq_zero hj hj₀).mp h)
  have hp := off_prv hj hj₀ h0
  rw [halt _ hj, Nat.not_odd_iff_even] at h2
  rw [halt _ (prv_lt (by omega)), hp, Nat.not_odd_iff_even] at h1
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h1
  omega

theorem fitsAt_base_unmatched {M : Finset (Sym2 V)} {B : Finset V} {cy : Cyc V} {j₀ : ℕ}
    (hodd : Odd cy.n) (hfit : FitsAt M B cy j₀) :
    cy.edge (prv cy.n j₀) ∉ M ∧ cy.edge j₀ ∉ M := by
  obtain ⟨hj₀, halt, -⟩ := hfit
  have hn : 0 < cy.n := by omega
  rw [halt _ (prv_lt hn), halt _ hj₀, off_self hj₀]
  refine ⟨?_, by decide⟩
  have hp := prv_lt (n := cy.n) (i := j₀) hn
  rw [off_eq hp hj₀, prv_eq hj₀]
  rcases hodd with ⟨k, hk⟩
  split_ifs <;> (rw [Nat.not_odd_iff_even]; exact ⟨k, by omega⟩)

theorem find?_range_some {n : ℕ} {P : ℕ → Prop} [DecidablePred P] {i : ℕ}
    (h : (List.range n).find? (fun i => decide (P i)) = some i) : i < n ∧ P i := by
  refine ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), ?_⟩
  have := List.find?_some h
  simpa using this

theorem find?_range_isSome {n : ℕ} {P : ℕ → Prop} [DecidablePred P] (h : ∃ i < n, P i) :
    ∃ i, (List.range n).find? (fun i => decide (P i)) = some i := by
  cases hf : (List.range n).find? (fun i => decide (P i)) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨i, hi, hP⟩ := h
    rw [List.find?_eq_none] at hf
    exact absurd (decide_eq_true hP) (hf i (List.mem_range.mpr hi))

variable (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (vs : List V)

/-- The sub-node of `B` entered by its parent edge, and the base sub-node of `B`: scans of the
cycle of `B`. -/
def expandIdx (c : Conc V) (B : Finset V) : ℕ × ℕ :=
  ((List.range (c.cyc B).n).find? (fun i => (c.par B).2 ∈ (c.cyc B).C i) |>.getD 0,
    (List.range (c.cyc B).n).find? (fun i =>
      c.mate ((c.cyc B).a (prv (c.cyc B).n i)) ≠ some ((c.cyc B).b (prv (c.cyc B).n i)) ∧
        c.mate ((c.cyc B).a i) ≠ some ((c.cyc B).b i)) |>.getD 0)

/-- The position on the even path of a node, if it is one of its nodes. -/
def pathPos (cy : Cyc V) (m : ℕ) (π : ℕ → ℕ) (X : Finset V) : Option ℕ :=
  (List.range (2 * m + 1)).find? fun t => cy.C (π t) = X

/-- The parent edges after expanding `B` along the even path `π` with edges `ps t pt t`: the
first node of the path takes the parent edge of `B`, node `t + 1` the path edge `t`. -/
def expandPar (c : Conc V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) (X : Finset V) :
    V × V :=
  match pathPos (c.cyc B) m π X with
  | some 0 => c.par B
  | some (t + 1) => (ps t, pt t)
  | none => c.par X

/-- The tree after expanding `B` along the even path `π` of length `2 m`, with edges
`ps t pt t`, before the slack arrays are updated. -/
def expandBase (c : Conc V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) : Conc V :=
  { c with
    Ω := c.Ω.erase B
    S := c.S.erase B ∪ cycNodes (c.cyc B)
    O := c.O ∪ ((range (2 * m + 1)).filter Odd).image fun t => (c.cyc B).C (π t)
    I := c.I.erase B ∪ ((range (2 * m + 1)).filter Even).image fun t => (c.cyc B).C (π t)
    stk := fun v => if c.top v = B then (c.stk v).tail else c.stk v
    par := expandPar c B m π ps pt }

/-- The new outer vertices of an expansion: the vertices of `B` whose new node is outer. -/
def expandUOf (c : Conc V) (B : Finset V) (c1 : Conc V) : List V :=
  vs.filter fun v => c.top v = B ∧ c1.top v ∈ c1.O

/-- Expanding `B` along a given even path. -/
def expandWith (c : Conc V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) : Conc V :=
  addOuter E w c (expandBase c B m π ps pt) vs (expandUOf vs c B (expandBase c B m π ps pt))
    fun _ _ => none

/-- The path of the expansion of `B`: its half-length, its indices and its edges. -/
def expandPath (c : Conc V) (B : Finset V) : ℕ × (ℕ → ℕ) × (ℕ → V) × (ℕ → V) :=
  (cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1,
    cycPathIdx (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1,
    cycPathSrc (c.cyc B) (expandIdx c B).2 (expandIdx c B).1,
    cycPathTgt (c.cyc B) (expandIdx c B).2 (expandIdx c B).1)

/-- Expanding the inner blossom `B` (Subroutine 17.3). -/
def expand (c : Conc V) (B : Finset V) : Conc V :=
  expandWith E w vs c B (expandPath c B).1 (expandPath c B).2.1 (expandPath c B).2.2.1
    (expandPath c B).2.2.2

/-- The new outer vertices of the expansion of `B`. -/
def expandU (c : Conc V) (B : Finset V) : List V :=
  expandUOf vs c B (expandBase c B (expandPath c B).1 (expandPath c B).2.1
    (expandPath c B).2.2.1 (expandPath c B).2.2.2)

/-- The operations charged for expanding a blossom on `n` vertices with `u` new outer vertices:
the two scans of the cycle (`3 n`), the path and its parent edges (`3 n`), the new stacks and
the new outer vertices (`4 n`), and the update of the slack arrays. -/
def expandCost (n u : ℕ) : ℕ := 10 * n + outerCost n u

/-- The ranks of the tree after expanding `B` along the path `π`: the nodes of the path are
ranked just above the rank of `B`, in their order along the path. -/
def expandRank (rk : Finset V → ℕ) (cy : Cyc V) (m : ℕ) (π : ℕ → ℕ) (B X : Finset V) : ℕ :=
  match pathPos cy m π X with
  | some t => (cy.n + 1) * rk B + t
  | none => (cy.n + 1) * rk X

section Spec

variable {E w vs}

theorem pathPos_some {cy : Cyc V} {m : ℕ} {π : ℕ → ℕ}
    (hinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, cy.C (π t) = cy.C (π t') → t = t') {t : ℕ}
    (ht : t ≤ 2 * m) : pathPos cy m π (cy.C (π t)) = some t := by
  obtain ⟨t', ht'⟩ := find?_range_isSome (n := 2 * m + 1)
    (P := fun t' => cy.C (π t') = cy.C (π t)) ⟨t, by omega, rfl⟩
  have := find?_range_some ht'
  rw [pathPos, ht', hinj t' (by omega) t ht this.2]

theorem pathPos_none {cy : Cyc V} {m : ℕ} {π : ℕ → ℕ} {X : Finset V}
    (hX : ∀ t ≤ 2 * m, cy.C (π t) ≠ X) : pathPos cy m π X = none := by
  rw [pathPos, List.find?_eq_none]
  intro t ht h
  exact hX t (by have := List.mem_range.mp ht; omega) (of_decide_eq_true h)

theorem expandPar_zero {c : Conc V} {B : Finset V} {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, (c.cyc B).C (π t) = (c.cyc B).C (π t') → t = t') :
    expandPar c B m π ps pt ((c.cyc B).C (π 0)) = c.par B := by
  simp only [expandPar, pathPos_some hinj (Nat.zero_le _)]

theorem expandPar_succ {c : Conc V} {B : Finset V} {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, (c.cyc B).C (π t) = (c.cyc B).C (π t') → t = t')
    {t : ℕ} (ht : t + 1 ≤ 2 * m) :
    expandPar c B m π ps pt ((c.cyc B).C (π (t + 1))) = (ps t, pt t) := by
  simp only [expandPar, pathPos_some hinj ht]

theorem expandPar_of_not {c : Conc V} {B : Finset V} {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    {X : Finset V} (hX : ∀ t ≤ 2 * m, (c.cyc B).C (π t) ≠ X) :
    expandPar c B m π ps pt X = c.par X := by
  simp only [expandPar, pathPos_none hX]

theorem expandRank_path {rk : Finset V → ℕ} {cy : Cyc V} {m : ℕ} {π : ℕ → ℕ} {B : Finset V}
    (hinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, cy.C (π t) = cy.C (π t') → t = t') {t : ℕ}
    (ht : t ≤ 2 * m) : expandRank rk cy m π B (cy.C (π t)) = (cy.n + 1) * rk B + t := by
  simp only [expandRank, pathPos_some hinj ht]

theorem expandRank_of_not {rk : Finset V → ℕ} {cy : Cyc V} {m : ℕ} {π : ℕ → ℕ} {B X : Finset V}
    (hX : ∀ t ≤ 2 * m, cy.C (π t) ≠ X) : expandRank rk cy m π B X = (cy.n + 1) * rk X := by
  simp only [expandRank, pathPos_none hX]

theorem mem_expandUOf (hvs : ∀ v, v ∈ vs) {c c1 : Conc V} {B : Finset V} {u : V} :
    u ∈ expandUOf vs c B c1 ↔ c.top u = B ∧ c1.top u ∈ c1.O := by
  simp only [expandUOf, List.mem_filter, hvs, true_and, decide_eq_true_eq]

variable [Fintype V]

/-- The sub-nodes of a blossom on the surface are not surface nodes. -/
theorem cyc_C_notMem_S {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hBS : B ∈ c.S) {i : ℕ} (hi : i < (c.cyc B).n) : (c.cyc B).C i ∉ c.S := by
  intro h
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  have h1 := wf.card_C_lt hBΩ hi
  obtain ⟨u, hu⟩ := wf.C_nonempty hBΩ hi
  have := hR.inv.node_eq h hBS hu (wf.C_subset hBΩ hi hu)
  rw [this] at h1
  exact lt_irrefl _ h1

theorem cyc_C_inj {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω) {i i' : ℕ}
    (hi : i < (c.cyc B).n) (hi' : i' < (c.cyc B).n) (h : (c.cyc B).C i = (c.cyc B).C i') :
    i = i' := by
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  obtain ⟨u, hu⟩ := wf.C_nonempty hBΩ hi
  exact wf.disj B hBΩ i hi i' hi' u hu (h ▸ hu)

/-- The walk of parent edges from the root to an inner node. -/
theorem expand_walk (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V} (hR : Rel E w c)
    {rk : Finset V → ℕ} (hT : TreeOK E w c rk) {B : Finset V} (hI : B ∈ c.I) :
    ∃ q, ∃ W : Walk E w c.abs q, Odd q ∧ W.node q = B ∧ (∀ t < q, W.node t ≠ B) ∧
      W.tgt (q - 1) = (c.par B).2 := by
  have hf : Fintype.card V ≤ vs.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact card_le_card fun v _ => List.mem_toFinset.mpr (hvs v)
  obtain ⟨hL, hL0, hLl, hLr⟩ := chain_spec hR hT hf (Or.inr hI)
  set L := c.chainL vs.length B with hLdef
  set q := L.length - 1 with hqdef
  set W := chainWalk hR hT L hL hL0 hLr
  have hWB : W.node q = B := hLl
  have hq : Odd q := by
    by_contra h
    exact hR.inv.OI _ (hWB ▸ (W.lab q le_rfl).1 (Nat.not_odd_iff_even.mp h)) hI
  have hq1 : 1 ≤ q := by rcases hq with ⟨k, hk⟩; omega
  refine ⟨q, W, hq, hWB, fun t ht h => ?_, ?_⟩
  · exact absurd (chainWalk_simple hR hT L hL hL0 hLr t ht.le q le_rfl (h.trans hWB.symm))
      (by omega)
  · change (c.par (L.getD (q - 1 + 1) ∅)).2 = _
    rw [show q - 1 + 1 = q by omega]
    exact congrArg (fun X => (c.par X).2) hLl

/-- The scans of `expandIdx` find the sub-node entered by the parent edge and the base. -/
theorem expand_idx {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hent : (c.par B).2 ∈ B) :
    (expandIdx c B).1 < (c.cyc B).n ∧ (c.par B).2 ∈ (c.cyc B).C (expandIdx c B).1 ∧
      FitsAt c.abs.M B (c.cyc B) (expandIdx c B).2 := by
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  have hfits : ∀ B ∈ c.Ω, Fits c.abs.M B (c.cyc B) := hR.inv.fits
  obtain ⟨j₀, hfit₀⟩ := hfits B hBΩ
  obtain ⟨α, hα⟩ := find?_range_isSome (P := fun i => (c.par B).2 ∈ (c.cyc B).C i)
    (wf.exists_idx hBΩ hent)
  obtain ⟨hαn, hαC⟩ := find?_range_some hα
  have hMiff : ∀ k, (c.cyc B).edge k ∈ c.abs.M ↔
      c.mate ((c.cyc B).a k) = some ((c.cyc B).b k) := fun _ => hR.mk_mem_M
  obtain ⟨j, hj⟩ := find?_range_isSome
    (P := fun i => c.mate ((c.cyc B).a (prv (c.cyc B).n i)) ≠
        some ((c.cyc B).b (prv (c.cyc B).n i)) ∧
      c.mate ((c.cyc B).a i) ≠ some ((c.cyc B).b i))
    ⟨j₀, hfit₀.1, by
      have := fitsAt_base_unmatched (wf.odd B hBΩ) hfit₀
      rw [hMiff, hMiff] at this
      exact this⟩
  obtain ⟨hjn, hj1, hj2⟩ := find?_range_some hj
  have hjj : j = j₀ := fitsAt_base_unique hfit₀ hjn (by rw [hMiff]; exact hj1)
    (by rw [hMiff]; exact hj2)
  have hidx : expandIdx c B = (α, j) := by
    simp only [expandIdx, hα, hj, Option.getD_some]
  rw [hidx]
  exact ⟨hαn, hαC, hjj ▸ hfit₀⟩

/-- The stacks after expanding a blossom. -/
theorem expand_stack {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hBS : B ∈ c.S) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) (U : List V)
    (f : V → Finset V → Option V) : StackOK (addOuter E w c (expandBase c B m π ps pt) vs U f) := by
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  have hn := wf.n_pos hBΩ
  have hcard : 1 < B.card := by
    have h1 := wf.card_C_lt hBΩ hn
    have h2 := card_pos.mpr (wf.C_nonempty hBΩ hn)
    omega
  have hstkB : ∀ v, c.top v = B → ∃ rest, c.stk v = B :: rest := by
    intro v hv
    cases hs : c.stk v with
    | nil =>
      have : c.top v = {v} := by rw [Conc.top, hs]; rfl
      rw [hv] at this
      rw [this, card_singleton] at hcard
      exact absurd hcard (lt_irrefl _)
    | cons h rest =>
      have : c.top v = h := by rw [Conc.top, hs]; rfl
      exact ⟨rest, by rw [← this, hv]⟩
  refine ⟨fun v B' => ?_, fun v => ?_⟩
  · change B' ∈ (if c.top v = B then (c.stk v).tail else c.stk v) ↔ B' ∈ c.Ω.erase B ∧ v ∈ B'
    rw [mem_erase]
    split_ifs with hv
    · obtain ⟨rest, hrest⟩ := hstkB v hv
      have hc := hR.stack.chain v
      rw [hrest] at hc
      have hmem := hR.stack.mem v B'
      rw [hrest, List.mem_cons] at hmem
      rw [hrest, List.tail_cons]
      constructor
      · intro h
        refine ⟨⟨fun h' => ?_, (hmem.mp (Or.inr h)).1⟩, (hmem.mp (Or.inr h)).2⟩
        exact ((List.pairwise_cons.mp hc).1 B' h).ne h'
      · rintro ⟨⟨hne, h1⟩, h2⟩
        exact (hmem.mpr ⟨h1, h2⟩).resolve_left hne
    · rw [hR.stack.mem]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨fun h => hv (hR.top_eq hBS (h ▸ h2)), h1⟩, h2⟩
      · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h1, h2⟩
  · change (if c.top v = B then (c.stk v).tail else c.stk v).Pairwise fun A B => B ⊂ A
    split_ifs
    · exact (hR.stack.chain v).tail
    · exact hR.stack.chain v

/-- The parent of a labelled node other than `B` after expanding `B`: either it lies in `B`, and
then at the end of the path, or it is unchanged. -/
theorem expand_parent {c : Conc V} (hR : Rel E w c) {rk : Finset V → ℕ} (hT : TreeOK E w c rk)
    {B : Finset V} (hBS : B ∈ c.S) (hI : B ∈ c.I) {X0 : Finset V}
    (hend : ∀ e ∈ c.abs.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B → u ∈ X0) {W : Finset V}
    (hW : W ∈ c.O ∨ W ∈ c.I) (hWB : W ≠ B) (hWr : W ≠ c.top c.r) :
    ((c.par W).1 ∈ X0 ∧ W ∈ c.O ∧ rk B < rk W) ∨
      ((c.par W).1 ∉ B ∧ c.top (c.par W).1 ≠ B) := by
  by_cases h : (c.par W).1 ∈ B
  · have htp : c.top (c.par W).1 = B := hR.top_eq hBS h
    have hWO : W ∈ c.O := by
      rcases hW with hW | hW
      · exact hW
      · exact absurd (htp ▸ (hT.inner W hW).1) fun h' => hR.inv.OI _ h' hI
    have heM : s((c.par W).1, (c.par W).2) ∈ c.abs.M := by
      rw [Sym2.eq_swap]; exact hR.mk_mem_M.mpr (hT.outer W hWO hWr).2
    have hWS : W ∈ c.S := hR.inv.O_sub hWO
    have hout : ¬ (s((c.par W).1, (c.par W).2)).toFinset ⊆ B :=
      hR.inv.not_sub hBS hWS (Ne.symm hWB) (Sym2.mem_mk_right _ _) (hT.mem W hW hWr)
    refine Or.inl ⟨hend _ heM _ (Sym2.mem_mk_left _ _) h hout, hWO, ?_⟩
    have := hT.rank W hW hWr
    rwa [htp] at this
  · exact Or.inr ⟨h, fun h' => h (h' ▸ hR.mem_top _)⟩

/-- The labels of the sub-nodes of the path after expanding a blossom. -/
theorem expand_path_lab {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hBS : B ∈ c.S) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n)
    (hPinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, (c.cyc B).C (π t) = (c.cyc B).C (π t') → t = t')
    {t : ℕ} (ht : t ≤ 2 * m) :
    ((c.cyc B).C (π t) ∈ (expandBase c B m π ps pt).O ↔ Odd t) ∧
      ((c.cyc B).C (π t) ∈ (expandBase c B m π ps pt).I ↔ Even t) := by
  have hPS := cyc_C_notMem_S hR hBΩ hBS (hπ t ht)
  constructor
  · change _ ∈ c.O ∪ _ ↔ _
    rw [mem_union, mem_image]
    constructor
    · rintro (h | ⟨t', ht', heq⟩)
      · exact absurd (hR.inv.O_sub h) hPS
      · obtain ⟨ht'r, ht'o⟩ := mem_filter.mp ht'
        rwa [← hPinj t' (by have := mem_range.mp ht'r; omega) t ht heq]
    · intro h; exact Or.inr ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩, rfl⟩
  · change _ ∈ c.I.erase B ∪ _ ↔ _
    rw [mem_union, mem_image]
    constructor
    · rintro (h | ⟨t', ht', heq⟩)
      · exact absurd (hR.inv.I_sub (mem_erase.mp h).2) hPS
      · obtain ⟨ht'r, ht'o⟩ := mem_filter.mp ht'
        rwa [← hPinj t' (by have := mem_range.mp ht'r; omega) t ht heq]
    · intro h; exact Or.inr ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩, rfl⟩

/-- The labelled nodes after expanding a blossom. -/
theorem expand_lab {c : Conc V} (hR : Rel E w c) {B : Finset V} (hI : B ∈ c.I) {m : ℕ}
    {π : ℕ → ℕ} {ps pt : ℕ → V} (X : Finset V) :
    (X ∈ (expandBase c B m π ps pt).O ∨ X ∈ (expandBase c B m π ps pt).I) ↔
      ((X ∈ c.O ∨ X ∈ c.I) ∧ X ≠ B) ∨ ∃ t ≤ 2 * m, (c.cyc B).C (π t) = X := by
  change (X ∈ c.O ∪ _ ∨ X ∈ c.I.erase B ∪ _) ↔ _
  simp only [mem_union, mem_image, mem_filter, mem_range, mem_erase]
  constructor
  · rintro ((h | ⟨t, ⟨ht, -⟩, rfl⟩) | (⟨hne, h⟩ | ⟨t, ⟨ht, -⟩, rfl⟩))
    · exact Or.inl ⟨Or.inl h, fun h' => hR.inv.OI _ (h' ▸ h) hI⟩
    · exact Or.inr ⟨t, by omega, rfl⟩
    · exact Or.inl ⟨Or.inr h, hne⟩
    · exact Or.inr ⟨t, by omega, rfl⟩
  · rintro (⟨h | h, hne⟩ | ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl ⟨hne, h⟩)
    · rcases Nat.even_or_odd t with he | ho
      · exact Or.inr (Or.inr ⟨t, ⟨by omega, he⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨t, ⟨by omega, ho⟩, rfl⟩)

/-- The surface nodes of the old state keep their outer label after expanding a blossom. -/
theorem expand_O_of_S {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hBS : B ∈ c.S) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n) {X : Finset V} (hX : X ∈ c.S) :
    X ∈ (expandBase c B m π ps pt).O ↔ X ∈ c.O := by
  change X ∈ c.O ∪ _ ↔ _
  rw [mem_union]
  constructor
  · rintro (h | h)
    · exact h
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      exact absurd hX (cyc_C_notMem_S hR hBΩ hBS (hπ t (by
        have := mem_range.mp (mem_filter.mp ht).1; omega)))
  · exact Or.inl

set_option linter.longDeclaration false in
/-- The tree after expanding a blossom. -/
theorem expand_tree {c : Conc V} (hR : Rel E w c) {rk : Finset V → ℕ} (hT : TreeOK E w c rk)
    {B : Finset V} (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n)
    (hPinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, (c.cyc B).C (π t) = (c.cyc B).C (π t') → t = t')
    (hm : 2 * m < (c.cyc B).n) (hπ0 : (c.par B).2 ∈ (c.cyc B).C (π 0))
    (hps : ∀ t < 2 * m, ps t ∈ (c.cyc B).C (π t))
    (hpt : ∀ t < 2 * m, pt t ∈ (c.cyc B).C (π (t + 1)))
    (hpe : ∀ t < 2 * m, s(ps t, pt t) ∈ E)
    (hptight : ∀ t < 2 * m, c.x (ps t) + c.x (pt t) = w s(ps t, pt t))
    (hpalt : ∀ t < 2 * m, (s(ps t, pt t) ∈ c.abs.M ↔ Even t))
    (hend : ∀ e ∈ c.abs.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B → u ∈ (c.cyc B).C (π (2 * m)))
    (htopC : ∀ i < (c.cyc B).n, ∀ u ∈ (c.cyc B).C i,
      (expandBase c B m π ps pt).top u = (c.cyc B).C i)
    (htopB : ∀ u, u ∉ B → (expandBase c B m π ps pt).top u = c.top u)
    (U : List V) (f : V → Finset V → Option V) :
    TreeOK E w (addOuter E w c (expandBase c B m π ps pt) vs U f)
      (expandRank rk (c.cyc B) m π B) := by
  set c' := addOuter E w c (expandBase c B m π ps pt) vs U f with hc'
  have htopC' : ∀ i < (c.cyc B).n, ∀ u ∈ (c.cyc B).C i, c'.top u = (c.cyc B).C i := htopC
  have htopB' : ∀ u, u ∉ B → c'.top u = c.top u := htopB
  have hBS : B ∈ c.S := hR.inv.I_sub hI
  have hlabS : ∀ X, X ∈ c.O ∨ X ∈ c.I → X ∈ c.S := fun X h =>
    h.elim (fun h => hR.inv.O_sub h) fun h => hR.inv.I_sub h
  have hnot : ∀ X ∈ c.S, ∀ t ≤ 2 * m, (c.cyc B).C (π t) ≠ X := fun X hX t ht h =>
    cyc_C_notMem_S hR hBΩ hBS (hπ t ht) (h ▸ hX)
  have hpar' : ∀ X, c'.par X = expandPar c B m π ps pt X := fun _ => rfl
  have hparS : ∀ X ∈ c.S, c'.par X = c.par X := fun X hX => expandPar_of_not (hnot X hX)
  have hrkP : ∀ t ≤ 2 * m, expandRank rk (c.cyc B) m π B ((c.cyc B).C (π t)) =
      ((c.cyc B).n + 1) * rk B + t := fun t ht => expandRank_path hPinj ht
  have hrkS : ∀ X ∈ c.S, expandRank rk (c.cyc B) m π B X = ((c.cyc B).n + 1) * rk X :=
    fun X hX => expandRank_of_not (hnot X hX)
  have hPO : ∀ t ≤ 2 * m, (c.cyc B).C (π t) ∈ c'.O ↔ Odd t := fun t ht =>
    (expand_path_lab (ps := ps) (pt := pt) hR hBΩ hBS hπ hPinj ht).1
  have hPI : ∀ t ≤ 2 * m, (c.cyc B).C (π t) ∈ c'.I ↔ Even t := fun t ht =>
    (expand_path_lab (ps := ps) (pt := pt) hR hBΩ hBS hπ hPinj ht).2
  have hlab' : ∀ X, (X ∈ c'.O ∨ X ∈ c'.I) ↔
      ((X ∈ c.O ∨ X ∈ c.I) ∧ X ≠ B) ∨ ∃ t ≤ 2 * m, (c.cyc B).C (π t) = X :=
    expand_lab (ps := ps) (pt := pt) hR hI
  have hBr : B ≠ c.top c.r := fun h => hR.inv.OI B (by rw [h]; exact hT.root) hI
  have hrB : c.r ∉ B := fun h => hBr (hR.top_eq hBS h).symm
  have hroot' : c'.top c'.r = c.top c.r := htopB' _ hrB
  have hpB : c.top (c.par B).1 ∈ c.O := (hT.inner B hI).1
  have hpB' : (c.par B).1 ∉ B := fun h =>
    hR.inv.OI _ hpB (by rw [hR.top_eq hBS h]; exact hI)
  have hKm : 2 * m < (c.cyc B).n + 1 := by omega
  refine ⟨?_, fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_,
    fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW hWr => ?_, fun W hW => ?_⟩
  · rw [hroot']; exact mem_union_left _ hT.root
  · rw [hroot'] at hWr
    rcases (hlab' W).mp hW with ⟨hWl, -⟩ | ⟨t, ht, rfl⟩
    · rw [hparS W (hlabS W hWl)]; exact hT.mem W hWl hWr
    · rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj]; exact hπ0
      · rw [hpar', expandPar_succ hPinj ht]; exact hpt t (by omega)
  · rw [hroot'] at hWr
    rw [hlab']
    rcases (hlab' W).mp hW with ⟨hWl, hWB⟩ | ⟨t, ht, rfl⟩
    · rw [hparS W (hlabS W hWl)]
      rcases expand_parent hR hT hBS hI hend hWl hWB hWr with ⟨h1, -, -⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨2 * m, le_rfl, (htopC' _ (hπ _ le_rfl) _ h1).symm⟩
      · rw [htopB' _ h1]; exact Or.inl ⟨hT.lab W hWl hWr, h2⟩
    · rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj, htopB' _ hpB']
        exact Or.inl ⟨Or.inl hpB, fun h => hR.inv.OI _ (h ▸ hpB) hI⟩
      · rw [hpar', expandPar_succ hPinj ht, htopC' _ (hπ t (by omega)) _ (hps t (by omega))]
        exact Or.inr ⟨t, by omega, rfl⟩
  · rw [hroot'] at hWr
    rcases (hlab' W).mp hW with ⟨hWl, hWB⟩ | ⟨t, ht, rfl⟩
    · rw [hparS W (hlabS W hWl), hrkS W (hlabS W hWl)]
      rcases expand_parent hR hT hBS hI hend hWl hWB hWr with ⟨h1, -, h3⟩ | ⟨h1, -⟩
      · rw [htopC' _ (hπ _ le_rfl) _ h1, hrkP _ le_rfl]
        have : ((c.cyc B).n + 1) * rk B + ((c.cyc B).n + 1) ≤ ((c.cyc B).n + 1) * rk W := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h3
        omega
      · rw [htopB' _ h1, hrkS _ (hR.top_mem_S _)]
        exact Nat.mul_lt_mul_of_pos_left (hT.rank W hWl hWr) (by omega)
    · rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj, htopB' _ hpB', hrkS _ (hR.top_mem_S _),
          hrkP _ (Nat.zero_le _), add_zero]
        exact Nat.mul_lt_mul_of_pos_left (hT.rank B (Or.inr hI) hBr) (by omega)
      · rw [hpar', expandPar_succ hPinj ht, htopC' _ (hπ t (by omega)) _ (hps t (by omega)),
          hrkP _ (by omega), hrkP _ ht]
        omega
  · rw [hroot'] at hWr
    rcases (hlab' W).mp hW with ⟨hWl, -⟩ | ⟨t, ht, rfl⟩
    · rw [hparS W (hlabS W hWl)]; exact hT.edge W hWl hWr
    · rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj]; exact hT.edge B (Or.inr hI) hBr
      · rw [hpar', expandPar_succ hPinj ht]; exact hpe t (by omega)
  · rw [hroot'] at hWr
    rcases (hlab' W).mp hW with ⟨hWl, -⟩ | ⟨t, ht, rfl⟩
    · rw [hparS W (hlabS W hWl)]; exact hT.tight W hWl hWr
    · rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj]; exact hT.tight B (Or.inr hI) hBr
      · rw [hpar', expandPar_succ hPinj ht]; exact hptight t (by omega)
  · rw [hroot'] at hWr
    change W ∈ c.O ∪ _ at hW
    rcases mem_union.mp hW with hWO | hWP
    · have hWB : W ≠ B := fun h => hR.inv.OI _ (h ▸ hWO) hI
      rw [hparS W (hR.inv.O_sub hWO)]
      rcases expand_parent hR hT hBS hI hend (Or.inl hWO) hWB hWr with ⟨h1, -, -⟩ | ⟨h1, h2⟩
      · rw [htopC' _ (hπ _ le_rfl) _ h1]
        exact ⟨(hPI _ le_rfl).mpr (even_two_mul m), (hT.outer W hWO hWr).2⟩
      · rw [htopB' _ h1]
        exact ⟨mem_union_left _ (mem_erase.mpr ⟨h2, (hT.outer W hWO hWr).1⟩),
          (hT.outer W hWO hWr).2⟩
    · obtain ⟨t, htm, rfl⟩ := mem_image.mp hWP
      obtain ⟨htr, hto⟩ := mem_filter.mp htm
      have ht : t ≤ 2 * m := by have := mem_range.mp htr; omega
      obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by rcases hto with ⟨k, hk⟩; omega⟩
      have hev : Even t := by rcases hto with ⟨k, hk⟩; exact ⟨k, by omega⟩
      rw [hpar', expandPar_succ hPinj ht, htopC' _ (hπ t (by omega)) _ (hps t (by omega))]
      exact ⟨(hPI t (by omega)).mpr hev,
        hR.mate_symm _ _ (hR.mk_mem_M.mp ((hpalt t (by omega)).mpr hev))⟩
  · change W ∈ c.I.erase B ∪ _ at hW
    rcases mem_union.mp hW with hWI | hWP
    · obtain ⟨hWB, hWI⟩ := mem_erase.mp hWI
      have hWr : W ≠ c.top c.r := fun h => hR.inv.OI _ (h ▸ hT.root) hWI
      rw [hparS W (hR.inv.I_sub hWI)]
      rcases expand_parent hR hT hBS hI hend (Or.inr hWI) hWB hWr with ⟨-, h2, -⟩ | ⟨h1, -⟩
      · exact absurd hWI (hR.inv.OI _ h2)
      · rw [htopB' _ h1]
        exact ⟨mem_union_left _ (hT.inner W hWI).1, (hT.inner W hWI).2⟩
    · obtain ⟨t, htm, rfl⟩ := mem_image.mp hWP
      obtain ⟨htr, hte⟩ := mem_filter.mp htm
      have ht : t ≤ 2 * m := by have := mem_range.mp htr; omega
      rcases t with _ | t
      · rw [hpar', expandPar_zero hPinj, htopB' _ hpB']
        exact ⟨mem_union_left _ hpB, (hT.inner B hI).2⟩
      · have hto : Odd t := by rcases hte with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        rw [hpar', expandPar_succ hPinj ht, htopC' _ (hπ t (by omega)) _ (hps t (by omega))]
        refine ⟨(hPO t (by omega)).mpr hto, fun h => ?_⟩
        have := (hpalt t (by omega)).mp (hR.mk_mem_M.mpr (hR.mate_symm _ _ h))
        exact absurd this (Nat.not_even_iff_odd.mpr hto)

theorem expand_H1 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {B : Finset V}
    (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n)
    (htopB : ∀ u, u ∉ B → (expandBase c B m π ps pt).top u = c.top u) (u : V) :
    (expandBase c B m π ps pt).top u ∈ (expandBase c B m π ps pt).O ↔
      c.top u ∈ c.O ∨ u ∈ expandUOf vs c B (expandBase c B m π ps pt) := by
  have hBS : B ∈ c.S := hR.inv.I_sub hI
  rw [mem_expandUOf hvs]
  by_cases hu : c.top u = B
  · constructor
    · intro h; exact Or.inr ⟨hu, h⟩
    · rintro (h | ⟨-, h⟩)
      · exact absurd (hu ▸ h) fun h' => hR.inv.OI _ h' hI
      · exact h
  · have huB : u ∉ B := fun h => hu (hR.top_eq hBS h)
    rw [htopB u huB, expand_O_of_S hR hBΩ hBS hπ (hR.top_mem_S u)]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h hu

theorem expand_H2 (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) {B : Finset V}
    (hI : B ∈ c.I) (c1 : Conc V) : ∀ u ∈ expandUOf vs c B c1, c.top u ∉ c.O := by
  intro u hu h
  rw [((mem_expandUOf hvs).mp hu).1] at h
  exact hR.inv.OI _ h hI

/-- The slack arrays after expanding a blossom. -/
theorem expand_slack (hvs : ∀ v, v ∈ vs) {c : Conc V} (hR : Rel E w c) (hO : c.O.Nonempty)
    {B : Finset V} (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n)
    (htopC : ∀ i < (c.cyc B).n, ∀ u ∈ (c.cyc B).C i,
      (expandBase c B m π ps pt).top u = (c.cyc B).C i)
    (htopB : ∀ u, u ∉ B → (expandBase c B m π ps pt).top u = c.top u)
    (hmem : ∀ u, u ∈ (expandBase c B m π ps pt).top u) :
    SlackOK E w (expandWith E w vs c B m π ps pt) := by
  have hBS : B ∈ c.S := hR.inv.I_sub hI
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  refine slackOK_addOuter hvs rfl (expand_H1 hvs hR hBΩ hI hπ htopB) (expand_H2 hvs hR hI _)
    ?_ ?_ (hR.slack hO)
  · intro X hXO _ a'
    by_cases ha : a' ∈ B
    · obtain ⟨i, hi, hai⟩ := wf.exists_idx hBΩ ha
      rw [htopC i hi a' hai, hR.top_eq hBS ha]
      constructor
      · intro h; exact absurd (h ▸ hR.inv.O_sub hXO) (cyc_C_notMem_S hR hBΩ hBS hi)
      · intro h; exact absurd (h ▸ hXO) fun h' => hR.inv.OI _ h' hI
    · rw [htopB _ ha]
  · rintro X hX hXO v - - - a' ⟨-, ha, haU⟩
    apply haU
    rw [mem_expandUOf hvs]
    refine ⟨?_, ha ▸ hX⟩
    change X ∈ c.O ∪ _ at hX
    rcases mem_union.mp hX with h | h
    · exact absurd h hXO
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
      have hmem' := hmem a'
      rw [ha] at hmem'
      exact hR.top_eq hBS (wf.C_subset hBΩ (hπ t (by
        have := mem_range.mp (mem_filter.mp ht).1; omega)) hmem')

set_option linter.longDeclaration false in
/-- Expanding a blossom along an even path of its cycle that satisfies the conditions of the step
`Edmonds.Blossom.Step.expand`. -/
theorem expand_assemble (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) {B : Finset V} (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I)
    (hz : c.z B = 0) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hπ : ∀ t ≤ 2 * m, π t < (c.cyc B).n)
    (hπinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, π t = π t' → t = t')
    (hπ0 : (c.par B).2 ∈ (c.cyc B).C (π 0))
    (hps : ∀ t < 2 * m, ps t ∈ (c.cyc B).C (π t))
    (hpt : ∀ t < 2 * m, pt t ∈ (c.cyc B).C (π (t + 1)))
    (hpe : ∀ t < 2 * m, s(ps t, pt t) ∈ E) (hptT : ∀ t < 2 * m, Tight w c.abs s(ps t, pt t))
    (hpalt : ∀ t < 2 * m, (s(ps t, pt t) ∈ c.abs.M ↔ Even t))
    (hend : ∀ e ∈ c.abs.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B → u ∈ (c.cyc B).C (π (2 * m)))
    (hstep : Step E w c.abs (expanded c.abs B m π)) :
    Rel E w (expandWith E w vs c B m π ps pt) ∧
      Step E w c.abs (expandWith E w vs c B m π ps pt).abs ∧
      outN (expandWith E w vs c B m π ps pt).abs +
          (expandUOf vs c B (expandBase c B m π ps pt)).length = outN c.abs := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  obtain ⟨rk, hT⟩ := hR.tree hO
  have hBS : B ∈ c.S := hR.inv.I_sub hI
  have hstep' : Step E w c.abs (expandWith E w vs c B m π ps pt).abs := hstep
  have hinv' : Inv E w (expandWith E w vs c B m π ps pt).abs := hstep'.inv hE hR.inv
  have hPinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, (c.cyc B).C (π t) = (c.cyc B).C (π t') → t = t' :=
    fun t ht t' ht' h => hπinj t ht t' ht' (cyc_C_inj hR hBΩ (hπ t ht) (hπ t' ht') h)
  have hm : 2 * m < (c.cyc B).n := by
    have := card_le_card_of_injOn π (s := range (2 * m + 1)) (t := range (c.cyc B).n)
      (fun t ht => by
        simp only [coe_range, Set.mem_Iio] at ht ⊢
        exact hπ t (by omega))
      fun t ht t' ht' h => by
        simp only [coe_range, Set.mem_Iio] at ht ht'
        exact hπinj t (by omega) t' (by omega) h
    simp only [card_range] at this
    omega
  have hst : StackOK (expandWith E w vs c B m π ps pt) := expand_stack hR hBΩ hBS m π ps pt _ _
  have hSC : ∀ i < (c.cyc B).n, (c.cyc B).C i ∈ (expandWith E w vs c B m π ps pt).S :=
    fun i hi => mem_union_right _ (mem_cycNodes.mpr ⟨i, hi, rfl⟩)
  have htopC : ∀ i < (c.cyc B).n, ∀ u ∈ (c.cyc B).C i,
      (expandBase c B m π ps pt).top u = (c.cyc B).C i := fun i hi u hu =>
    hst.top_eq hinv' (hSC i hi) hu
  have htopB : ∀ u, u ∉ B → (expandBase c B m π ps pt).top u = c.top u := by
    intro u hu
    refine hst.top_eq hinv' ?_ (hR.mem_top u)
    exact mem_union_left _ (mem_erase.mpr ⟨fun h => hu (h ▸ hR.mem_top u), hR.top_mem_S u⟩)
  have hptight : ∀ t < 2 * m, c.x (ps t) + c.x (pt t) = w s(ps t, pt t) := by
    intro t ht
    have h2 := load_expanded (σ := c.abs) hz m π s(ps t, pt t)
    have h3 := hinv'.load_diff (hSC _ (hπ t ht.le)) (hSC _ (hπ (t + 1) ht))
      (fun h => absurd (hPinj t ht.le (t + 1) ht h) (by omega)) (hps t ht) (hpt t ht)
    have h1 : w s(ps t, pt t) = c.abs.dual.load s(ps t, pt t) := hptT t ht
    rw [h1, ← h2]
    exact h3.symm
  have htree := expand_tree hR hT hBΩ hI hπ hPinj hm hπ0 hps hpt hpe hptight hpalt hend htopC
    htopB (vs := vs) (expandUOf vs c B (expandBase c B m π ps pt)) fun _ _ => none
  have hRel : Rel E w (expandWith E w vs c B m π ps pt) :=
    ⟨hinv', hR.mate_symm, hst, fun _ => ⟨_, htree⟩,
      fun _ => expand_slack hvs hR hO hBΩ hI hπ htopC htopB hst.mem_top⟩
  exact ⟨hRel, hstep', outN_add (show (expandUOf vs c B _).Nodup from hnd.filter _)
    (fun _ => hR.mem_Overt) (fun _ => hRel.mem_Overt) (expand_H1 hvs hR hBΩ hI hπ htopB)
    (expand_H2 hvs hR hI _)⟩

/-- **Expanding a blossom.** On a state with the invariants and an admissible tree, an inner
blossom `B` of weight `0`, the arrays after `expand` represent the step
`Edmonds.Blossom.Step.expand`, keep the invariants, and make the vertices of the outer
sub-nodes of the path outer. -/
theorem expand_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {B : Finset V}
    (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) (hz : c.z B = 0) :
    Rel E w (expand E w vs c B) ∧ Step E w c.abs (expand E w vs c B).abs ∧
      outN (expand E w vs c B).abs + (expandU vs c B).length = outN c.abs := by
  have hO : c.O.Nonempty := ⟨_, hr⟩
  obtain ⟨rk, hT⟩ := hR.tree hO
  have hv := hR.valid hr hxr
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  have hBr : B ≠ c.top c.r := fun h => hR.inv.OI B (by rw [h]; exact hr) hI
  obtain ⟨q, W, hq, hWB, hWs, hWt⟩ := expand_walk hvs hnd hR hT hI
  have hent : (c.par B).2 ∈ B := hT.mem B (Or.inr hI) hBr
  obtain ⟨hαn, hαC, hfit⟩ := expand_idx hR hBΩ hent
  obtain ⟨hπ, hπinj, hπ0, hπend, hps, hpt, hpedge, hpalt⟩ := cycPath_spec wf hBΩ hfit hαn
  obtain ⟨β, hβC, hcov⟩ := exists_base_step wf hR.inv.matching hBΩ hfit fun i hi =>
    exists_base hE wf hR.inv.matching hR.inv.fits _ (wf.node B hBΩ i hi)
  have hpe : ∀ t < 2 * cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1,
      s(cycPathSrc (c.cyc B) (expandIdx c B).2 (expandIdx c B).1 t,
        cycPathTgt (c.cyc B) (expandIdx c B).2 (expandIdx c B).1 t) ∈ E := fun t ht => by
    obtain ⟨i, hi, he⟩ := hpedge t ht; rw [he]; exact wf.edge_mem B hBΩ i hi
  have hptT : ∀ t < 2 * cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1,
      Tight w c.abs s(cycPathSrc (c.cyc B) (expandIdx c B).2 (expandIdx c B).1 t,
        cycPathTgt (c.cyc B) (expandIdx c B).2 (expandIdx c B).1 t) := fun t ht => by
    obtain ⟨i, hi, he⟩ := hpedge t ht; rw [he]; exact wf.edge_T B hBΩ i hi
  have hend : ∀ e ∈ c.abs.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B →
      u ∈ (c.cyc B).C (cycPathIdx (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1
        (2 * cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1)) := by
    intro e he u hue huB hout
    rw [hπend, ext_eq_base hR.inv.matching hcov he hue huB hout]; exact hβC
  have hπ0' : (c.par B).2 ∈ (c.cyc B).C
      (cycPathIdx (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1 0) := by
    rw [hπ0]; exact hαC
  have hstep := Step.expand hv hBΩ hI hz q W hq hWB hWs _ _ _ _ hπ hπinj (by rw [hWt]; exact hπ0')
    hps hpt hpe hptT hpalt hend
  exact expand_assemble hE hvs hnd hR hr hBΩ hI hz hπ hπinj hπ0' hps hpt hpe hptT hpalt hend hstep

end Spec

end Impl

end Blossom

end Edmonds
