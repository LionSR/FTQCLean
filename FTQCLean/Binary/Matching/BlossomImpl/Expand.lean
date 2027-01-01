/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BlossomImpl.Chain
import FTQCLean.Binary.Matching.BlossomImpl.Outer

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

variable {V : Type} [DecidableEq V]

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

theorem expand_H3 {c : Conc V} (hR : Rel E w c) {B : Finset V} (hBΩ : B ∈ c.Ω)
    (hI : B ∈ c.I) {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (htopC : ∀ i < (c.cyc B).n, ∀ u ∈ (c.cyc B).C i,
      (expandBase c B m π ps pt).top u = (c.cyc B).C i)
    (htopB : ∀ u, u ∉ B → (expandBase c B m π ps pt).top u = c.top u) :
    ∀ X ∈ c.O, X ∈ (expandBase c B m π ps pt).O → ∀ a',
      (expandBase c B m π ps pt).top a' = X ↔ c.top a' = X := by
  have hBS : B ∈ c.S := hR.inv.I_sub hI
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  intro X hXO _ a'
  by_cases ha : a' ∈ B
  · obtain ⟨i, hi, hai⟩ := wf.exists_idx hBΩ ha
    rw [htopC i hi a' hai, hR.top_eq hBS ha]
    constructor
    · intro h; exact absurd (h ▸ hR.inv.O_sub hXO) (cyc_C_notMem_S hR hBΩ hBS hi)
    · intro h; exact absurd (h ▸ hXO) fun h' => hR.inv.OI _ h' hI
  · rw [htopB _ ha]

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
    (expand_H3 hR hBΩ hI htopC htopB) ?_ (hR.slack hO)
  rintro X hX hXO v - - - a' ⟨-, ha, haU⟩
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
          (expandUOf vs c B (expandBase c B m π ps pt)).length = outN c.abs ∧
      ((expandBase c B m π ps pt).O \ c.O).card ≤
        (expandUOf vs c B (expandBase c B m π ps pt)).length := by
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
    (expand_H2 hvs hR hI _), card_sdiff_O_le (fun X hX => hRel.exists_top_eq (hRel.inv.O_sub hX))
    (expand_H1 hvs hR hBΩ hI hπ htopB) (expand_H3 hR hBΩ hI htopC htopB) subset_union_left⟩

/-- **Expanding a blossom.** On a state with the invariants and an admissible tree, an inner
blossom `B` of weight `0`, the arrays after `expand` represent the step
`Edmonds.Blossom.Step.expand`, keep the invariants, and make the vertices of the outer
sub-nodes of the path outer. -/
theorem expand_spec (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) {c : Conc V}
    (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {B : Finset V}
    (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) (hz : c.z B = 0) :
    Rel E w (expand E w vs c B) ∧ Step E w c.abs (expand E w vs c B).abs ∧
      outN (expand E w vs c B).abs + (expandU vs c B).length = outN c.abs ∧
      ((expandBase c B (expandPath c B).1 (expandPath c B).2.1 (expandPath c B).2.2.1
        (expandPath c B).2.2.2).O \ c.O).card ≤ (expandU vs c B).length := by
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
    exists_erase_subset wf hR.inv.matching hR.inv.fits _ (wf.node B hBΩ i hi)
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

/-! ### Expanding with its operation count -/

section Costed

open Costed

/-- The test of the first scan of `expandIdx`: the membership of a vertex in a sub-node, one
operation for each of its vertices. -/
def expandTest1C (cy : Cyc V) (x : V) (i : ℕ) : Costed Bool := do
  let X ← op (cy.C i)
  mem x X

/-- The test of the second scan of `expandIdx`: neither cycle edge at a sub-node is matched. -/
def expandTest2C (c : Conc V) (cy : Cyc V) (i : ℕ) : Costed Bool := do
  let ip ← op (prv cy.n i)
  let a1 ← op (cy.a ip)
  let b1 ← op (cy.b ip)
  let m1 ← op (c.mate a1)
  let e1 ← op (decide (m1 ≠ some b1))
  let a2 ← op (cy.a i)
  let b2 ← op (cy.b i)
  let m2 ← op (c.mate a2)
  let e2 ← op (decide (m2 ≠ some b2))
  op (e1 && e2)

/-- `expandIdx` with its operation count: two scans of the cycle. -/
def expandIdxC (c : Conc V) (B : Finset V) : Costed (ℕ × ℕ) := do
  let cy ← op (c.cyc B)
  let p ← op (c.par B)
  let o1 ← findC (expandTest1C cy p.2) (List.range cy.n)
  let o2 ← findC (expandTest2C c cy) (List.range cy.n)
  let α ← op (o1.getD 0)
  let j ← op (o2.getD 0)
  pure (α, j)

/-- An index of the even path through a blossom, `ev` the parity of the distance. -/
def cycPathIdxC (n α : ℕ) (ev : Bool) (t : ℕ) : Costed ℕ :=
  if ev then do
    let le ← op (decide (t ≤ α))
    if le then op (α - t) else do
      let s ← op (α + n)
      op (s - t)
  else do
    let s ← op (α + t)
    let lt ← op (decide (s < n))
    if lt then pure s else op (s - n)

/-- An end of an edge of the even path, read from the array `π` of its indices. -/
def cycPathEndC (π : ℕ → ℕ) (ev : Bool) (f g : ℕ → V) (t : ℕ) : Costed V :=
  if ev then do
    let i ← op (π (t + 1))
    op (f i)
  else do
    let i ← op (π t)
    op (g i)

/-- The half-length of the even path and the parity of the distance from `j` to `α`. -/
def pathLenC (n j α : ℕ) : Costed (ℕ × Bool) := do
  let s1 ← op (α + n)
  let s2 ← op (s1 - j)
  let d ← op (s2 % n)
  let ev ← op (decide (Even d))
  let m ← if ev then op (d / 2) else do
    let s ← op (n - d)
    op (s / 2)
  pure (m, ev)

/-- The arrays of the indices and of the ends of the edges of the even path. -/
def pathArrC (cy : Cyc V) (α m : ℕ) (ev : Bool) : Costed ((ℕ → ℕ) × (ℕ → V) × (ℕ → V)) := do
  let π ← tab (List.range (2 * m + 1)) (cycPathIdxC cy.n α ev)
  let ps ← tab (List.range (2 * m)) (cycPathEndC π ev cy.b cy.a)
  let pt ← tab (List.range (2 * m)) (cycPathEndC π ev cy.a cy.b)
  pure (π, ps, pt)

/-- `expandPath` from the two indices. -/
def expandPathC (cy : Cyc V) (j α : ℕ) : Costed (ℕ × (ℕ → ℕ) × (ℕ → V) × (ℕ → V)) := do
  let q ← pathLenC cy.n j α
  let r ← pathArrC cy α q.1 q.2
  pure (q.1, r)

/-- The parent edges after the expansion: one write at the node of each position of the path,
from the last position to the first. -/
def expandParC (c : Conc V) (B : Finset V) (cy : Cyc V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) :
    Costed (Finset V → V × V) :=
  foldlC (fun g t => do
    let i ← op (π t)
    let X ← op (cy.C i)
    let z ← op (decide (t = 0))
    let e ← if z then op (c.par B) else do
      let a ← op (ps (t - 1))
      let b ← op (pt (t - 1))
      pure (a, b)
    op (Function.update g X e)) (List.range (2 * m + 1)).reverse c.par

/-- The new stack of a vertex: `B` popped if it is on top. -/
def expandStkC (c : Conc V) (B : Finset V) (v : V) : Costed (List (Finset V)) := do
  let t ← op (c.top v)
  let e ← op (decide (t = B))
  let s ← op (c.stk v)
  if e then op s.tail else pure s

/-- `expandBase` with its operation count. -/
def expandBaseC (c : Conc V) (B : Finset V) (cy : Cyc V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) :
    Costed (Conc V) := do
  let Ω' ← op (c.Ω.erase B)
  let S1 ← op (c.S.erase B)
  let S' ← union S1 (cycNodes cy)
  let O' ← union c.O (((range (2 * m + 1)).filter Odd).image fun t => cy.C (π t))
  let I1 ← op (c.I.erase B)
  let I' ← union I1 (((range (2 * m + 1)).filter Even).image fun t => cy.C (π t))
  let stk' ← tab vs (expandStkC c B)
  let par' ← expandParC c B cy m π ps pt
  pure { c with Ω := Ω', S := S', O := O', I := I', stk := stk', par := par' }

/-- The test for a new outer vertex of an expansion. -/
def expandUTest (c : Conc V) (B : Finset V) (c1 : Conc V) (v : V) : Costed Bool := do
  let t ← op (c.top v)
  let e ← op (decide (t = B))
  let t1 ← op (c1.top v)
  let bO ← op (decide (t1 ∈ c1.O))
  op (e && bO)

/-- `expand` with its operation count. -/
def expandC (c : Conc V) (B : Finset V) : Costed (Conc V) := do
  let p ← expandIdxC c B
  let cy ← op (c.cyc B)
  let q ← expandPathC cy p.2 p.1
  let c1 ← expandBaseC vs c B cy q.1 q.2.1 q.2.2.1 q.2.2.2
  let Ul ← filterC (expandUTest c B c1) vs
  let N ← sdiff c1.O c.O
  addOuterC E w c c1 vs Ul N fun _ _ => op none

variable {E w vs}

theorem expandIdxC_val (c : Conc V) (B : Finset V) : (expandIdxC c B).val = expandIdx c B := by
  simp [expandIdxC, expandIdx, expandTest1C, expandTest2C]
  rfl

theorem pathLenC_val (n j α : ℕ) :
    (pathLenC n j α).val = (cycPathLen n j α, decide (Even (off n j α))) := by
  have hd : (α + n - j) % n = off n j α := rfl
  by_cases he : Even (off n j α) <;> simp [pathLenC, cycPathLen, hd, he]

theorem pathLenC_cost_le (n j α : ℕ) : (pathLenC n j α).cost ≤ 6 := by
  simp only [pathLenC, bind_cost, op_cost]
  split <;> simp

theorem expandPathC_val (c : Conc V) (B : Finset V) :
    (expandPathC (c.cyc B) (expandIdx c B).2 (expandIdx c B).1).val = expandPath c B := by
  simp only [expandPathC, pathArrC, bind_val, pure_val, tab_val, pathLenC_val, expandPath]
  generalize (expandIdx c B).2 = j
  generalize (expandIdx c B).1 = α
  generalize (c.cyc B) = cy
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext t
    by_cases he : Even (off cy.n j α)
    · by_cases ht : t ≤ α <;> simp [cycPathIdxC, cycPathIdx, he, ht]
    · by_cases ht : α + t < cy.n <;> simp [cycPathIdxC, cycPathIdx, he, ht]
  · funext t
    by_cases he : Even (off cy.n j α)
    · simp only [cycPathEndC, cycPathSrc, he, decide_true, ↓reduceIte, bind_val, op_val]
      congr 1
      by_cases ht : t + 1 ≤ α <;> simp [cycPathIdxC, cycPathIdx, he, ht]
    · simp only [cycPathEndC, cycPathSrc, he, decide_false, Bool.false_eq_true, ↓reduceIte,
        bind_val, op_val]
      congr 1
      by_cases ht : α + t < cy.n <;> simp [cycPathIdxC, cycPathIdx, he, ht]
  · funext t
    by_cases he : Even (off cy.n j α)
    · simp only [cycPathEndC, cycPathTgt, he, decide_true, ↓reduceIte, bind_val, op_val]
      congr 1
      by_cases ht : t + 1 ≤ α <;> simp [cycPathIdxC, cycPathIdx, he, ht]
    · simp only [cycPathEndC, cycPathTgt, he, decide_false, Bool.false_eq_true, ↓reduceIte,
        bind_val, op_val]
      congr 1
      by_cases ht : α + t < cy.n <;> simp [cycPathIdxC, cycPathIdx, he, ht]

omit [DecidableEq V] in
theorem pathArrC_cost_le (cy : Cyc V) (α m : ℕ) (ev : Bool) :
    (pathArrC cy α m ev).cost ≤ 20 * m + 4 := by
  have h1 := tab_cost_le (List.range (2 * m + 1)) (cycPathIdxC cy.n α ev) (k := 3) fun t _ => by
    unfold cycPathIdxC
    split
    · simp only [bind_cost, op_cost]
      split <;> simp
    · simp only [bind_cost, op_cost]
      split <;> simp
  have hE : ∀ (π : ℕ → ℕ) (f g : ℕ → V) t, (cycPathEndC π ev f g t).cost ≤ 2 := by
    intro π f g t
    unfold cycPathEndC
    split <;> simp
  have h2 := tab_cost_le (List.range (2 * m))
    (cycPathEndC (tab (List.range (2 * m + 1)) (cycPathIdxC cy.n α ev)).val ev cy.b cy.a)
    (k := 2) fun t _ => hE _ _ _ t
  have h3 := tab_cost_le (List.range (2 * m))
    (cycPathEndC (tab (List.range (2 * m + 1)) (cycPathIdxC cy.n α ev)).val ev cy.a cy.b)
    (k := 2) fun t _ => hE _ _ _ t
  simp only [List.length_range] at h1 h2 h3
  simp only [pathArrC, bind_cost, pure_cost]
  omega

omit [DecidableEq V] in
theorem expandPathC_cost_le (cy : Cyc V) (j α : ℕ) :
    (expandPathC cy j α).cost ≤ 20 * cycPathLen cy.n j α + 10 := by
  have h1 := pathLenC_cost_le cy.n j α
  have h2 := pathArrC_cost_le cy α (pathLenC cy.n j α).val.1 (pathLenC cy.n j α).val.2
  simp only [pathLenC_val] at h2
  simp only [expandPathC, bind_cost, pure_cost, pathLenC_val] at h1 ⊢
  omega

theorem foldl_update_reverse {β : Type} [DecidableEq β] {γ : Type} (key : ℕ → β) (val : ℕ → γ)
    (l : List ℕ) (g0 : β → γ) (X : β) :
    (l.reverse.foldl (fun g t => Function.update g (key t) (val t)) g0) X =
      match l.find? (fun t => key t = X) with
      | some t => val t
      | none => g0 X := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases h : key a = X
    · subst h
      simp
    · rw [Function.update_of_ne (Ne.symm h), ih]
      simp [h]

theorem expandParC_val (c : Conc V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) :
    (expandParC c B (c.cyc B) m π ps pt).val = expandPar c B m π ps pt := by
  funext X
  have h := foldl_update_reverse (fun t => (c.cyc B).C (π t))
    (fun t => if t = 0 then c.par B else (ps (t - 1), pt (t - 1))) (List.range (2 * m + 1))
    c.par X
  have e : (expandParC c B (c.cyc B) m π ps pt).val =
      (List.range (2 * m + 1)).reverse.foldl (fun g t => Function.update g ((c.cyc B).C (π t))
        (if t = 0 then c.par B else (ps (t - 1), pt (t - 1)))) c.par := by
    simp only [expandParC, foldlC_val, bind_val, op_val]
    congr 1
    funext g t
    by_cases ht : t = 0 <;> simp [ht]
  rw [e, h, expandPar, pathPos]
  rcases hf : (List.range (2 * m + 1)).find? (fun t => decide ((c.cyc B).C (π t) = X)) with
    _ | t
  · rfl
  · rcases t with _ | t <;> simp

theorem expandBaseC_val (c : Conc V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V) :
    (expandBaseC vs c B (c.cyc B) m π ps pt).val = expandBase c B m π ps pt := by
  simp only [expandBaseC, bind_val, op_val, Costed.union_val, tab_val, pure_val, expandParC_val,
    expandBase]
  congr 1
  funext v
  by_cases h : c.top v = B <;> simp [expandStkC, h]

theorem expandUTest_filter (c : Conc V) (B : Finset V) (c1 : Conc V) :
    (filterC (expandUTest c B c1) vs).val = expandUOf vs c B c1 := by
  simp only [filterC_val, expandUOf]
  congr 1

theorem expandC_val (c : Conc V) (B : Finset V) : (expandC E w vs c B).val = expand E w vs c B := by
  simp only [expandC, bind_val, op_val, expandIdxC_val, expandPathC_val, Costed.sdiff_val]
  rw [expandBaseC_val, expandUTest_filter,
    addOuterC_val (base := fun _ _ => none) rfl fun _ _ => rfl]
  rfl

theorem cycPathLen_le {n j α : ℕ} (hn : 0 < n) : cycPathLen n j α ≤ n := by
  have : off n j α < n := Nat.mod_lt _ hn
  unfold cycPathLen
  split_ifs <;> omega

theorem expandBaseC_cost_le (c : Conc V) (B : Finset V) (cy : Cyc V) (m : ℕ) (π : ℕ → ℕ)
    (ps pt : ℕ → V) :
    (expandBaseC vs c B cy m π ps pt).cost ≤ cy.n + 18 * m + 5 * vs.length + 12 := by
  have h1 := tab_cost_le vs (expandStkC c B) (k := 4) fun v _ => by
    simp only [expandStkC, bind_cost, op_cost]
    split <;> simp
  have h2 := foldlC_cost_le (fun g t => (do
    let i ← op (π t)
    let X ← op (cy.C i)
    let z ← op (decide (t = 0))
    let e ← if z then op (c.par B) else do
      let a ← op (ps (t - 1))
      let b ← op (pt (t - 1))
      pure (a, b)
    op (Function.update g X e) : Costed (Finset V → V × V))) (l := (List.range (2 * m + 1)).reverse)
    (k := 6) (fun g t _ => by
      simp only [bind_cost, op_cost]
      split <;> simp) c.par
  have h3 : (cycNodes cy).card ≤ cy.n := card_image_le.trans (card_range _).le
  have h4 : (((range (2 * m + 1)).filter Odd).image fun t => cy.C (π t)).card ≤ 2 * m + 1 :=
    card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)
  have h5 : (((range (2 * m + 1)).filter Even).image fun t => cy.C (π t)).card ≤ 2 * m + 1 :=
    card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)
  simp only [List.length_reverse, List.length_range] at h2
  simp only [expandBaseC, expandParC, bind_cost, op_cost, union_cost, pure_cost]
  omega

theorem expandC_cost_le [Fintype V] (hE : Loopless E) (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    {c : Conc V} (hR : Rel E w c) (hr : c.top c.r ∈ c.O) (hxr : 0 < c.x c.r) {B : Finset V}
    (hBΩ : B ∈ c.Ω) (hI : B ∈ c.I) (hz : c.z B = 0) :
    (expandC E w vs c B).cost ≤ 400 * vs.length * ((expandU vs c B).length + 1) := by
  have wf : WF E (Tight w c.abs) c.Ω c.cyc := hR.inv.wf
  obtain ⟨-, -, -, hk⟩ := expand_spec hE hvs hnd hR hr hxr hBΩ hI hz
  have hn1 : 1 ≤ vs.length := List.length_pos_of_mem (hvs c.r)
  have hV := card_le_length hvs
  have hO := hR.card_O_le hvs
  have hsum := sum_card_C wf hBΩ
  have hncB := n_le_card wf hBΩ
  have hB : B.card ≤ vs.length := (card_le_univ B).trans hV
  have hn0 : 0 < (c.cyc B).n := wf.n_pos hBΩ
  have e1 : (expandIdxC c B).cost ≤ 15 * vs.length + 4 := by
    have h1 := findC_cost_le_sum (expandTest1C (c.cyc B) (c.par B).2)
      (l := List.range (c.cyc B).n) (g := fun i => ((c.cyc B).C i).card + 2)
      fun i _ => by simp only [expandTest1C, bind_cost, op_cost, Costed.mem_cost, op_val]; omega
    have h2 := findC_cost_le (expandTest2C c (c.cyc B)) (l := List.range (c.cyc B).n) (k := 10)
      fun i _ => by simp [expandTest2C]
    rw [sum_map_range] at h1
    simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, hsum,
      List.length_range] at h1 h2
    simp only [expandIdxC, bind_cost, op_cost, op_val, pure_cost]
    omega
  have e2 := expandPathC_cost_le (c.cyc B) (expandIdx c B).2 (expandIdx c B).1
  have hm : cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1 ≤ vs.length :=
    (cycPathLen_le hn0).trans (hncB.trans hB)
  simp only [expandC, bind_cost, op_cost, op_val, expandIdxC_val, expandPathC_val,
    Costed.sdiff_cost, Costed.sdiff_val, expandBaseC_val, expandUTest_filter]
  set P := expandPath c B with hP
  set c1 := expandBase c B P.1 P.2.1 P.2.2.1 P.2.2.2
  set u := (expandU vs c B).length
  have hP1 : P.1 = cycPathLen (c.cyc B).n (expandIdx c B).2 (expandIdx c B).1 := rfl
  have e3 := expandBaseC_cost_le (vs := vs) c B (c.cyc B) P.1 P.2.1 P.2.2.1 P.2.2.2
  have e4 := filterC_cost_le (expandUTest c B c1) (l := vs) (k := 5) fun _ _ => by
    simp [expandUTest]
  have hU : (expandUOf vs c B c1).length = u := rfl
  have e5 := addOuterC_cost_le (E := E) (w := w) (c := c) (c1 := c1) (vs := vs)
    (Ul := expandUOf vs c B c1) (N := c1.O \ c.O) (baseC := fun _ _ => op none) (u := u)
    (k := u) (kb := 1) rfl hU.le hO hk fun _ _ => le_refl 1
  have f : u ≤ vs.length * u := Nat.le_mul_of_pos_left u hn1
  linarith

end Costed

end Impl

end Blossom

end Edmonds
