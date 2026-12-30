/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.MatchingGraphBlossomRun
import FTQCLean.FT.FowlerCircuit.RepeatedFirstPassage
import FTQCLean.FT.FowlerCircuit.SmallThreshold

/-!
# Costed Edmonds blossom decoders wired directly into Fowler's surface-code circuits

`FTQCLean.FT.FowlerCircuit.BlossomDecoder`, `ResetThreshold`, `RepeatedFirstPassage`, and
`SmallThreshold` prove circuit-level surface-code thresholds for concrete decoders built from
`MatchingGraph.weightedBlossomDecoder`, which wraps the abstract existence theorem
`Blossom.algorithm_correct`.

This file wires the **`O(n³)` costed computable primal-dual blossom implementation**
`Edmonds.Blossom.Impl.run` (via `BoundaryMatching.decodeFullC` and
`MatchingGraph.weightedBlossomRunDecoder`) directly into Fowler's reset (`1206.0800v2`, Fig. 2)
and repeated-measurement (`1009.3686`, Fig. 1) circuits, pairing **every circuit-level threshold
bound** with an **explicit polynomial RAM step-count bound** in `(m, T)`:

* `matchingGraph_runCost_le_poly`, `repeatedGraph_runCost_le_poly`: for any fixed integer weight
  table bounded by `W ≥ 1`, end-to-end decoding (defect extraction, Bellman–Ford shortest paths on
  the subdivided 3D space-time graph, `O(k³)` Edmonds primal-dual blossom matching on `2k` nodes,
  and parent-pointer chain routing) runs in at most
  `7280000 * W² * (T + 2)³ * (m + 2)⁶` elementary RAM operations.
* **Reset circuits (`memoryLaw`)** backed by `Edmonds.Blossom.Impl.run`:
  * unit-weight `blossomRunDecoder` (`W = 1`): `p ≤ 0.0009` (8-step) and `p ≤ 0.00124` (6-step);
  * 3–4 weight `shortBlossomRunDecoder` (`W = 4`): `p ≤ 0.001068` (8-step) and `p ≤ 0.00137`
    (6-step);
  * 12–17 weight `eightStepBlossomRunDecoder` (`W = 17`): `p ≤ 0.001082`;
  * 12–16 weight `sixStepBlossomRunDecoder` (`W = 16`): `p ≤ 0.00141`.
* **Repeated-measurement circuits without ancilla reset (`repeatedLaw`, `1009.3686`, Fig. 1)**
  backed by `Edmonds.Blossom.Impl.run`:
  * unit-weight `repeatedBlossomRunDecoder` (`W = 1`): `p ≤ 1.5 · 10⁻³`;
  * 4–5 weight `repeatedShortBlossomRunDecoder` (`W = 5`): `p ≤ 0.00229` (ion-trap, `1/12`
    subdivided edges);
  * 12–16 weight `repeatedWeightedBlossomRunDecoder` (`W = 16`): `p ≤ 0.00173` (noiseless prep);
  * 52–68 weight `repeatedRegionBlossomRunDecoder` (`W = 68`): `p ≤ 0.001589` (common noisy
    rate), `p ≤ 0.00178` (balanced), `p ≤ 0.00228` (ion-trap);
  * 4–5 / 13–17 weight `reportShortBlossomRunDecoder` / `repeatedMisreportBlossomRunDecoder`:
    `p ≤ 0.00115` / `p ≤ 0.00117` under arbitrary splits between wrong projections and wrong
    reports.

Note on computability: the underlying matching algorithm `BoundaryMatching.decodeFullC`
(`FTQCLean.Binary.BoundaryMatchingRun`) is 100% computable; the `noncomputable` qualifier on the
circuit-level instantiations here is inherited solely from the circuit / matching-graph definitions
(`circuit`, `repeatedCircuit`, `matchingGraph`, `repeatedGraph`), while `Costed` tracks the exact
RAM operation count of `BoundaryMatching.decodeFullC`.

Source: A. G. Fowler, *Proof of finite surface code threshold for matching*, arXiv:1206.0800v2;
D. S. Wang, A. G. Fowler and L. C. L. Hollenberg, arXiv:1009.3686, Fig. 1;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft, §17.2.1–§17.2.2.
-/

open Finset ComposableFT MatchingGraph MatchingGraph.BlossomBridge

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {b : CheckBasis} {m T : ℕ}

/-! ### Patch-graph bridge to `MatchingGraph.weightedBlossomRunDecoder` -/

section PatchRun

variable {Con Obs ι : Type} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} {G : MatchingGraph P Point}

/-- `Costed` `Edmonds.Blossom.Impl.run`-backed weighted decoder on any patch graph. -/
noncomputable def IsPatchGraph.weightedBlossomRunCosted (hG : IsPatchGraph b m T G)
    (n : Exponents) (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (σ : Con → F2) : Costed (ι → F2) :=
  G.weightedBlossomCosted (fun μ => (G.lab μ).elim 1 (lineWeight b m n)) (fun μ h => by
    cases hμ : G.lab μ with
    | none => simp [hμ] at h
    | some e => exact (hG.lineWeight_pos_and_powWeight hn hlong 0 hμ).1) σ

/-- Concrete `Decoder P` backed by `Edmonds.Blossom.Impl.run` on any patch graph. -/
noncomputable def IsPatchGraph.weightedBlossomRunDecoder (hG : IsPatchGraph b m T G)
    (n : Exponents) (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b) :
    Decoder P :=
  G.weightedBlossomRunDecoder (fun μ => (G.lab μ).elim 1 (lineWeight b m n)) (fun μ h => by
    cases hμ : G.lab μ with
    | none => simp [hμ] at h
    | some e => exact (hG.lineWeight_pos_and_powWeight hn hlong 0 hμ).1)

theorem IsPatchGraph.isMinCost_weightedBlossomRunDecoder (hG : IsPatchGraph b m T G)
    (hpos : Function.Injective G.pos) {n : Exponents} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (hG.weightedBlossomRunDecoder n hn hlong).IsMinCost
      (G.linkCost (lineVal b m (powWeight α n))) := by
  refine G.isMinCost_linkCost_weightedBlossomRunDecoder hpos _ hα0 hα1 fun μ e hμ => ?_
  simpa [hμ] using (hG.lineWeight_pos_and_powWeight hn hlong α hμ).2

theorem IsPatchGraph.weightedBlossomRun_firstPassage [DecidableEq ι] (hG : IsPatchGraph b m T G)
    (hpos : Function.Injective G.pos)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q)
    {r : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e)
    {n : Exponents} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {α t : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {A E : Table} (test : Prices b r (powWeight α n) t A E) :
    (hG.weightedBlossomRunDecoder n hn hlong).failProb w ≤
      10 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  classical
  have hd := hG.isMinCost_weightedBlossomRunDecoder hpos hn hlong hα hα1
  rw [hd.1.failProb_eq_failProb]
  exact hG.failProb_firstPassage hw hr (powWeight_nonneg hα.le n)
    (powWeight_le_one hα.le hα1.le n) (fun k s hk => powWeight_pos hα (hn k s hk))
    (hlong.imp_left fun h s => powWeight_pos hα (h s)) hrate test hd

theorem IsPatchGraph.lineWeight_le_of_le (hG : IsPatchGraph b m T G)
    {n : Exponents} {W : ℕ} (hW : ∀ k s, n k s ≤ W) {μ : ι} {e : Sym2 Point}
    (hμ : G.lab μ = some e) : lineWeight b m n e ≤ W := by
  induction e with
  | _ u v =>
    have hdir := hG.dir μ u v hμ
    obtain ⟨k, hk⟩ : ∃ k, v - u = LineKind.dir b k ∨ v - u = -LineKind.dir b k := by
      rcases mem_union.1 hdir with h | h <;> obtain ⟨k, -, hk⟩ := mem_image.1 h
      · exact ⟨k, Or.inl hk.symm⟩
      · exact ⟨k, Or.inr hk.symm⟩
    have h1 := lineWeight_add (b := b) (m := m) n u hk
    rw [add_sub_cancel] at h1
    rw [h1]
    split_ifs
    · exact hW k _
    · exact Nat.zero_le W

end PatchRun

/-! ### Explicit polynomial graph sizes and RAM step bounds in `(m, T)` -/

section SizeAndCost

/-- The number of detectors is `(T + 2) * m * (m + 1)`. -/
theorem card_det_eq (m T : ℕ) : Fintype.card (Det m T) = (T + 2) * m * (m + 1) := by
  simp [Det, mul_assoc]

/-- The single-round qubit count is `(2 m + 1)²`. -/
theorem card_qubit_zero_eq (m : ℕ) : Fintype.card (Qubit m 0) = (2 * m + 1) ^ 2 := by
  have heq : Qubit m 0 ≃
      ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) ⊕
        ((Fin 1 × Fin (m + 1) × Fin m) ⊕ (Fin 1 × Fin m × Fin (m + 1))) :=
    { toFun := fun q => match q with
        | .h X Y => Sum.inl (Sum.inl (X, Y))
        | .v i Y => Sum.inl (Sum.inr (i, Y))
        | .xa r X Y => Sum.inr (Sum.inl (r, X, Y))
        | .za r i Y => Sum.inr (Sum.inr (r, i, Y))
      invFun := fun s => match s with
        | Sum.inl (Sum.inl (X, Y)) => .h X Y
        | Sum.inl (Sum.inr (i, Y)) => .v i Y
        | Sum.inr (Sum.inl (r, X, Y)) => .xa r X Y
        | Sum.inr (Sum.inr (r, i, Y)) => .za r i Y
      left_inv := fun q => by cases q <;> rfl
      right_inv := fun s => by rcases s with (⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl }
  rw [Fintype.card_congr heq]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

open Classical in
private theorem card_baseVert_le_box {Obs ι : Type} [Fintype Obs] [Fintype ι]
    {P : DistProblem (Det m T) Obs ι} {G : MatchingGraph P Point}
    (hpos : G.pos = detPos)
    (hbox : ∀ μ e, G.lab μ = some e → ∀ x ∈ e,
      (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m) :
    Fintype.card (BaseVert G) ≤ (T + 2) * (m + 2) * (m + 1) := by
  have hmem : ∀ v : BaseVert G,
      (0 ≤ v.val.1 ∧ v.val.1 ≤ T + 1) ∧
      (0 ≤ v.val.2.1 ∧ v.val.2.1 ≤ m + 1) ∧
      0 ≤ v.val.2.2 ∧ v.val.2.2 ≤ m := by
    intro v
    have hv := v.property
    simp only [vertSet, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at hv
    rcases hv with ⟨d, hd⟩ | ⟨μ, e, he, hve⟩
    · have hd' : detPos d = v.val := hpos ▸ hd
      rw [← hd']
      have h1 := d.1.isLt
      have h2 := d.2.1.isLt
      have h3 := d.2.2.isLt
      simp only [detPos]
      omega
    · exact hbox μ e (by simpa using he) v.val
        ((@Sym2.mem_toFinset _ (Classical.decEq _) _ _).mp hve)
  let emb : BaseVert G ↪ Fin (T + 2) × Fin (m + 2) × Fin (m + 1) :=
    ⟨fun v => (⟨v.val.1.toNat, by have := (hmem v).1; omega⟩,
      ⟨v.val.2.1.toNat, by have := (hmem v).2.1; omega⟩,
      ⟨v.val.2.2.toNat, by have := (hmem v).2.2; omega⟩), by
      intro u v heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      have hu := hmem u
      have hv := hmem v
      apply Subtype.ext
      apply Prod.ext
      · omega
      · apply Prod.ext <;> omega⟩
  calc Fintype.card (BaseVert G) ≤ Fintype.card (Fin (T + 2) × Fin (m + 2) × Fin (m + 1)) :=
        Fintype.card_le_of_injective emb emb.injective
    _ = (T + 2) * (m + 2) * (m + 1) := by simp [mul_assoc]

/-- The base vertices of `matchingGraph b m T` lie in `[0, T + 1] × [0, m + 1] × [0, m]`. -/
theorem card_baseVert_matchingGraph_le (b : CheckBasis) (m T : ℕ) :
    Fintype.card (BaseVert (matchingGraph b m T)) ≤ (T + 2) * (m + 2) * (m + 1) :=
  card_baseVert_le_box rfl fun _ _ he _ hx => by
    obtain ⟨_, -, hlink⟩ := Option.bind_eq_some_iff.mp he
    exact mem_box_of_link hlink hx

/-- The base vertices of `repeatedGraph b m T S` lie in `[0, T + 1] × [0, m + 1] × [0, m]`. -/
theorem card_baseVert_repeatedGraph_le (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) :
    Fintype.card (BaseVert (repeatedGraph b m T S)) ≤ (T + 2) * (m + 2) * (m + 1) :=
  card_baseVert_le_box rfl fun _ _ he _ hx => mem_box_of_repeatedLab he hx

/-- Representative qubit of a `TimedOp`, always lying in its support. -/
private def opRep {q : Type} : TimedOp q → q
  | .prep _ x | .idle x | .had x | .meas _ x | .cnot x _ => x

private theorem opRep_mem_support {q : Type} [DecidableEq q] (op : TimedOp q) :
    opRep op ∈ op.support := by
  cases op <;> simp [opRep, TimedOp.support]

private theorem hasOp_present_opRep {n : ℕ} {op : TimedOp (Qubit m T)}
    (hop : HasOp b n op) : Present n (opRep op) := by
  cases op with
  | prep b' q =>
    cases q with
    | h _ _ | v _ _ => trivial
    | xa r _ _ | za r _ _ =>
      simp only [HasOp] at hop
      simp only [opRep, Present]; omega
  | idle q =>
    cases q with
    | h _ _ | v _ _ => trivial
    | xa r _ _ | za r _ _ =>
      simp only [HasOp, Waits] at hop
      simp only [opRep, Present]; omega
  | had q =>
    cases q with
    | xa r _ _ =>
      simp only [HasOp] at hop
      simp only [opRep, Present]; omega
    | _ => exact hop.elim
  | meas b' q =>
    cases q with
    | h _ _ | v _ _ => trivial
    | xa r _ _ | za r _ _ =>
      simp only [HasOp, IsMeasured] at hop
      simp only [opRep, Present]; omega
  | cnot c t =>
    cases c with
    | h _ _ | v _ _ => trivial
    | xa r _ _ =>
      cases t <;> simp only [HasOp, HasCNOT] at hop
      · simp only [opRep, Present]; omega
      · simp only [opRep, Present]; omega
    | za r _ _ =>
      cases t <;> exact False.elim hop

private def collapseQubit : Qubit m T → Qubit m 0
  | .h X Y => .h X Y
  | .v i Y => .v i Y
  | .xa _ X Y => .xa 0 X Y
  | .za _ i Y => .za 0 i Y

private theorem collapseQubit_injOn_present (n : ℕ) :
    Set.InjOn (collapseQubit (m := m) (T := T)) {q | Present n q} := by
  intro q₁ hq₁ q₂ hq₂ heq
  cases q₁ <;> cases q₂ <;> simp only [collapseQubit] at heq <;>
    simp only [Set.mem_ofPred_eq, Present] at hq₁ hq₂
  all_goals cases heq
  · rfl
  · rfl
  · congr 1; exact Fin.ext (by omega)
  · congr 1; exact Fin.ext (by omega)

private theorem card_circuit_ops_le (b : CheckBasis) (m T : ℕ) (n : ℕ) :
    ((circuit b m T).ops n).card ≤ (2 * m + 1) ^ 2 := by
  rw [← card_qubit_zero_eq m]
  refine Finset.card_le_card_of_injOn (fun op => collapseQubit (opRep op))
    (fun _ _ => mem_univ _) ?_
  intro op₁ h₁ op₂ h₂ heq
  have hop₁ : HasOp b n op₁ := (mem_ops.mp h₁)
  have hop₂ : HasOp b n op₂ := (mem_ops.mp h₂)
  have hrep : opRep op₁ = opRep op₂ :=
    collapseQubit_injOn_present n (hasOp_present_opRep hop₁) (hasOp_present_opRep hop₂) heq
  exact hop₁.eq_of_mem_support hop₂ (opRep_mem_support op₁) (hrep ▸ opRep_mem_support op₂)

private theorem card_repeatedCircuit_ops_le (b : CheckBasis) (m T : ℕ) (n : ℕ) :
    ((repeatedCircuit b m T).ops n).card ≤ (2 * m + 1) ^ 2 := by
  rw [← card_qubit_zero_eq m]
  refine Finset.card_le_card_of_injOn opRep (fun _ _ => mem_univ _) ?_
  intro op₁ h₁ op₂ h₂ heq
  exact (mem_repeatedCircuit_ops.mp h₁).eq_of_mem_support (mem_repeatedCircuit_ops.mp h₂)
    (opRep_mem_support op₁) (heq ▸ opRep_mem_support op₂)

private theorem card_timedMech_active_le {q : Type} [Fintype q] [DecidableEq q]
    (C : TimedCircuit q) {K : ℕ} (hK : ∀ n : Fin C.N, (C.ops n).card ≤ K) :
    (univ.filter fun μ : C.Mech => μ.2.1 ∈ C.ops μ.1).card ≤ 16 * C.N * K := by
  classical
  have hcard : (univ.filter fun μ : C.Mech => μ.2.1 ∈ C.ops μ.1).card =
      ∑ n : Fin C.N, ∑ _op ∈ C.ops n, Fintype.card ((F2 × F2) × (F2 × F2)) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun n _ => ?_
    rw [Fintype.sum_prod_type]
    calc ∑ op : TimedOp q, ∑ _P : (F2 × F2) × (F2 × F2), (if op ∈ C.ops n then 1 else 0)
        = ∑ op : TimedOp q, if op ∈ C.ops n then Fintype.card ((F2 × F2) × (F2 × F2)) else 0 := by
          refine sum_congr rfl fun op _ => ?_
          by_cases h : op ∈ C.ops n <;> simp [h]
      _ = ∑ _op ∈ C.ops n, Fintype.card ((F2 × F2) × (F2 × F2)) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h16 : Fintype.card ((F2 × F2) × (F2 × F2)) = 16 := by decide
  rw [hcard]
  calc ∑ n : Fin C.N, ∑ _op ∈ C.ops n, Fintype.card ((F2 × F2) × (F2 × F2))
      = ∑ n : Fin C.N, (C.ops n).card * 16 := by simp [h16]
    _ ≤ ∑ _n : Fin C.N, K * 16 := sum_le_sum fun n _ => Nat.mul_le_mul_right 16 (hK n)
    _ = 16 * C.N * K := by simp; ring

/-- The base edges (active linked faults) of `matchingGraph b m T` number at most
`128 (T + 1) (2 m + 1)²`. -/
theorem card_baseEdge_matchingGraph_le (b : CheckBasis) (m T : ℕ) :
    Fintype.card (BaseEdge (matchingGraph b m T)) ≤ 128 * (T + 1) * (2 * m + 1) ^ 2 := by
  classical
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun μ : (circuit b m T).Mech =>
        ((matchingGraph b m T).lab μ).isSome) ⊆
      univ.filter fun μ : (circuit b m T).Mech => μ.2.1 ∈ (circuit b m T).ops μ.1 := by
    intro μ hμ
    simp only [mem_filter, mem_univ, true_and] at hμ ⊢
    by_contra hnot
    have hnone : (circuit b m T).wire (frame b) μ = none := by
      simp [TimedCircuit.wire, hnot]
    simp [matchingGraph, hnone] at hμ
  refine (card_le_card hsub).trans ?_
  have h := card_timedMech_active_le (circuit b m T) (fun n => card_circuit_ops_le b m T n.val)
  simp only [circuit_N] at h
  calc _ ≤ 16 * (8 * T + 8) * (2 * m + 1) ^ 2 := h
    _ = 128 * (T + 1) * (2 * m + 1) ^ 2 := by ring

/-- The base edges (active linked faults and active wrong reports) of `repeatedGraph b m T S`
number at most `136 (T + 1) (2 m + 1)²`. -/
theorem card_baseEdge_repeatedGraph_le (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) :
    Fintype.card (BaseEdge (repeatedGraph b m T S)) ≤ 136 * (T + 1) * (2 * m + 1) ^ 2 := by
  classical
  rw [Fintype.card_subtype]
  let leftActive := univ.filter fun μ : (repeatedCircuit b m T).Mech =>
    μ.2.1 ∈ (repeatedCircuit b m T).ops μ.1
  let rightActive := univ.filter fun s : S =>
    s.val.op ∈ (repeatedCircuit b m T).ops s.val.1
  have hsub : (univ.filter fun μ : (repeatedCircuit b m T).Mech ⊕ S =>
        ((repeatedGraph b m T S).lab μ).isSome) ⊆
      leftActive.image Sum.inl ∪ rightActive.image Sum.inr := by
    intro μ hμ
    simp only [mem_filter, mem_univ, true_and] at hμ
    rcases μ with μ | s
    · refine mem_union_left _ (mem_image.mpr ⟨μ, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
      by_contra hnot
      have hnone : (repeatedCircuit b m T).wire (fun _ _ => b) μ = none := by
        simp [TimedCircuit.wire, hnot]
      simp [repeatedGraph, repeatedLab, hnone] at hμ
    · refine mem_union_right _ (mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
      by_contra hnot
      change (if s.val.op ∈ (repeatedCircuit b m T).ops s.val.1 then
        reportLink b T s.val.1 (s.val.2.2.role b) else none).isSome = true at hμ
      rw [ite_eq_right hnot] at hμ
      cases hμ
  have hleft : leftActive.card ≤ 128 * (T + 1) * (2 * m + 1) ^ 2 := by
    have h := card_timedMech_active_le (repeatedCircuit b m T)
      (fun n => card_repeatedCircuit_ops_le b m T n.val)
    simp only [repeatedCircuit_N] at h
    calc _ ≤ 16 * (8 * T + 8) * (2 * m + 1) ^ 2 := h
      _ = 128 * (T + 1) * (2 * m + 1) ^ 2 := by ring
  have hright : rightActive.card ≤ 8 * (T + 1) * (2 * m + 1) ^ 2 := by
    have hinj : Set.InjOn (fun s : S => (s.val.1, s.val.2.2)) (rightActive : Set S) := by
      intro s₁ h₁ s₂ h₂ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hstep, hq⟩ := heq
      have hstepV : s₁.val.1.val = s₂.val.1.val := congrArg Fin.val hstep
      have hop₁ : RepeatedOp b T s₁.val.1.val (.meas s₁.val.2.1 s₁.val.2.2) :=
        mem_repeatedCircuit_ops.mp (mem_filter.mp h₁).2
      have hop₂ : RepeatedOp b T s₁.val.1.val (.meas s₂.val.2.1 s₁.val.2.2) := by
        rw [hstepV, hq]
        exact mem_repeatedCircuit_ops.mp (mem_filter.mp h₂).2
      have heq_op : TimedOp.meas s₁.val.2.1 s₁.val.2.2 = TimedOp.meas s₂.val.2.1 s₁.val.2.2 :=
        hop₁.eq_of_mem_support hop₂ (q := s₁.val.2.2) (by simp [TimedOp.support])
          (by simp [TimedOp.support])
      have hb_eq : s₁.val.2.1 = s₂.val.2.1 := by injection heq_op
      apply Subtype.ext
      exact Prod.ext hstep (Prod.ext hb_eq hq)
    calc rightActive.card ≤ Fintype.card (Fin (repeatedCircuit b m T).N × Qubit m 0) :=
          Finset.card_le_card_of_injOn (fun s : S => (s.val.1, s.val.2.2))
            (fun _ _ => mem_univ _) hinj
      _ = (8 * T + 8) * (2 * m + 1) ^ 2 := by
          rw [Fintype.card_prod, Fintype.card_fin, repeatedCircuit_N, card_qubit_zero_eq]
      _ = 8 * (T + 1) * (2 * m + 1) ^ 2 := by ring
  calc (univ.filter fun μ => ((repeatedGraph b m T S).lab μ).isSome).card
      ≤ (leftActive.image Sum.inl ∪ rightActive.image Sum.inr).card := card_le_card hsub
    _ ≤ (leftActive.image Sum.inl).card + (rightActive.image Sum.inr).card := card_union_le _ _
    _ ≤ leftActive.card + rightActive.card := Nat.add_le_add card_image_le card_image_le
    _ ≤ 128 * (T + 1) * (2 * m + 1) ^ 2 + 8 * (T + 1) * (2 * m + 1) ^ 2 :=
          Nat.add_le_add hleft hright
    _ = 136 * (T + 1) * (2 * m + 1) ^ 2 := by ring

private theorem patch_runCost_poly_aux {K BV BE W m T : ℕ} (hW : 1 ≤ W)
    (hK : K ≤ (T + 2) * m * (m + 1)) (hBV : BV ≤ (T + 2) * (m + 2) * (m + 1))
    (hBE : BE ≤ 136 * (T + 1) * (2 * m + 1) ^ 2) :
    let nV := BV + (W - 1) * BE
    let nE := W * BE
    160000 * K ^ 3 + 12 * (K + 1) * nV * nE + 2 * K ^ 2 +
      8 * (K + 1) * nV + 11 * K + nE + 5 ≤
      7280000 * W ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 := by
  dsimp only
  set A := (T + 2) * (m + 2) ^ 2
  have hA1 : 1 ≤ A := Nat.mul_pos (by omega) (by positivity)
  have hRHS : 7280000 * W ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 = 7280000 * W ^ 2 * A ^ 3 := by
    dsimp only [A]; ring
  have hKA : K ≤ A := by
    have hm1 : m * (m + 1) ≤ (m + 2) ^ 2 := by nlinarith
    exact hK.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left (T + 2) hm1)
  have hBVA : BV ≤ A := by
    have hm1 : (m + 2) * (m + 1) ≤ (m + 2) ^ 2 := by nlinarith
    exact hBV.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left (T + 2) hm1)
  have hBEA : BE ≤ 544 * A := by
    have hm2 : (2 * m + 1) ^ 2 ≤ 4 * (m + 2) ^ 2 := by nlinarith
    have ht : T + 1 ≤ T + 2 := by omega
    calc BE ≤ 136 * (T + 1) * (2 * m + 1) ^ 2 := hBE
      _ ≤ 136 * (T + 2) * (4 * (m + 2) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 136 ht) hm2
      _ = 544 * A := by ring
  have hnV : BV + (W - 1) * BE ≤ 544 * W * A := by
    have h1 : (W - 1) * BE ≤ (W - 1) * (544 * A) := Nat.mul_le_mul_left _ hBEA
    have h2 : A + (W - 1) * (544 * A) ≤ 544 * W * A := by
      have : (W - 1) * (544 * A) + 544 * A = 544 * W * A := by
        cases W with
        | zero => omega
        | succ w => simp; ring
      omega
    omega
  have hnE : W * BE ≤ 544 * W * A :=
    (Nat.mul_le_mul_left W hBEA).trans (by ring_nf; exact le_rfl)
  have hK1 : K + 1 ≤ 2 * A := by omega
  have hW2 : 1 ≤ W ^ 2 := one_le_pow₀ hW
  have hWle : W ≤ W ^ 2 := le_self_pow₀ hW (by decide)
  have hA2 : A ≤ A ^ 3 := le_self_pow₀ hA1 (by decide)
  have hAsq : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right hA1 (by decide)
  have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
  have t1 : 160000 * K ^ 3 ≤ 160000 * W ^ 2 * A ^ 3 := by
    calc 160000 * K ^ 3 ≤ 160000 * A ^ 3 := by gcongr
      _ = 160000 * 1 * A ^ 3 := by ring
      _ ≤ 160000 * W ^ 2 * A ^ 3 := by gcongr
  have t2 : 12 * (K + 1) * (BV + (W - 1) * BE) * (W * BE) ≤ 7102464 * W ^ 2 * A ^ 3 := by
    calc 12 * (K + 1) * (BV + (W - 1) * BE) * (W * BE)
        ≤ 12 * (2 * A) * (544 * W * A) * (544 * W * A) := by gcongr
      _ = 7102464 * W ^ 2 * A ^ 3 := by ring
  have t3 : 2 * K ^ 2 ≤ 2 * W ^ 2 * A ^ 3 := by
    calc 2 * K ^ 2 ≤ 2 * A ^ 2 := by gcongr
      _ ≤ 2 * A ^ 3 := by gcongr
      _ = 2 * 1 * A ^ 3 := by ring
      _ ≤ 2 * W ^ 2 * A ^ 3 := by gcongr
  have t4 : 8 * (K + 1) * (BV + (W - 1) * BE) ≤ 8704 * W ^ 2 * A ^ 3 := by
    calc 8 * (K + 1) * (BV + (W - 1) * BE)
        ≤ 8 * (2 * A) * (544 * W * A) := by gcongr
      _ = 8704 * W * A ^ 2 := by ring
      _ ≤ 8704 * W ^ 2 * A ^ 3 := by gcongr
  have t5 : 11 * K ≤ 11 * W ^ 2 * A ^ 3 := by
    calc 11 * K ≤ 11 * A := by gcongr
      _ ≤ 11 * A ^ 3 := by gcongr
      _ = 11 * 1 * A ^ 3 := by ring
      _ ≤ 11 * W ^ 2 * A ^ 3 := by gcongr
  have t6 : W * BE ≤ 544 * W ^ 2 * A ^ 3 := by
    calc W * BE ≤ 544 * W * A := hnE
      _ ≤ 544 * W ^ 2 * A ^ 3 := by gcongr
  have t7 : 5 ≤ 5 * W ^ 2 * A ^ 3 := by
    calc 5 = 5 * 1 * 1 := by ring
      _ ≤ 5 * W ^ 2 * A ^ 3 := by gcongr
  rw [hRHS]
  calc _ ≤ (160000 + 7102464 + 2 + 8704 + 11 + 544 + 5) * W ^ 2 * A ^ 3 := by
        have hsum : (160000 + 7102464 + 2 + 8704 + 11 + 544 + 5) * W ^ 2 * A ^ 3 =
            160000 * W ^ 2 * A ^ 3 + 7102464 * W ^ 2 * A ^ 3 + 2 * W ^ 2 * A ^ 3 +
              8704 * W ^ 2 * A ^ 3 + 11 * W ^ 2 * A ^ 3 + 544 * W ^ 2 * A ^ 3 +
              5 * W ^ 2 * A ^ 3 := by ring
        omega
    _ ≤ 7280000 * W ^ 2 * A ^ 3 := by gcongr; norm_num

/-- **Uniform polynomial RAM step-count bound for Fowler's reset circuits**:
every weighted `Edmonds.Blossom.Impl.run`-backed decoder on `matchingGraph b m T` with integer
weights bounded by `W ≥ 1` finishes in at most `7280000 * W² * (T + 2)³ * (m + 2)⁶` elementary
RAM operations. -/
theorem matchingGraph_runCost_le_poly {n : Exponents} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ k s, n k s ≤ W) (σ : Det m T → F2) :
    (isPatchGraph_matchingGraph.weightedBlossomRunCosted (b := b) (m := m) (T := T) n hn
      (Or.inr fun _ _ _ => sub_mem_directions) σ).cost ≤
      7280000 * W ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 := by
  have h1 := (matchingGraph b m T).weightedBlossomCosted_cost_le_of_bounds
    (wt := fun μ => ((matchingGraph b m T).lab μ).elim 1 (lineWeight b m n))
    (fun μ h => by
      cases hμ : (matchingGraph b m T).lab μ with
      | none => simp [hμ] at h
      | some e =>
        exact (isPatchGraph_matchingGraph.lineWeight_pos_and_powWeight hn
          (Or.inr fun _ _ _ => sub_mem_directions) 0 hμ).1)
    detPos_injective
    (K := (T + 2) * m * (m + 1)) (card_det_eq m T).le
    (BV := (T + 2) * (m + 2) * (m + 1)) (card_baseVert_matchingGraph_le b m T)
    (BE := 136 * (T + 1) * (2 * m + 1) ^ 2)
    ((card_baseEdge_matchingGraph_le b m T).trans (by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
    (W := W)
    (fun μ h => by
      cases hμ : (matchingGraph b m T).lab μ with
      | none => simp [hμ] at h
      | some e =>
        simpa [hμ] using isPatchGraph_matchingGraph.lineWeight_le_of_le hW hμ)
    σ
  exact h1.trans (patch_runCost_poly_aux hW1 le_rfl le_rfl le_rfl)

/-- **Uniform polynomial RAM step-count bound for Fowler's repeated-measurement circuits**
(`1009.3686`, Fig. 1): every weighted `Edmonds.Blossom.Impl.run`-backed decoder on
`repeatedGraph b m T S` with integer weights bounded by `W ≥ 1` finishes in at most
`7280000 * W² * (T + 2)³ * (m + 2)⁶` elementary RAM operations. -/
theorem repeatedGraph_runCost_le_poly {S : Finset (RepeatedReport b m T)} {n : Exponents}
    (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hlong : (∀ s, 0 < n .long s) ∨ ∀ μ u v,
      (repeatedGraph b m T S).lab μ = some s(u, v) → v - u ∈ directions b)
    {W : ℕ} (hW1 : 1 ≤ W) (hW : ∀ k s, n k s ≤ W) (σ : Det m T → F2) :
    ((isPatchGraph_repeatedGraph (b := b) (m := m) (T := T) (S := S)).weightedBlossomRunCosted
      n hn hlong σ).cost ≤
      7280000 * W ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 := by
  have h1 := (repeatedGraph b m T S).weightedBlossomCosted_cost_le_of_bounds
    (wt := fun μ => ((repeatedGraph b m T S).lab μ).elim 1 (lineWeight b m n))
    (fun μ h => by
      cases hμ : (repeatedGraph b m T S).lab μ with
      | none => simp [hμ] at h
      | some e =>
        exact (isPatchGraph_repeatedGraph.lineWeight_pos_and_powWeight hn hlong 0 hμ).1)
    detPos_injective
    (K := (T + 2) * m * (m + 1)) (card_det_eq m T).le
    (BV := (T + 2) * (m + 2) * (m + 1)) (card_baseVert_repeatedGraph_le b m T S)
    (BE := 136 * (T + 1) * (2 * m + 1) ^ 2) (card_baseEdge_repeatedGraph_le b m T S)
    (W := W)
    (fun μ h => by
      cases hμ : (repeatedGraph b m T S).lab μ with
      | none => simp [hμ] at h
      | some e =>
        simpa [hμ] using isPatchGraph_repeatedGraph.lineWeight_le_of_le hW hμ)
    σ
  exact h1.trans (patch_runCost_poly_aux hW1 le_rfl le_rfl le_rfl)

end SizeAndCost

/-! ### Generic first-passage wrappers for `Edmonds.Blossom.Impl.run` decoders -/

namespace Directed

theorem Reset.runBound {P H α t : ℚ} {n : Exponents} (cert : Reset b P H α t n)
    {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hP : p ≤ P) (hH : h ≤ H) (hm : 1 ≤ m)
    (hn : ∀ k s, k ≠ .long → 0 < n k s) :
    tvDist (memoryLaw p h (isPatchGraph_matchingGraph.weightedBlossomRunDecoder (T := T) n hn
      (Or.inr fun _ _ _ => sub_mem_directions) (b := b) (m := m))) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  obtain ⟨hP1, hH1, hα, hα1, -, ht⟩ := cert
  have hp1 : p ≤ 1 := hP.trans (by exact_mod_cast hP1)
  have hh1 : h ≤ 1 := hH.trans (by exact_mod_cast hH1)
  rw [tvDist_memoryLaw_eq hp hp1 hh hh1, logicalFail]
  exact isPatchGraph_matchingGraph.weightedBlossomRun_firstPassage detPos_injective
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg (hp.trans hP) (hh.trans hH))
    (fun e => (rate_le_sideRates hp hh hm e).trans (mul_le_mul_of_nonneg_left
      (lineVal_mono (sideRates_mono hP hH) e)
      (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
    hn (Or.inr fun _ _ _ => sub_mem_directions) (by exact_mod_cast hα) (by exact_mod_cast hα1)
    (ht.prices (cast_resetRates _ _ _) (cast_powers _ _))

theorem Repeated.runBound {S : Finset (RepeatedReport b m T)} {e : OpRates}
    {g i f s q α t : ℚ} {n : Exponents}
    (cert : Repeated b g i f s q α t n) (he : e.IsValid)
    (hb : e.IsBounded g i f s q) (hm : 1 ≤ m)
    (hn : ∀ k x, k ≠ .long → 0 < n k x)
    (hlong : (∀ x, 0 < n .long x) ∨ ∀ μ u v,
      (repeatedGraph b m T S).lab μ = some s(u, v) → v - u ∈ directions b) :
    tvDist (repeatedLaw e S
        (isPatchGraph_repeatedGraph.weightedBlossomRunDecoder n hn hlong)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  obtain ⟨hα, hα1, -, ht⟩ := cert
  have h0 : (0 : ℝ) < α := by exact_mod_cast hα
  have h1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hd := isPatchGraph_repeatedGraph.isMinCost_weightedBlossomRunDecoder
    detPos_injective hn hlong h0 h1
  have hs : (0 : ℝ) ≤ s := by
    linarith [he.project_nonneg, he.misread_nonneg, he.prep_nonneg, hb.time_le]
  refine (tvDist_repeatedLaw_le he hd.1).trans ?_
  rw [← hd.1.failProb_eq_failProb]
  exact isPatchGraph_repeatedGraph.weightedBlossomRun_firstPassage detPos_injective
    (isLocalStochastic_repeatedNoise he)
    (repeatedRates_nonneg (he.gate_nonneg.trans hb.gate_le) (he.idle_nonneg.trans hb.idle_le)
      hs (he.misread_nonneg.trans hb.misread_le)) (repeatedRate_le he hb hm)
    hn hlong h0 h1 (ht.prices (cast_noResetRates _ _ _ _ _ _) (cast_powers _ _))

end Directed

/-! ### Concrete `Edmonds.Blossom.Impl.run`-backed decoders for Fowler's reset circuits -/

/-- `Costed` unit-weight `Edmonds.Blossom.Impl.run` decoder for Fowler's reset circuit. -/
noncomputable def blossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed ((circuit b m T).Mech → F2) :=
  (matchingGraph b m T).blossomCosted σ

/-- Unit-weight `Edmonds.Blossom.Impl.run` decoder for Fowler's reset circuit. -/
noncomputable def blossomRunDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  (matchingGraph b m T).blossomRunDecoder

theorem isUnitMatchingDecoder_blossomRunDecoder :
    IsUnitMatchingDecoder (blossomRunDecoder b m T) :=
  (matchingGraph b m T).isMinCost_blossomRunDecoder detPos_injective

theorem blossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (blossomRunCosted b m T σ).cost ≤ 7280000 * (T + 2) ^ 3 * (m + 2) ^ 6 := by
  have h1 := (matchingGraph b m T).weightedBlossomCosted_cost_le_of_bounds
    (wt := fun _ => 1) (fun _ _ => Nat.one_pos) detPos_injective
    (K := (T + 2) * m * (m + 1)) (card_det_eq m T).le
    (BV := (T + 2) * (m + 2) * (m + 1)) (card_baseVert_matchingGraph_le b m T)
    (BE := 136 * (T + 1) * (2 * m + 1) ^ 2)
    ((card_baseEdge_matchingGraph_le b m T).trans (by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
    (W := 1) (fun _ _ => le_rfl) σ
  simpa [blossomRunCosted, MatchingGraph.blossomCosted] using
    h1.trans (patch_runCost_poly_aux (W := 1) le_rfl le_rfl le_rfl le_rfl)

/-- **Unit-weight `Edmonds.Blossom.Impl.run` decoder**, eight steps, `p ≤ 0.0009`. -/
theorem unit_eightStep_run_tvDist {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 9 / 10000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (blossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (11 / 10) ^ (m + 1) := by
  have cert := unit_eightStep_rate b
  obtain ⟨hP1, hH1, hα, hα1, -, ht⟩ := cert
  have hp1 : p ≤ 1 := hP.trans (by norm_num)
  have he : (0 : ℝ) < (23 / 500 : ℚ) := by norm_num
  have he1 : ((23 / 500 : ℚ) : ℝ) ≤ 1 := by norm_num
  have hdec := (isUnitMatchingDecoder_blossomRunDecoder (b := b) (m := m) (T := T)).uniform
    he.le he1
  have hy (k : LineKind) (x : Bool) :
      (powers (23 / 500) unitExp k x : ℝ) = Directed.uniform ((23 / 500 : ℚ) : ℝ) k x := by
    cases k <;> simp [Directed.uniform, powers, unitExp]
  rw [tvDist_memoryLaw_eq hp hp1 hp hp1, logicalFail, hdec.1.failProb_eq_failProb]
  simpa using isPatchGraph_matchingGraph.failProb_firstPassage
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hp) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg (hp.trans (by simpa using hP)) (hp.trans (by simpa using hP)))
    (uniform_nonneg he.le)
    (fun k s => by unfold Directed.uniform; split <;> first | exact he1 | exact zero_le_one)
    (fun k s hk => by simp [Directed.uniform, hk])
    (Or.inr fun _ _ _ => sub_mem_directions)
    (fun e => (rate_le_sideRates hp hp hm e).trans (mul_le_mul_of_nonneg_left
      (lineVal_mono (sideRates_mono (by simpa using hP) (by simpa using hP)) e)
      (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
    (ht.prices (cast_resetRates _ _ _) hy) hdec

/-- **Unit-weight `Edmonds.Blossom.Impl.run` decoder**, six steps, `p ≤ 0.00124`. -/
theorem unit_sixStep_run_tvDist {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 124 / 100000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (blossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (109 / 100) ^ (m + 1) := by
  have cert := unit_sixStep_rate b
  obtain ⟨hP1, hH1, hα, hα1, -, ht⟩ := cert
  have hp1 : p ≤ 1 := hP.trans (by norm_num)
  have he : (0 : ℝ) < (23 / 500 : ℚ) := by norm_num
  have he1 : ((23 / 500 : ℚ) : ℝ) ≤ 1 := by norm_num
  have hdec := (isUnitMatchingDecoder_blossomRunDecoder (b := b) (m := m) (T := T)).uniform
    he.le he1
  have hy (k : LineKind) (x : Bool) :
      (powers (23 / 500) unitExp k x : ℝ) = Directed.uniform ((23 / 500 : ℚ) : ℝ) k x := by
    cases k <;> simp [Directed.uniform, powers, unitExp]
  rw [tvDist_memoryLaw_eq hp hp1 le_rfl zero_le_one, logicalFail, hdec.1.failProb_eq_failProb]
  simpa using isPatchGraph_matchingGraph.failProb_firstPassage
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp le_rfl) fun _ => by
      unfold strength; split_ifs <;> linarith)
    (sideRates_nonneg (hp.trans (by simpa using hP)) (by norm_num))
    (uniform_nonneg he.le)
    (fun k s => by unfold Directed.uniform; split <;> first | exact he1 | exact zero_le_one)
    (fun k s hk => by simp [Directed.uniform, hk])
    (Or.inr fun _ _ _ => sub_mem_directions)
    (fun e => (rate_le_sideRates hp le_rfl hm e).trans (mul_le_mul_of_nonneg_left
      (lineVal_mono (sideRates_mono (by simpa using hP) (by norm_num)) e)
      (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
    (ht.prices (cast_resetRates _ _ _) hy) hdec

/-- `Costed` 3–4 weight `Edmonds.Blossom.Impl.run` decoder for Fowler's reset circuits. -/
noncomputable def shortBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed ((circuit b m T).Mech → F2) :=
  isPatchGraph_matchingGraph.weightedBlossomRunCosted shortExp
    (fun k _ hk => by cases k <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions) σ

/-- 3–4 weight `Edmonds.Blossom.Impl.run` decoder for Fowler's reset circuits. -/
noncomputable def shortBlossomRunDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomRunDecoder shortExp
    (fun k _ hk => by cases k <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions)

theorem shortBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (shortBlossomRunCosted b m T σ).cost ≤ 7280000 * 4 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  matchingGraph_runCost_le_poly (W := 4) _ (by decide)
    (fun k s => by cases k <;> cases s <;> decide) σ

/-- **3–4 weight `Edmonds.Blossom.Impl.run` decoder**, eight steps, `p ≤ 0.001068`. -/
theorem short_eightStep_run_tvDist {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1068 / 1000000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (shortBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have h := (short_eightStep_rate b).runBound (T := T) hp hp (by simpa using hP)
    (by simpa using hP) hm
    (fun k s hk => by cases k <;> cases s <;> first | exact absurd rfl hk | decide)
  simpa [shortBlossomRunDecoder] using h

/-- **3–4 weight `Edmonds.Blossom.Impl.run` decoder**, six steps, `p ≤ 0.00137`. -/
theorem short_sixStep_run_tvDist {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 137 / 100000) (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (shortBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have h := (short_sixStep_rate b).runBound (T := T) hp le_rfl (by simpa using hP)
    (by norm_num) hm
    (fun k s hk => by cases k <;> cases s <;> first | exact absurd rfl hk | decide)
  simpa [shortBlossomRunDecoder] using h

/-- `Costed` 12–17 weight `Edmonds.Blossom.Impl.run` decoder for Fowler's 8-step circuit. -/
noncomputable def eightStepBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed ((circuit b m T).Mech → F2) :=
  isPatchGraph_matchingGraph.weightedBlossomRunCosted (eightStepExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions) σ

/-- 12–17 weight `Edmonds.Blossom.Impl.run` decoder for Fowler's 8-step circuit. -/
noncomputable def eightStepBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomRunDecoder (eightStepExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions)

theorem eightStepBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (eightStepBlossomRunCosted b m T σ).cost ≤
      7280000 * 17 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  matchingGraph_runCost_le_poly (W := 17) _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Eight-step circuit-level threshold `p ≤ 0.001082` with `Edmonds.Blossom.Impl.run`**
(`1206.0800v2`, Fig. 2), both bases. -/
theorem eightStep_run_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 541 / 500000)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (eightStepBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have h := (eightStep_rate b).runBound (T := T) hp hp (by simpa using hP)
    (by simpa using hP) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
  simpa [eightStepBlossomRunDecoder] using h

theorem tendsto_eightStep_run_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 541 / 500000) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p p (eightStepBlossomRunDecoder b (n + 1) (n + 1)))
        (delta (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => eightStep_run_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 103 / 100))

/-- `Costed` 12–16 weight `Edmonds.Blossom.Impl.run` decoder for the 6-step circuit. -/
noncomputable def sixStepBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed ((circuit b m T).Mech → F2) :=
  isPatchGraph_matchingGraph.weightedBlossomRunCosted (sixStepExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions) σ

/-- 12–16 weight `Edmonds.Blossom.Impl.run` decoder for the 6-step circuit. -/
noncomputable def sixStepBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomRunDecoder (sixStepExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions)

theorem sixStepBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (sixStepBlossomRunCosted b m T σ).cost ≤
      7280000 * 16 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  matchingGraph_runCost_le_poly (W := 16) _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Six-step circuit-level threshold `p ≤ 0.00141` with `Edmonds.Blossom.Impl.run`**, both
bases. -/
theorem sixStep_run_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 141 / 100000)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (sixStepBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have h := (sixStep_rate b).runBound (T := T) hp le_rfl (by simpa using hP) (by norm_num) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
  simpa [sixStepBlossomRunDecoder] using h

theorem tendsto_sixStep_run_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 141 / 100000) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p 0 (sixStepBlossomRunDecoder b (n + 1) (n + 1)))
        (delta (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => sixStep_run_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 103 / 100))

/-! ### Concrete `Edmonds.Blossom.Impl.run`-backed decoders without ancilla reset -/

/-- `Costed` unit-weight `Edmonds.Blossom.Impl.run` decoder for the repeated-measurement
circuit (`1009.3686`, Fig. 1). -/
noncomputable def repeatedBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ (∅ : Finset (RepeatedReport b m T))) → F2) :=
  (repeatedGraph b m T ∅).blossomCosted σ

/-- Unit-weight `Edmonds.Blossom.Impl.run` decoder for the repeated-measurement circuit. -/
noncomputable def repeatedBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  (repeatedGraph b m T ∅).blossomRunDecoder

theorem isMinWeightMatching_repeatedBlossomRunDecoder :
    IsMinWeightMatching (repeatedGraph b m T ∅) (repeatedBlossomRunDecoder b m T) :=
  (repeatedGraph b m T ∅).isMinCost_blossomRunDecoder_elim detPos_injective

theorem repeatedBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (repeatedBlossomRunCosted b m T σ).cost ≤ 7280000 * (T + 2) ^ 3 * (m + 2) ^ 6 := by
  have h1 := (repeatedGraph b m T ∅).weightedBlossomCosted_cost_le_of_bounds
    (wt := fun _ => 1) (fun _ _ => Nat.one_pos) detPos_injective
    (K := (T + 2) * m * (m + 1)) (card_det_eq m T).le
    (BV := (T + 2) * (m + 2) * (m + 1)) (card_baseVert_repeatedGraph_le b m T ∅)
    (BE := 136 * (T + 1) * (2 * m + 1) ^ 2) (card_baseEdge_repeatedGraph_le b m T ∅)
    (W := 1) (fun _ _ => le_rfl) σ
  simpa [repeatedBlossomRunCosted, MatchingGraph.blossomCosted] using
    h1.trans (patch_runCost_poly_aux (W := 1) le_rfl le_rfl le_rfl le_rfl)

/-- **Unit-weight `Edmonds.Blossom.Impl.run` threshold `1.5 · 10⁻³`** on `1009.3686`, Fig. 1. -/
theorem tvDist_repeatedLaw_blossomRun_le {p : ℝ} (hp : 0 ≤ p) (hp0 : p ≤ 3 / 2000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedBlossomRunDecoder b m T)) (delta (some 0)) ≤
      2500 / 3 * (T + 2) * (m + 1) * (497 / 500) ^ (m + 1) :=
  tvDist_repeatedLaw_minWeight_le hp hp0 hm isMinWeightMatching_repeatedBlossomRunDecoder

/-- `Costed` 4–5 weight `Edmonds.Blossom.Impl.run` decoder for the repeated-measurement
circuit. -/
noncomputable def repeatedShortBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ (∅ : Finset (RepeatedReport b m T))) → F2) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunCosted (repeatedShortExp b false)
    (fun k _ hk => by cases k <;> cases b <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph) σ

/-- 4–5 weight `Edmonds.Blossom.Impl.run` decoder for the repeated-measurement circuit. -/
noncomputable def repeatedShortBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunDecoder (repeatedShortExp b false)
    (fun k _ hk => by cases k <;> cases b <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

theorem repeatedShortBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (repeatedShortBlossomRunCosted b m T σ).cost ≤
      7280000 * 5 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  repeatedGraph_runCost_le_poly (S := ∅) (n := repeatedShortExp b false) (W := 5) _ _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Ion-trap model `p ≤ 0.00229` with 4–5 weight `Edmonds.Blossom.Impl.run` decoder**
(`1009.3686`, Fig. 1, with at most `1/12` subdivided edges of the region decoder). -/
theorem short_ionTrap_run_tvDist {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 229 / 100000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw ⟨p, p / 1000, p / 100, 0, p / 100⟩ ∅
        (repeatedShortBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (21 / 20) ^ (m + 1) := by
  let e : OpRates := ⟨p, p / 1000, p / 100, 0, p / 100⟩
  have he : e.IsValid := by constructor <;> simp only [e] <;> linarith
  have h := (short_ionTrap_rate b).runBound (T := T) (S := ∅) he
    (by constructor <;> (try simp only [e]) <;> push_cast <;> linarith) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa [repeatedShortBlossomRunDecoder] using h

/-- `Costed` 12–16 weight `Edmonds.Blossom.Impl.run` decoder for `standardRates`. -/
noncomputable def repeatedWeightedBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ (∅ : Finset (RepeatedReport b m T))) → F2) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunCosted (repeatedStandardExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph) σ

/-- 12–16 weight `Edmonds.Blossom.Impl.run` decoder for `standardRates`. -/
noncomputable def repeatedWeightedBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunDecoder (repeatedStandardExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

theorem repeatedWeightedBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (repeatedWeightedBlossomRunCosted b m T σ).cost ≤
      7280000 * 16 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  repeatedGraph_runCost_le_poly (S := ∅) (n := repeatedStandardExp b) (W := 16) _ _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Noiseless preparation threshold `p ≤ 0.00173` with `Edmonds.Blossom.Impl.run`**
(`1009.3686`, Fig. 1). -/
theorem standard_run_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 173 / 100000)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedWeightedBlossomRunDecoder b m T))
        (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (26 / 25) ^ (m + 1) := by
  have h := (standard_rate b).runBound (T := T) (S := ∅)
    (isValid_standardRates hp (by linarith))
    (by simpa using isBounded_standardRates hp (by simpa using hP)) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa [repeatedWeightedBlossomRunDecoder] using h

theorem tendsto_standard_run_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 173 / 100000) :
    Filter.Tendsto
      (fun n => tvDist (repeatedLaw (standardRates p) ∅
        (repeatedWeightedBlossomRunDecoder b (n + 1) (n + 1))) (delta (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => standard_run_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 26 / 25))

/-- `Costed` 52–68 weight `Edmonds.Blossom.Impl.run` region decoder for `1009.3686`, Fig. 1. -/
noncomputable def repeatedRegionBlossomRunCosted (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ (∅ : Finset (RepeatedReport b m T))) → F2) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunCosted (repeatedRegionExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph) σ

/-- 52–68 weight `Edmonds.Blossom.Impl.run` region decoder for `1009.3686`, Fig. 1. -/
noncomputable def repeatedRegionBlossomRunDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunDecoder (repeatedRegionExp b)
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

theorem repeatedRegionBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ) (σ : Det m T → F2) :
    (repeatedRegionBlossomRunCosted b m T σ).cost ≤
      7280000 * 68 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  repeatedGraph_runCost_le_poly (S := ∅) (n := repeatedRegionExp b) (W := 68) _ _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Noisy preparation common-rate threshold `p ≤ 0.001589` with `Edmonds.Blossom.Impl.run`**. -/
theorem full_run_tvDist_firstPassage {e : OpRates} (he : e.IsValid)
    (hg : e.gate ≤ 1589 / 1000000) (hi : e.idle ≤ 1589 / 1000000)
    (hq : e.project ≤ 1589 / 1000000) (hp : e.prep ≤ 1589 / 1000000)
    (h0 : e.misread = 0) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e ∅ (repeatedRegionBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (51 / 50) ^ (m + 1) := by
  have h := (full_rate b).runBound (T := T) (S := ∅) he
    (by constructor <;> push_cast <;> linarith) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa [repeatedRegionBlossomRunDecoder] using h

/-- **Balanced model threshold `p ≤ 0.00178` with `Edmonds.Blossom.Impl.run`**. -/
theorem balanced_run_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 178 / 100000)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw ⟨p, 4 / 5 * p, 8 / 15 * p, 0, 8 / 15 * p⟩ ∅
        (repeatedRegionBlossomRunDecoder b m T)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (21 / 20) ^ (m + 1) := by
  let e : OpRates := ⟨p, 4 / 5 * p, 8 / 15 * p, 0, 8 / 15 * p⟩
  have he : e.IsValid := by constructor <;> simp only [e] <;> linarith
  have h := (balanced_rate b).runBound (T := T) (S := ∅) he
    (by constructor <;> (try simp only [e]) <;> push_cast <;> linarith) hm
    (fun k s hk => by cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa [repeatedRegionBlossomRunDecoder] using h

/-- `Costed` 13–17 weight `Edmonds.Blossom.Impl.run` misreport decoder for arbitrary split
between wrong projections and wrong reports (`1009.3686`, Fig. 1). -/
noncomputable def repeatedMisreportBlossomRunCosted (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ S) → F2) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunCosted (repeatedMisreportExp b)
    (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
    (Or.inl fun s => by cases b <;> cases s <;> decide) σ

/-- 13–17 weight `Edmonds.Blossom.Impl.run` misreport decoder. -/
noncomputable def repeatedMisreportBlossomRunDecoder (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) : Decoder (repeatedProblem b m T S) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunDecoder (repeatedMisreportExp b)
    (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
    (Or.inl fun s => by cases b <;> cases s <;> decide)

theorem repeatedMisreportBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) (σ : Det m T → F2) :
    (repeatedMisreportBlossomRunCosted b m T S σ).cost ≤
      7280000 * 17 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  repeatedGraph_runCost_le_poly (S := S) (n := repeatedMisreportExp b) (W := 17) _ _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **Arbitrary wrong-projection / wrong-report split threshold `p ≤ 0.00117` with
`Edmonds.Blossom.Impl.run`**. -/
theorem misreport_run_tvDist_firstPassage {e : OpRates} {S : Finset (RepeatedReport b m T)}
    (hg : e.gate ≤ 117 / 100000) (hi : e.idle ≤ 117 / 100000)
    (hM : e.project + e.misread ≤ 117 / 100000) (hP : e.prep ≤ 117 / 100000)
    (he : e.IsValid) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomRunDecoder b m T S)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (27 / 25) ^ (m + 1) := by
  have h := (misreport_rate b).runBound (T := T) (S := S) he
    (by
      refine ⟨by simpa using hg, by simpa using hi, by simpa using hM, by simpa using hP,
        ?_, by linarith [he.project_nonneg], by linarith [he.gate_nonneg]⟩
      push_cast; linarith) hm
    (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
    (Or.inl fun s => by cases b <;> cases s <;> decide)
  simpa [repeatedMisreportBlossomRunDecoder] using h

/-- `Costed` 4–5 weight `Edmonds.Blossom.Impl.run` misreport decoder (`1009.3686`, Fig. 1). -/
noncomputable def reportShortBlossomRunCosted (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) (σ : Det m T → F2) :
    Costed (((repeatedCircuit b m T).Mech ⊕ S) → F2) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunCosted (repeatedShortExp b true)
    (fun k _ _ => by cases k <;> cases b <;> exact Nat.succ_pos _)
    (Or.inl fun _ => Nat.succ_pos _) σ

/-- 4–5 weight `Edmonds.Blossom.Impl.run` misreport decoder. -/
noncomputable def reportShortBlossomRunDecoder (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) : Decoder (repeatedProblem b m T S) :=
  isPatchGraph_repeatedGraph.weightedBlossomRunDecoder (repeatedShortExp b true)
    (fun k _ _ => by cases k <;> cases b <;> exact Nat.succ_pos _)
    (Or.inl fun _ => Nat.succ_pos _)

theorem reportShortBlossomRunCosted_cost_le (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) (σ : Det m T → F2) :
    (reportShortBlossomRunCosted b m T S σ).cost ≤
      7280000 * 5 ^ 2 * (T + 2) ^ 3 * (m + 2) ^ 6 :=
  repeatedGraph_runCost_le_poly (S := S) (n := repeatedShortExp b true) (W := 5) _ _ (by decide)
    (fun k s => by cases k <;> cases b <;> cases s <;> decide) σ

/-- **4–5 weight `Edmonds.Blossom.Impl.run` misreport threshold `p ≤ 0.00115`**. -/
theorem reportShort_run_tvDist {e : OpRates} {S : Finset (RepeatedReport b m T)}
    (hg : e.gate ≤ 115 / 100000) (hi : e.idle ≤ 115 / 100000)
    (hM : e.project + e.misread ≤ 115 / 100000) (hP : e.prep ≤ 115 / 100000)
    (he : e.IsValid) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (reportShortBlossomRunDecoder b m T S)) (delta (some 0)) ≤
      10 * (T + 2) * (m + 1) / (21 / 20) ^ (m + 1) := by
  have h := (short_misreport_rate b).runBound (T := T) (S := S) he
    (by
      refine ⟨by simpa using hg, by simpa using hi, by simpa using hM, by simpa using hP,
        ?_, by linarith [he.project_nonneg], by linarith [he.gate_nonneg]⟩
      push_cast; linarith) hm
    (fun k s _ => by cases k <;> cases b <;> cases s <;> decide)
    (Or.inl fun s => by cases b <;> cases s <;> decide)
  simpa [reportShortBlossomRunDecoder] using h

end FowlerCircuit
