/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BoundaryRun
import FTQCLean.FT.Decoding.Matching.GraphBlossom

/-!
# Costed Edmonds blossom decoders on lattice matching graphs

`FTQCLean.FT.Decoding.Matching.GraphBlossom` constructs `MatchingGraph.weightedBlossomDecoder` and
`MatchingGraph.blossomDecoder` by choosing an abstract terminal state of `Blossom.algorithm_correct`
and routing along `MatchingDecoder.chainOf`.

This file wires the **computable `Costed` end-to-end polynomial-time boundary-graph decoder**
`BoundaryMatching.decodeFullC` (`FTQCLean.Binary.Matching.BoundaryRun`, powered by
`Edmonds.Blossom.Impl.run`) directly onto the edge-subdivided graph
`(SubVert G wt, SubEdge G wt, subEnds G wt, subOpen G wt)` of any `MatchingGraph P V`.

## Key structural feature: subdivision-invariant blossom complexity

When `G.pos` is injective, the defects of the lifted syndrome `liftSubSyn G wt σ` are in bijection
with the violated detectors `{d : Con // σ d ≠ 0}` (`card_defect_liftSubSyn_eq`): internal
subdivision vertices carry zero syndrome. Consequently, the cubic blossom term `160000 k³` depends
**only** on the number of violated detectors `k ≤ |Con|`, independent of the integer edge weights
`wt`, while the Bellman–Ford preprocessing and parent-pointer routing scale polynomially in
`(k, |SubVert G wt|, |SubEdge G wt|)`.

Note on computability: the underlying matching algorithm `BoundaryMatching.decodeFullC` is 100%
computable, whereas `MatchingGraph` itself (and `subEnds`, `liftSubSyn`, `Finset.univ.toList`)
uses `noncomputable` graph/circuit definitions, so `weightedBlossomRunC` / `weightedBlossomCosted`
are marked `noncomputable` solely from the graph representation while tracking the exact `Costed`
RAM operation count of every step of `BoundaryMatching.decodeFullC`.

## Main definitions

* `MatchingGraph.weightedBlossomRunC`: runs `BoundaryMatching.decodeFullC` on explicit exhaustive
  nodup lists of subdivided vertices and edges, returning a `Costed (ι → F2)`.
* `MatchingGraph.weightedBlossomCosted`, `MatchingGraph.blossomCosted`: canonical `Costed`
  decoders using `Finset.univ.toList`.
* `MatchingGraph.weightedBlossomRunDecoder`, `MatchingGraph.blossomRunDecoder`: `Decoder P`
  instances backed by `Edmonds.Blossom.Impl.run` via `BoundaryMatching.decodeFullC`.

## Main statements

* `MatchingGraph.card_defect_liftSubSyn_eq`: the defect count on the subdivided graph equals the
  number of violated detectors.
* `MatchingGraph.weightedBlossomRunC_spec`: exact syndrome match, minimum `G.natCost wt`, and
  explicit polynomial RAM step-count bound.
* `MatchingGraph.weightedBlossomCosted_cost_le`,
  `MatchingGraph.weightedBlossomCosted_cost_le_of_bounds`: explicit polynomial RAM step-count bounds
  in `(k, |SubVert|, |SubEdge|)` and in `(k, |BaseVert|, |BaseEdge|, W)`.
* `MatchingGraph.isMinCost_weightedBlossomRunDecoder`,
  `MatchingGraph.isMinCost_linkCost_weightedBlossomRunDecoder`,
  `MatchingGraph.isMinCost_blossomRunDecoder`,
  `MatchingGraph.isMinCost_blossomRunDecoder_elim`.

Source: A. G. Fowler, *Proof of finite surface code threshold for matching*, arXiv:1206.0800v2;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1–§17.2.2 (Algorithm 17.6); E. Dennis, A. Kitaev, A. Landahl and J. Preskill,
arXiv:quant-ph/0110143, §5.1.
-/

open Finset Matrix Edmonds Peeling MatchingDecoder MatchingGraph.BlossomBridge

namespace MatchingGraph

variable {Con Obs ι V : Type} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-! ### Cardinality bounds on the subdivided graph -/

/-- When `G.pos` is injective, the defects of the lifted syndrome `liftSubSyn G wt σ` are in
bijection with the violated detectors `{d : Con // σ d ≠ 0}`, independent of `wt`. -/
theorem card_defect_liftSubSyn_eq (hpos : Function.Injective G.pos) (wt : ι → ℕ) (σ : Con → F2) :
    Fintype.card (Defect (liftSubSyn G wt σ)) = (univ.filter fun d : Con => σ d ≠ 0).card := by
  classical
  have hcard : Fintype.card (Defect (liftSubSyn G wt σ)) =
      Fintype.card {d : Con // σ d ≠ 0} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun x =>
          match h : x.val with
          | Sum.inl v =>
            have hv : ¬ baseOpen G v := fun ho =>
              x.property (by
                rw [h, liftSubSyn, liftBaseSyn, dite_eq_right (not_exists_pos_of_baseOpen G ho)])
            let hex := exists_pos_of_not_baseOpen G hv
            ⟨hex.choose, by
              have hdet : detVert G hex.choose = v := Subtype.ext hex.choose_spec
              have hx := x.property
              rw [h, liftSubSyn, ← hdet, liftBaseSyn_detVert G hpos] at hx
              exact hx⟩
          | Sum.inr _ => False.elim (x.property (by rw [h]; rfl))
        invFun := fun d => ⟨Sum.inl (detVert G d.val), by
          simp only [liftSubSyn, liftBaseSyn_detVert G hpos]; exact d.property⟩
        left_inv := fun x => by
          rcases x with ⟨v | y, hx⟩
          · dsimp only
            have hv : ¬ baseOpen G v := fun ho =>
              hx (by simp only [liftSubSyn, liftBaseSyn,
                dite_eq_right (not_exists_pos_of_baseOpen G ho)])
            apply Subtype.ext
            exact congrArg Sum.inl (Subtype.ext (exists_pos_of_not_baseOpen G hv).choose_spec)
          · exact False.elim (hx rfl)
        right_inv := fun d => by
          dsimp only
          have hv : ¬ baseOpen G (detVert G d.val) := G.pos_notMem d.val
          apply Subtype.ext
          exact hpos (exists_pos_of_not_baseOpen G hv).choose_spec }
  rw [hcard, Fintype.card_subtype]

/-- Every defect count on the subdivided graph is at most `|Con|`. -/
theorem card_defect_liftSubSyn_le (hpos : Function.Injective G.pos) (wt : ι → ℕ) (σ : Con → F2) :
    Fintype.card (Defect (liftSubSyn G wt σ)) ≤ Fintype.card Con := by
  classical
  rw [card_defect_liftSubSyn_eq G hpos wt σ]
  exact card_filter_le _ _

/-- Upper bound on the number of subdivided edges when every linked fault has weight `≤ W`. -/
theorem card_subEdge_le_mul_card_baseEdge {wt : ι → ℕ} {W : ℕ}
    (hW : ∀ μ, (G.lab μ).isSome → wt μ ≤ W) :
    Fintype.card (SubEdge G wt) ≤ W * Fintype.card (BaseEdge G) := by
  unfold SubEdge
  rw [Fintype.card_sigma]
  calc ∑ e : BaseEdge G, Fintype.card (Fin (wt e.val))
      = ∑ e : BaseEdge G, wt e.val := by simp
    _ ≤ ∑ _e : BaseEdge G, W := sum_le_sum fun e _ => hW e.val e.property
    _ = W * Fintype.card (BaseEdge G) := by simp [mul_comm]

/-- Upper bound on the number of subdivided vertices when every linked fault has weight `≤ W`. -/
theorem card_subVert_le_add_mul {wt : ι → ℕ} {W : ℕ}
    (hW : ∀ μ, (G.lab μ).isSome → wt μ ≤ W) :
    Fintype.card (SubVert G wt) ≤
      Fintype.card (BaseVert G) + (W - 1) * Fintype.card (BaseEdge G) := by
  unfold SubVert
  rw [Fintype.card_sum, Fintype.card_sigma]
  refine Nat.add_le_add_left ?_ _
  calc ∑ e : BaseEdge G, Fintype.card (Fin (wt e.val - 1))
      = ∑ e : BaseEdge G, (wt e.val - 1) := by simp
    _ ≤ ∑ _e : BaseEdge G, (W - 1) :=
        sum_le_sum fun e _ => Nat.sub_le_sub_right (hW e.val e.property) 1
    _ = (W - 1) * Fintype.card (BaseEdge G) := by simp [mul_comm]

/-! ### Costed `Edmonds.Blossom.Impl.run`-backed decoder on `MatchingGraph` -/

/-- Run `BoundaryMatching.decodeFullC` on explicit exhaustive nodup lists `vList`, `eList` of the
edge-subdivided graph of `G`, and project the resulting chain back to `ι → F2`. -/
noncomputable def weightedBlossomRunC (wt : ι → ℕ) (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    [DecidableEq (SubVert G wt)] [DecidableEq (SubEdge G wt)] [DecidablePred (subOpen G wt)]
    (vList : List (SubVert G wt)) (eList : List (SubEdge G wt)) (σ : Con → F2) :
    Costed (ι → F2) :=
  (fun c => extendEdge G (projChain G hwt c)) <$>
    BoundaryMatching.decodeFullC (subEnds G wt) (subOpen G wt) vList eList (liftSubSyn G wt σ)

/-- Unconditional polynomial RAM step-count bound for `G.weightedBlossomRunC` in the number of
violated detectors `k = |{d | σ d ≠ 0}|`, `|SubVert G wt|`, and `|SubEdge G wt|`. -/
theorem weightedBlossomRunC_cost_le {wt : ι → ℕ} (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    [DecidableEq (SubVert G wt)] [DecidableEq (SubEdge G wt)] [DecidablePred (subOpen G wt)]
    (hpos : Function.Injective G.pos) {vList : List (SubVert G wt)} (hv_all : ∀ v, v ∈ vList)
    (hv_nd : vList.Nodup) {eList : List (SubEdge G wt)} (he_all : ∀ e, e ∈ eList)
    (he_nd : eList.Nodup) (σ : Con → F2) :
    let k := (univ.filter fun d : Con => σ d ≠ 0).card
    let nV := Fintype.card (SubVert G wt)
    let nE := Fintype.card (SubEdge G wt)
    (G.weightedBlossomRunC wt hwt vList eList σ).cost ≤
      160000 * k ^ 3 + 12 * (k + 1) * nV * nE + 2 * k ^ 2 +
        8 * (k + 1) * nV + 11 * k + nE + 5 := by
  classical
  dsimp only [weightedBlossomRunC]
  rw [Costed.map_cost]
  have h := BoundaryMatching.decodeFullC_cost_le (ends := subEnds G wt) (O := subOpen G wt)
    hv_all hv_nd he_all he_nd (liftSubSyn G wt σ)
  dsimp only at h
  rwa [card_defect_liftSubSyn_eq G hpos wt σ] at h

/-- **End-to-end correctness and polynomial RAM step count of `G.weightedBlossomRunC`**:
for every realizable syndrome `σ = P.H *ᵥ w₀`, returns a fault vector with exact syndrome `σ`
and globally minimum `G.natCost wt`, in at most
`160000 k³ + 12 (k + 1) |SubVert| |SubEdge| + 2 k² + 8 (k + 1) |SubVert| + 11 k + |SubEdge| + 5`
elementary RAM operations (where `k = |{d | σ d ≠ 0}|`). -/
theorem weightedBlossomRunC_spec {wt : ι → ℕ} (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    [DecidableEq (SubVert G wt)] [DecidableEq (SubEdge G wt)] [DecidablePred (subOpen G wt)]
    (hpos : Function.Injective G.pos) {vList : List (SubVert G wt)} (hv_all : ∀ v, v ∈ vList)
    (hv_nd : vList.Nodup) {eList : List (SubEdge G wt)} (he_all : ∀ e, e ∈ eList)
    (he_nd : eList.Nodup) {σ : Con → F2} {w₀ : ι → F2} (hw₀ : P.H *ᵥ w₀ = σ) :
    let res := G.weightedBlossomRunC wt hwt vList eList σ
    let k := (univ.filter fun d : Con => σ d ≠ 0).card
    let nV := Fintype.card (SubVert G wt)
    let nE := Fintype.card (SubEdge G wt)
    P.H *ᵥ res.val = σ ∧
      (∀ w : ι → F2, P.H *ᵥ w = σ →
        F2.cost (G.natCost wt) res.val ≤ F2.cost (G.natCost wt) w) ∧
      res.cost ≤
        160000 * k ^ 3 + 12 * (k + 1) * nV * nE + 2 * k ^ 2 +
          8 * (k + 1) * nV + 11 * k + nE + 5 := by
  classical
  have hrel₀ : relBd (subEnds G wt) (subOpen G wt) (liftChain G wt (restrictEdge G w₀)) =
      liftSubSyn G wt σ := by
    rw [relBd_liftChain G hwt hpos, hw₀]
  obtain ⟨hbd, hmin, _⟩ :=
    BoundaryMatching.decodeFullC_spec hv_all hv_nd he_all he_nd hrel₀
  have hcost := G.weightedBlossomRunC_cost_le hwt hpos hv_all hv_nd he_all he_nd σ
  dsimp only [weightedBlossomRunC]
  set c := (BoundaryMatching.decodeFullC (subEnds G wt) (subOpen G wt) vList eList
    (liftSubSyn G wt σ)).val
  have heq : c = liftChain G wt (projChain G hwt c) :=
    eq_liftChain_projChain G hwt fun e k => by rw [hbd]; rfl
  refine ⟨mulVec_extendEdge_of_relBd_sub G hwt hpos hbd, fun w hw => ?_, hcost⟩
  rw [Costed.map_val, ← hammingNorm_liftChain G wt (projChain G hwt c), ← heq,
    cost_natCost_eq_hammingNorm G wt w]
  have hrel : relBd (subEnds G wt) (subOpen G wt) (liftChain G wt (restrictEdge G w)) =
      liftSubSyn G wt σ := by
    rw [relBd_liftChain G hwt hpos, hw]
  exact_mod_cast hmin (liftChain G wt (restrictEdge G w)) hrel

section Canonical

open Classical in
/-- Canonical `Costed` positive-integer-weighted blossom decoder on `G`, instantiating
`BoundaryMatching.decodeFullC` on `Finset.univ.toList` of the subdivided graph. -/
noncomputable def weightedBlossomCosted (wt : ι → ℕ) (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (σ : Con → F2) : Costed (ι → F2) :=
  G.weightedBlossomRunC wt hwt (univ : Finset (SubVert G wt)).toList
    (univ : Finset (SubEdge G wt)).toList σ

/-- **Concrete positive-integer-weighted `Decoder P` powered by `Edmonds.Blossom.Impl.run`**
through `BoundaryMatching.decodeFullC`. -/
noncomputable def weightedBlossomRunDecoder (wt : ι → ℕ)
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) : Decoder P where
  decode σ := (G.weightedBlossomCosted wt hwt σ).val

/-- Polynomial RAM step-count bound for `G.weightedBlossomCosted` in `(k, |SubVert|, |SubEdge|)`. -/
theorem weightedBlossomCosted_cost_le {wt : ι → ℕ} (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ)
    (hpos : Function.Injective G.pos) (σ : Con → F2) :
    let k := (univ.filter fun d : Con => σ d ≠ 0).card
    let nV := Fintype.card (SubVert G wt)
    let nE := Fintype.card (SubEdge G wt)
    (G.weightedBlossomCosted wt hwt σ).cost ≤
      160000 * k ^ 3 + 12 * (k + 1) * nV * nE + 2 * k ^ 2 +
        8 * (k + 1) * nV + 11 * k + nE + 5 := by
  classical
  unfold weightedBlossomCosted
  exact G.weightedBlossomRunC_cost_le hwt hpos
    (fun v => mem_toList.mpr (mem_univ v)) (nodup_toList _)
    (fun e => mem_toList.mpr (mem_univ e)) (nodup_toList _) σ

/-- Polynomial RAM step-count bound for `G.weightedBlossomCosted` directly in terms of any upper
bounds `K ≥ |Con|`, `BV ≥ |BaseVert G|`, `BE ≥ |BaseEdge G|`, and max edge weight `W`. -/
theorem weightedBlossomCosted_cost_le_of_bounds {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) (hpos : Function.Injective G.pos)
    {K BV BE W : ℕ} (hK : Fintype.card Con ≤ K) (hBV : Fintype.card (BaseVert G) ≤ BV)
    (hBE : Fintype.card (BaseEdge G) ≤ BE) (hW : ∀ μ, (G.lab μ).isSome → wt μ ≤ W)
    (σ : Con → F2) :
    let nV := BV + (W - 1) * BE
    let nE := W * BE
    (G.weightedBlossomCosted wt hwt σ).cost ≤
      160000 * K ^ 3 + 12 * (K + 1) * nV * nE + 2 * K ^ 2 +
        8 * (K + 1) * nV + 11 * K + nE + 5 := by
  classical
  have hbase := G.weightedBlossomCosted_cost_le hwt hpos σ
  dsimp only at hbase ⊢
  have hk : (univ.filter fun d : Con => σ d ≠ 0).card ≤ K := (card_filter_le _ _).trans hK
  have hnV : Fintype.card (SubVert G wt) ≤ BV + (W - 1) * BE :=
    (G.card_subVert_le_add_mul hW).trans (Nat.add_le_add hBV (Nat.mul_le_mul_left _ hBE))
  have hnE : Fintype.card (SubEdge G wt) ≤ W * BE :=
    (G.card_subEdge_le_mul_card_baseEdge hW).trans (Nat.mul_le_mul_left _ hBE)
  have h1 : 160000 * (univ.filter fun d : Con => σ d ≠ 0).card ^ 3 ≤ 160000 * K ^ 3 := by gcongr
  have h2 : 12 * ((univ.filter fun d : Con => σ d ≠ 0).card + 1) *
      Fintype.card (SubVert G wt) * Fintype.card (SubEdge G wt) ≤
      12 * (K + 1) * (BV + (W - 1) * BE) * (W * BE) := by gcongr
  have h3 : 2 * (univ.filter fun d : Con => σ d ≠ 0).card ^ 2 ≤ 2 * K ^ 2 := by gcongr
  have h4 : 8 * ((univ.filter fun d : Con => σ d ≠ 0).card + 1) *
      Fintype.card (SubVert G wt) ≤ 8 * (K + 1) * (BV + (W - 1) * BE) := by gcongr
  omega

/-- **`G.weightedBlossomRunDecoder wt hwt` is a minimum-cost decoder for `G.natCost wt`**,
whenever `G.pos` is injective and every linked fault has positive weight. -/
theorem isMinCost_weightedBlossomRunDecoder (hpos : Function.Injective G.pos) {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) :
    (G.weightedBlossomRunDecoder wt hwt).IsMinCost (G.natCost wt) := by
  classical
  refine ⟨fun f => ?_, fun f e he => ?_⟩
  · exact (G.weightedBlossomRunC_spec hwt hpos
      (fun v => mem_toList.mpr (mem_univ v)) (nodup_toList _)
      (fun e => mem_toList.mpr (mem_univ e)) (nodup_toList _) rfl).1
  · exact (G.weightedBlossomRunC_spec hwt hpos
      (fun v => mem_toList.mpr (mem_univ v)) (nodup_toList _)
      (fun e => mem_toList.mpr (mem_univ e)) (nodup_toList _) rfl).2.1 e he

/-- **`G.weightedBlossomRunDecoder wt hwt` is a minimum-cost decoder for logarithmic link costs
`G.linkCost ε`**, whenever `ε e = α ^ wt μ` on every linked fault for a common base `0 < α < 1`. -/
theorem isMinCost_linkCost_weightedBlossomRunDecoder (hpos : Function.Injective G.pos) {wt : ι → ℕ}
    (hwt : ∀ μ, (G.lab μ).isSome → 0 < wt μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : Sym2 V → ℝ} (hε : ∀ μ e, G.lab μ = some e → ε e = α ^ wt μ) :
    (G.weightedBlossomRunDecoder wt hwt).IsMinCost (G.linkCost ε) := by
  have hlog : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα0 hα1)
  have hcost : ∀ x : ι → F2, F2.cost (G.linkCost ε) x = (-Real.log α) * F2.cost (G.natCost wt) x :=
    fun x => by
      simp only [F2.cost, mul_sum]
      refine sum_congr rfl fun μ _ => ?_
      split_ifs with hx
      · simp
      · exact G.linkCost_eq_mul_natCost hε μ
  obtain ⟨hcons, hmin⟩ := G.isMinCost_weightedBlossomRunDecoder hpos hwt
  refine ⟨hcons, fun f e he => ?_⟩
  rw [hcost, hcost]
  exact mul_le_mul_of_nonneg_left (hmin f e he) hlog.le

/-- Canonical `Costed` unit-weight blossom decoder on `G`. -/
noncomputable def blossomCosted (σ : Con → F2) : Costed (ι → F2) :=
  G.weightedBlossomCosted (fun _ => 1) (fun _ _ => Nat.one_pos) σ

/-- **Concrete unit-weight `Decoder P` powered by `Edmonds.Blossom.Impl.run`**. -/
noncomputable def blossomRunDecoder : Decoder P :=
  G.weightedBlossomRunDecoder (fun _ => 1) (fun _ _ => Nat.one_pos)

/-- `G.blossomRunDecoder` is a minimum-cost decoder for unit link costs. -/
theorem isMinCost_blossomRunDecoder (hpos : Function.Injective G.pos) :
    G.blossomRunDecoder.IsMinCost G.unitCost :=
  G.isMinCost_weightedBlossomRunDecoder hpos (fun _ _ => Nat.one_pos)

/-- Equivalent form with cost `(G.lab μ).elim 0 fun _ => 1`. -/
theorem isMinCost_blossomRunDecoder_elim (hpos : Function.Injective G.pos) :
    G.blossomRunDecoder.IsMinCost fun μ => (G.lab μ).elim 0 fun _ => 1 := by
  have heq : (fun μ => (G.lab μ).elim (0 : ℝ) fun _ => 1) = G.unitCost :=
    funext fun μ => (G.unitCost_eq_elim μ).symm
  rw [heq]
  exact G.isMinCost_blossomRunDecoder hpos

end Canonical

end MatchingGraph
