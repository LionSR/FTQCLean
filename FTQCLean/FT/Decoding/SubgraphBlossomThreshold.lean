/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTConsistency
import FTQCLean.FT.Counting.MatchingGraphBlossom
import FTQCLean.FT.Decoding.ReliableProductSubgraph

/-!
# Concrete Edmonds' blossom threshold on reliable-product decoding subgraphs

Cain et al., arXiv:2505.13587v2, Appendix *Proof details*, Theorem *single product* and the
complete-basis subgraph-matching assembly for transversal Clifford circuits on the surface code.

## Main results

1. **Universal Edmonds' blossom minimum-weight decoder for matchable `DistProblem`s:**
   * `DistProblem.toBoundaryMatchingGraph`: any `DistProblem Con Obs ι` whose parity-check matrix
     `H` has column weight at most `2` induces a `MatchingGraph` on `Con ⊕ Unit` with a single
     boundary vertex and injective detector placement `Sum.inl`.
   * `DistProblem.blossomMinWeightDecoder` and `DistProblem.isMinWeight_blossomMinWeightDecoder`:
     wrapping `MatchingGraph.blossomDecoder` (backed by `Edmonds.Blossom.algorithm_correct`) and
     zeroing out unlinked mechanisms produces a concrete `Decoder.IsMinWeight` decoder for *every*
     matchable `DistProblem`, with no assumptions on `L` and no decoder-existence hypothesis.
2. **Cain et al., Theorem *single product* with concrete Edmonds' blossom matching:**
   * `AFT.SectorCircuit.subProblem`: the single-product `DistProblem` on the reliable-product
     decoding subgraph `S.subChecks a`.
   * `AFT.SectorCircuit.subProblem_blossom_failProb_le`: for checks of row weight `≤ 4` and column
     weight `≤ 2`, layers of row and column weight `≤ 2` (so subgraph adjacency degree `Δ ≤ 12`),
     code distance `d ≥ 1`, and any local stochastic noise of rate `0 ≤ p < ((24 * e) ^ 2)⁻¹`
     (`≈ 2.35 × 10⁻⁴`), the concrete Edmonds' blossom decoder on the subgraph fails on the reliable
     product with probability at most
     `(|S.Mech| / (12 * e)) * (24 * e * √p) ^ d / (1 - 24 * e * √p)`.
   * `AFT.FoldCode.surface_singleProduct_blossom_le`: unconditional instantiation for any
     surface-code joint-frame transversal Clifford circuit (`surfaceFoldCode m`) built from
     arbitrary lists of transversal CNOT, fold-`H`, and fold-`S` layers (`d = m + 1`).
3. **Full-circuit output TVD via complete basis + subgraph blossom matching:**
   * `AFT.SectorCircuit.exists_blossomSubgraph_tvDist_le` and
     `AFT.FoldCode.surface_exists_blossomSubgraph_tvDist_le`: choosing a complete basis of
     reliable and frame-randomized parities (`AFT.RecordModel.exists_complete_basis`), decoding
     each reliable basis product independently with its concrete Edmonds' blossom subgraph decoder,
     and transforming back by `V⁻¹` produces a joint output distribution within
     `(#reliableBasis) * (|S.Mech| / (12 * e)) * (24 * e * √p) ^ d / (1 - 24 * e * √p)`
     of the ideal distribution in total variation distance—improving the proved threshold over the
     full hypergraph `(1728 e)⁻²` bound by a factor of `5184` while replacing the abstract
     minimum-weight hypergraph decoder by concrete Edmonds' blossom matching.
-/

open Finset Matrix ComposableFT

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ### Part 1: Universal Edmonds' blossom minimum-weight decoder for column weight ≤ 2 -/

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [DecidableEq Con] [Fintype Obs]
  [Fintype ι] [DecidableEq ι] (P : DistProblem Con Obs ι)

/-- The trivial-observable distance problem sharing `P.H`. -/
def dropObs : DistProblem Con Empty ι where
  H := P.H
  L := 0

open Classical in
/-- Edge assignment for a column-weight-`≤ 2` check matrix on `Con ⊕ Unit`:
a mechanism with `0` checks gets `none`, with `1` check `d` gets the boundary link
`s(inl d, inr ())`, and with `2` checks `d₁ ≠ d₂` gets `s(inl d₁, inl d₂)`. -/
noncomputable def matchLab (μ : ι) : Option (Sym2 (Con ⊕ Unit)) :=
  if h1 : ∃ d : Con, P.H d μ ≠ 0 then
    if h2 : ∃ d₂ : Con, P.H d₂ μ ≠ 0 ∧ d₂ ≠ h1.choose then
      some s(Sum.inl h1.choose, Sum.inl h2.choose)
    else
      some s(Sum.inl h1.choose, Sum.inr ())
  else none

open Classical in
private theorem incidence_matchLab_eq (hcol : ∀ μ, #(univ.filter fun d => P.H d μ ≠ 0) ≤ 2)
    (d : Con) (μ : ι) :
    P.H d μ = (P.matchLab μ).elim 0 (Sym2.incidence {Sum.inl d}) := by
  unfold matchLab
  split_ifs with h1 h2
  · set d₁ := h1.choose
    set d₂ := h2.choose
    have hd₁ : P.H d₁ μ ≠ 0 := h1.choose_spec
    have hd₂ : P.H d₂ μ ≠ 0 := h2.choose_spec.1
    have hne : d₂ ≠ d₁ := h2.choose_spec.2
    have hpair : (univ.filter fun x => P.H x μ ≠ 0) = {d₁, d₂} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_filter.2 ⟨mem_univ _, hd₁⟩
        · rw [Finset.mem_singleton.1 hx]; exact Finset.mem_filter.2 ⟨mem_univ _, hd₂⟩
      · rw [Finset.card_pair hne.symm]; exact hcol μ
    have hiff : P.H d μ ≠ 0 ↔ d = d₁ ∨ d = d₂ := by
      have hm : d ∈ (univ.filter fun x => P.H x μ ≠ 0) ↔ d ∈ ({d₁, d₂} : Finset Con) := by
        rw [hpair]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] using hm
    simp only [Option.elim_some, Sym2.incidence_mk, Set.mem_singleton_iff, Sum.inl.injEq]
    by_cases hdd₁ : d = d₁
    · have hH1 : P.H d μ = 1 :=
        (F2.eq_zero_or_eq_one (P.H d μ)).resolve_left (hiff.2 (Or.inl hdd₁))
      rw [hH1, hdd₁, ite_eq_left rfl, ite_eq_right hne, add_zero]
    · by_cases hdd₂ : d = d₂
      · have hH1 : P.H d μ = 1 :=
          (F2.eq_zero_or_eq_one (P.H d μ)).resolve_left (hiff.2 (Or.inr hdd₂))
        rw [hH1, hdd₂, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
      · have hH0 : P.H d μ = 0 := by
          by_contra hne0
          exact (hiff.1 hne0).elim hdd₁ hdd₂
        rw [hH0, ite_eq_right (Ne.symm hdd₁), ite_eq_right (Ne.symm hdd₂), add_zero]
  · set d₁ := h1.choose
    have hd₁ : P.H d₁ μ ≠ 0 := h1.choose_spec
    push Not at h2
    simp only [Option.elim_some, Sym2.incidence_mk, Set.mem_singleton_iff, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, add_zero]
    by_cases hdd₁ : d = d₁
    · have hH1 : P.H d μ = 1 :=
        (F2.eq_zero_or_eq_one (P.H d μ)).resolve_left (hdd₁ ▸ hd₁)
      rw [hH1, hdd₁, ite_eq_left rfl]
    · have hH0 : P.H d μ = 0 := by
        by_contra hne0
        exact hdd₁ (h2 d hne0)
      rw [hH0, ite_eq_right (Ne.symm hdd₁)]
  · push Not at h1
    simp [h1 d]

open Classical in
/-- Any `DistProblem` whose parity-check matrix `H` has column weight `≤ 2` forms a
`MatchingGraph` on `Con ⊕ Unit` with injective detector map `Sum.inl`. -/
noncomputable def toBoundaryMatchingGraph
    (hcol : ∀ μ, #(univ.filter fun d => P.H d μ ≠ 0) ≤ 2) :
    MatchingGraph P.dropObs (Con ⊕ Unit) where
  pos := Sum.inl
  A := ∅
  B := {Sum.inr ()}
  lab := P.matchLab
  H_eq := P.incidence_matchLab_eq hcol
  L_eq o := o.elim
  interior μ e he v hv _ hvB := by
    rcases v with d | u
    · exact ⟨d, rfl⟩
    · cases u; exact absurd rfl hvB
  pos_notMem d h := by simp at h

open Classical in
/-- Concrete Edmonds' blossom minimum-weight decoder for any `DistProblem` with column weight `≤ 2`.
Zeroes out mechanisms with empty check column (`lab μ = none`) so that unit link cost equals
Hamming weight on the decoder's output. -/
noncomputable def blossomMinWeightDecoder
    (hcol : ∀ μ, #(univ.filter fun d => P.H d μ ≠ 0) ≤ 2) : Decoder P where
  decode s μ :=
    if ((P.toBoundaryMatchingGraph hcol).lab μ).isSome then
      (P.toBoundaryMatchingGraph hcol).blossomDecoder.decode s μ
    else 0

open Classical in
/-- **Universal Edmonds' blossom optimality**: for every `DistProblem` with check column weight
`≤ 2`, `P.blossomMinWeightDecoder hcol` is a minimum-weight decoder (`Decoder.IsMinWeight`),
backed by `Edmonds.Blossom.algorithm_correct`. -/
theorem isMinWeight_blossomMinWeightDecoder
    (hcol : ∀ μ, #(univ.filter fun d => P.H d μ ≠ 0) ≤ 2) :
    (P.blossomMinWeightDecoder hcol).IsMinWeight := by
  let G := P.toBoundaryMatchingGraph hcol
  have hspec := G.isMinCost_blossomDecoder Sum.inl_injective
  have hH_clean : ∀ (x : ι → F2),
      P.H *ᵥ (fun μ => if (G.lab μ).isSome then x μ else 0) = P.H *ᵥ x := by
    intro x
    funext d
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs with hsome
    · rfl
    · have hnone : G.lab μ = none := Option.not_isSome_iff_eq_none.1 hsome
      have h0 : P.H d μ = 0 := by
        have := G.H_eq d μ
        rw [hnone] at this
        exact this
      simp [h0]
  have hcost_clean : ∀ (x : ι → F2),
      (hammingNorm (fun μ => if (G.lab μ).isSome then x μ else 0) : ℝ) =
        F2.cost G.unitCost x := by
    intro x
    simp only [hammingNorm, F2.cost, MatchingGraph.unitCost, MatchingGraph.natCost,
      Nat.cast_one, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hsome : (G.lab μ).isSome <;> by_cases hx : x μ = 0 <;> simp [hsome, hx]
  have hcost_le : ∀ (e : ι → F2), F2.cost G.unitCost e ≤ (hammingNorm e : ℝ) := by
    intro e
    simp only [hammingNorm, F2.cost, MatchingGraph.unitCost, MatchingGraph.natCost,
      Nat.cast_one, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun μ _ => ?_
    by_cases hsome : (G.lab μ).isSome <;> by_cases he : e μ = 0 <;> simp [hsome, he]
  refine ⟨fun f => ?_, fun f e he => ?_⟩
  · change P.H *ᵥ (fun μ => if (G.lab μ).isSome then
        G.blossomDecoder.decode (P.H *ᵥ f) μ else 0) = P.H *ᵥ f
    rw [hH_clean]
    exact hspec.1 f
  · have hmin : F2.cost G.unitCost (G.blossomDecoder.decode (P.H *ᵥ f)) ≤
        F2.cost G.unitCost e := hspec.2 f e he
    have hreal : (hammingNorm ((P.blossomMinWeightDecoder hcol).decode (P.H *ᵥ f)) : ℝ) ≤
        (hammingNorm e : ℝ) := by
      change (hammingNorm (fun μ => if (G.lab μ).isSome then
          G.blossomDecoder.decode (P.H *ᵥ f) μ else 0) : ℝ) ≤ _
      rw [hcost_clean]
      exact hmin.trans (hcost_le e)
    exact_mod_cast hreal

end DistProblem

/-! ### Part 2: Cain et al. Theorem *single product* with Edmonds' blossom matching -/

namespace AFT

namespace SectorCircuit

variable {β ι κ Lg : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype Lg] [DecidableEq Lg] (S : SectorCircuit β ι κ Lg)

/-- The single-product decoding problem on the reliable-product decoding subgraph `S.subChecks a`
tracking the logical parity `(a, ℓ)`. -/
def subProblem (a : β → F2) (ℓ : Lg) : DistProblem (S.subChecks a) Unit S.Mech where
  H d μ := S.recordModel.problem.H d.val μ
  L _ μ := ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun (Pi.single μ 1)) (b, ℓ)

theorem subProblem_H_mulVec (a : β → F2) (ℓ : Lg) (f : S.Mech → F2) (d : S.subChecks a) :
    ((S.subProblem a ℓ).H *ᵥ f) d = (S.recordModel.problem.H *ᵥ f) d.val := rfl

theorem subProblem_L_mulVec (a : β → F2) (ℓ : Lg) (f : S.Mech → F2) :
    ((S.subProblem a ℓ).L *ᵥ f) () =
      ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ℓ) := by
  let φ : (S.Mech → F2) →ₗ[F2] F2 :=
    { toFun := fun g => ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun g) (b, ℓ)
      map_add' := fun g₁ g₂ => by
        have hadd : S.recordModel.out *ᵥ S.faultFun (g₁ + g₂) =
            S.recordModel.out *ᵥ S.faultFun g₁ + S.recordModel.out *ᵥ S.faultFun g₂ := by
          change (S.recordModel.out.mulVecLin ∘ₗ S.faultLin) (g₁ + g₂) = _
          rw [map_add]; rfl
        simp only [hadd, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        have hsmul : S.recordModel.out *ᵥ S.faultFun (c • g) =
            c • (S.recordModel.out *ᵥ S.faultFun g) := by
          change (S.recordModel.out.mulVecLin ∘ₗ S.faultLin) (c • g) = _
          rw [map_smul]; rfl
        simp only [hsmul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  have hdecomp : f = ∑ μ : S.Mech, f μ • Pi.single μ (1 : F2) := by
    funext μ
    simp [Finset.sum_apply, Pi.single_apply]
  calc ((S.subProblem a ℓ).L *ᵥ f) ()
      = ∑ μ : S.Mech, φ (Pi.single μ 1) * f μ := rfl
    _ = ∑ μ : S.Mech, f μ • φ (Pi.single μ 1) :=
        Finset.sum_congr rfl fun μ _ => by rw [smul_eq_mul, mul_comm]
    _ = φ (∑ μ : S.Mech, f μ • Pi.single μ 1) := by rw [map_sum]; simp [map_smul]
    _ = φ f := by rw [← hdecomp]

theorem subProblem_colWeightLe_two (hcol : S.check.ColWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (ℓ : Lg) (μ : S.Mech) :
    #(univ.filter fun d => (S.subProblem a ℓ).H d μ ≠ 0) ≤ 2 :=
  S.card_subEnds_le_two hcol hlc a μ

theorem subProblem_rowWeightLe_seven (hrow : S.check.RowWeightLe 4)
    (hlr : ∀ n, (S.layer n).RowWeightLe 2) (a : β → F2) (ℓ : Lg) (d : S.subChecks a) :
    hammingNorm ((S.subProblem a ℓ).H.row d) ≤ 7 := by
  have heq : hammingNorm ((S.subProblem a ℓ).H.row d) = #{μ : S.Mech | d ∈ S.subEnds a μ} := by
    rw [hammingNorm]
    congr 1
    ext μ
    simp only [subEnds, subProblem, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨mem_univ _, h⟩⟩
  rw [heq]
  exact S.card_filter_mem_subEnds_le_seven hrow hlr a d

noncomputable instance (a : β → F2) (ℓ : Lg) :
    DecidableRel (S.subProblem a ℓ).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem subProblem_degree_le_twelve (hrow : S.check.RowWeightLe 4)
    (hcol : S.check.ColWeightLe 2) (hlr : ∀ n, (S.layer n).RowWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (ℓ : Lg) (μ : S.Mech) :
    ((S.subProblem a ℓ).adjGraph.neighborFinset μ).card ≤ 12 := by
  have h := (S.subProblem a ℓ).degree_adjGraph_le (r := 7) (c := 2)
    (S.subProblem_rowWeightLe_seven hrow hlr a ℓ)
    (fun v => S.subProblem_colWeightLe_two hcol hlc a ℓ v) μ
  simpa using h

/-- Concrete Edmonds' blossom decoder for the reliable-product decoding subgraph. -/
noncomputable def subProblemBlossomDecoder (hcol : S.check.ColWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (ℓ : Lg) :
    Decoder (S.subProblem a ℓ) :=
  (S.subProblem a ℓ).blossomMinWeightDecoder (S.subProblem_colWeightLe_two hcol hlc a ℓ)

theorem isMinWeight_subProblemBlossomDecoder (hcol : S.check.ColWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2) (a : β → F2) (ℓ : Lg) :
    (S.subProblemBlossomDecoder hcol hlc a ℓ).IsMinWeight :=
  (S.subProblem a ℓ).isMinWeight_blossomMinWeightDecoder (S.subProblem_colWeightLe_two hcol hlc a ℓ)

/-- The packaged `AFTModel` (with `Δ = 12`, `t = 1`) of the reliable-product decoding subgraph. -/
def subAFTModel {d : ℕ} (hd : 0 < d) (hrow : S.check.RowWeightLe 4)
    (hcol : S.check.ColWeightLe 2) (hlr : ∀ n, (S.layer n).RowWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (ℓ : Lg) : AFTModel (S.subChecks a) Unit S.Mech where
  problem := S.subProblem a ℓ
  d := d
  hd_pos := hd
  t := 1
  ht_pos := one_pos
  dist_spread f hf := by
    rw [one_mul]
    have hsub : ∀ d' : S.subChecks a, (S.recordModel.problem.H *ᵥ f) d'.val = 0 := fun d' => by
      have := congrFun hf.1 d'
      simpa only [subProblem_H_mulVec, Pi.zero_apply] using this
    have hflip : ∑ b, a b * (S.recordModel.out *ᵥ S.faultFun f) (b, ℓ) ≠ 0 := by
      intro h0
      apply hf.2
      funext u
      cases u
      rw [S.subProblem_L_mulVec, h0]; rfl
    exact S.dist_le_hammingNorm_of_subChecks_eq_zero hdist hinit ℓ f hsub hflip
  Δ := 12
  hΔ_pos := by omega
  degree_le := S.subProblem_degree_le_twelve hrow hcol hlr hlc a ℓ
  V := Fintype.card S.Mech
  card_le := le_rfl

/-- **Cain et al., arXiv:2505.13587v2, Theorem *single product* with concrete Edmonds' blossom
matching**: for any reliable logical product `a` of a transversal circuit with check weights
`(4, 2)` and layer weights `(2, 2)`, and any local stochastic noise `w` of rate
`0 ≤ p < ((24 * e) ^ 2)⁻¹ ≈ 2.35 × 10⁻⁴`, the concrete Edmonds' blossom decoder on the matchable
decoding subgraph fails with probability at most
`(|S.Mech| / (12 * e)) * (24 * e * √p) ^ d / (1 - 24 * e * √p)`. -/
theorem subProblem_blossom_failProb_le {d : ℕ} (hd : 0 < d) (hrow : S.check.RowWeightLe 4)
    (hcol : S.check.ColWeightLe 2) (hlr : ∀ n, (S.layer n).RowWeightLe 2)
    (hlc : ∀ n, (S.layer n).ColWeightLe 2)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    {a : β → F2}
    (hinit : ∀ b, S.frameBlk b = true → S.backProp a ⟨0, Nat.zero_lt_succ _⟩ b = 0)
    (ℓ : Lg) {w : Finset S.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((24 * Real.exp 1) ^ 2)⁻¹) :
    let P := S.subProblem a ℓ
    let dec := S.subProblemBlossomDecoder hcol hlc a ℓ
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
        (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p) := by
  let M := S.subAFTModel hd hrow hcol hlr hlc hdist hinit ℓ
  have hth : M.threshold = ((24 * Real.exp 1) ^ 2)⁻¹ := by
    simp only [M, AFTModel.threshold, subAFTModel]
    ring_nf
  have heff : M.effDist = d := by
    change (d + 1 - 1) / 1 = d
    omega
  have h := M.prob_logicalFail_le_of_isMinWeight
    (S.isMinWeight_subProblemBlossomDecoder hcol hlc a ℓ) hw hp0 (hth ▸ hp)
  rw [heff] at h
  exact h.trans_eq (by simp only [M, subAFTModel]; ring)

/-! ### Part 3: Full-circuit TVD via complete basis + subgraph Edmonds' blossom matching -/

private theorem basisRowMulVec_bijective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (B : Module.Basis ι F2 (α → F2)) :
    Function.Bijective (Matrix.mulVecLin (fun i a => B i a : Matrix ι α F2)) := by
  let V : Matrix ι α F2 := fun i a => B i a
  have hV_inj : Function.Injective V.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hdot : ∀ v : α → F2, v ⬝ᵥ x = 0 := by
      intro v
      have hv : v = ∑ i, B.repr v i • B i := (B.sum_repr v).symm
      rw [hv, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (V *ᵥ x) i = 0 := congrFun hx i
      simp only [smul_dotProduct, smul_eq_mul]
      change B.repr v i * (V *ᵥ x) i = 0
      rw [hi, mul_zero]
    funext a
    simpa [dotProduct, Pi.single_apply] using hdot (Pi.single a 1)
  have hV_card : Fintype.card ι = Fintype.card α := by
    have h1 := Module.finrank_eq_card_basis B
    have h2 : Module.finrank F2 (α → F2) = Fintype.card α := by simp
    omega
  exact ⟨hV_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hV_card])).1 hV_inj⟩

/-- **Cain et al., arXiv:2505.13587v2, complete-basis subgraph-matching TVD theorem** (for
single-logical-qubit blocks `Lg = Unit`): decomposing all outputs into a complete basis of
reliable and frame-randomized parities (`AFT.RecordModel.exists_complete_basis`), decoding each
reliable basis product independently by concrete Edmonds' blossom matching on its matchable
decoding subgraph, and transforming back gives a joint decoded output distribution within
`(|β| : ℝ) * (|S.Mech| / (12 * e)) * (24 * e * √p) ^ d / (1 - 24 * e * √p)` of the ideal
distribution in total variation distance for all `0 ≤ p < ((24 * e) ^ 2)⁻¹`. -/
theorem exists_blossomSubgraph_tvDist_le {β ι κ : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : SectorCircuit β ι κ Unit) {d : ℕ} (hd : 0 < d)
    (hrow : S.check.RowWeightLe 4) (hcol : S.check.ColWeightLe 2)
    (hlr : ∀ n, (S.layer n).RowWeightLe 2) (hlc : ∀ n, (S.layer n).ColWeightLe 2)
    (hdist : ∀ x : ι → F2, S.check *ᵥ x = 0 → ∀ ℓ, S.logical ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => S.logical ℓ) :
    ∃ (decodeOut : (S.Meas → F2) → (β × Unit → F2)),
      ∀ {w : Finset S.Mech → ℝ} {p : ℝ},
        (∀ Φ, 0 ≤ w Φ) → (∑ Φ, w Φ = 1) →
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p < ((24 * Real.exp 1) ^ 2)⁻¹ →
        tvDist (fun o => ∑ Φ, w Φ * frameLaw
            (fun g => decodeOut (S.recordModel.record g (F2.indicator Φ))) o)
          S.recordModel.idealDist ≤
          (Fintype.card β : ℝ) * ((Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
            (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p)) := by
  classical
  let M := S.recordModel
  obtain ⟨C, hC, _, _⟩ := M.exists_complete_basis
  let bRel := Module.finBasis F2 M.reliable
  let bC := Module.finBasis F2 C
  let rRel := Module.finrank F2 M.reliable
  let rC := Module.finrank F2 C
  -- Combine bases of `M.reliable` and `C` into a basis of `β × Unit → F2`
  let eSum : (M.reliable × C) ≃ₗ[F2] (β × Unit → F2) :=
    Submodule.prodEquivOfIsCompl M.reliable C hC
  let B : Module.Basis (Fin rRel ⊕ Fin rC) F2 (β × Unit → F2) :=
    (bRel.prod bC).map eSum
  -- Row matrix `V` indexed by `Fin rRel ⊕ Fin rC` whose rows are the basis vectors `B i`
  let V : Matrix (Fin rRel ⊕ Fin rC) (β × Unit) F2 := fun i o => B i o
  let Vinv : (Fin rRel ⊕ Fin rC → F2) ≃ₗ[F2] (β × Unit → F2) :=
    (LinearEquiv.ofBijective V.mulVecLin (basisRowMulVec_bijective B)).symm
  -- For each reliable basis vector `i : Fin rRel`, build its concrete Edmonds' blossom decoder
  let aRel : Fin rRel → β → F2 := fun i b => (bRel i).val (b, ())
  let decRel : ∀ i : Fin rRel, Decoder (S.subProblem (aRel i) ()) :=
    fun i => S.subProblemBlossomDecoder hcol hlc (aRel i) ()
  let decodeBasis : (S.Meas → F2) → (Fin rRel ⊕ Fin rC → F2) := fun z =>
    Sum.elim
      (fun i =>
        let syn : S.subChecks (aRel i) → F2 := fun d => (M.det *ᵥ z) d.val
        let corr := (decRel i).decode syn
        (bRel i).val ⬝ᵥ (M.out *ᵥ z) + ((S.subProblem (aRel i) ()).L *ᵥ corr) ())
      (fun j => (bC j).val ⬝ᵥ (M.out *ᵥ z))
  let decodeOut : (S.Meas → F2) → (β × Unit → F2) := fun z => Vinv (decodeBasis z)
  -- Surjectivity of `productValues` on the complement basis `bC`
  have hsurjC : Function.Surjective (M.productValues fun j => (bC j).val) := by
    refine M.productValues_surjective (fun j => (bC j).val) fun a ha => ?_
    have hmemC : ∑ j, a j • (bC j).val ∈ C :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).property
    have h0 : ∑ j, a j • (bC j).val = 0 := by
      have := hC.disjoint
      rw [Submodule.disjoint_def] at this
      exact this _ ha hmemC
    have hindC : LinearIndependent F2 (fun j => (bC j).val) :=
      bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
    exact funext ((Fintype.linearIndependent_iff.1 hindC) a h0)
  refine ⟨decodeOut, fun {w p} hw0 hw1 hls hp0 hp => ?_⟩
  let failAt : Fin rRel → Finset S.Mech → Prop := fun i Φ =>
    let P := S.subProblem (aRel i) ()
    P.L *ᵥ (F2.indicator Φ + (decRel i).decode (P.H *ᵥ F2.indicator Φ)) ≠ 0
  let bad : Finset S.Mech → Prop := fun Φ => ∃ i : Fin rRel, failAt i Φ
  have hmix :
      tvDist (fun o => ∑ Φ, w Φ * frameLaw
          (fun g => decodeOut (M.record g (F2.indicator Φ))) o)
        M.idealDist ≤ ∑ Φ with bad Φ, w Φ := by
    refine ComposableFT.tvDist_mixture_le_pred hw0 hw1
      (fun Φ => ⟨fun o => frameLaw_nonneg _ o, sum_frameLaw _⟩)
      ⟨fun o => frameLaw_nonneg _ o, M.sum_idealDist⟩ bad fun Φ hgood => ?_
    simp only [bad, not_exists] at hgood
    set f : S.Mech → F2 := F2.indicator Φ
    -- Pick a frame shift `h` matching the fault effect on all complement basis vectors `bC`
    obtain ⟨h, hh⟩ := hsurjC (fun j => (bC j).val ⬝ᵥ (M.out *ᵥ (M.fault *ᵥ f)))
    have hshift : (fun g : S.Frame → F2 => decodeOut (M.record g f)) =
        fun g => M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)) := by
      funext g
      apply Vinv.symm.injective
      change Vinv.symm (Vinv (decodeBasis (M.record g f))) = _
      rw [Vinv.symm_apply_apply]
      funext idx
      change decodeBasis (M.record g f) idx = (V *ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)))) idx
      rcases idx with i | j
      · -- Reliable basis vector `i`: blossom decoder succeeded, and `h` has zero frame logical
        have hVi : V (.inl i) = (bRel i).val := by
          funext o
          simp [V, B, eSum]
        change (bRel i).val ⬝ᵥ (M.out *ᵥ M.record g f) +
            ((S.subProblem (aRel i) ()).L *ᵥ
              (decRel i).decode (fun d => (M.det *ᵥ M.record g f) d.val)) () =
          (V *ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)))) (.inl i)
        have hsyn : (fun d : S.subChecks (aRel i) => (M.det *ᵥ M.record g f) d.val) =
            (S.subProblem (aRel i) ()).H *ᵥ f := by
          funext d
          rw [M.det_record, ← RecordModel.problem_H_mulVec]
          rfl
        rw [hsyn]
        have hgood_i : ((S.subProblem (aRel i) ()).L *ᵥ
            (f + (decRel i).decode ((S.subProblem (aRel i) ()).H *ᵥ f))) () = 0 := by
          have h0 : (S.subProblem (aRel i) ()).L *ᵥ
              (f + (decRel i).decode ((S.subProblem (aRel i) ()).H *ᵥ f)) = 0 := by
            by_contra hne; exact hgood i hne
          exact congrFun h0 ()
        have hdec_eq : ((S.subProblem (aRel i) ()).L *ᵥ
            (decRel i).decode ((S.subProblem (aRel i) ()).H *ᵥ f)) () =
            ((S.subProblem (aRel i) ()).L *ᵥ f) () := by
          rw [Matrix.mulVec_add, Pi.add_apply] at hgood_i
          set u := ((S.subProblem (aRel i) ()).L *ᵥ f) ()
          set v := ((S.subProblem (aRel i) ()).L *ᵥ
            (decRel i).decode ((S.subProblem (aRel i) ()).H *ᵥ f)) ()
          rw [← add_zero v, ← F2.add_self u, ← add_assoc, add_comm v u, hgood_i, zero_add]
        rw [hdec_eq, S.subProblem_L_mulVec]
        have hL_eq : ∑ b, aRel i b * (M.out *ᵥ S.faultFun f) (b, ()) =
            (bRel i).val ⬝ᵥ (M.out *ᵥ (M.fault *ᵥ f)) := by
          rw [S.fault_mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => by simp [aRel]
        rw [hL_eq]
        have hrel_h : (bRel i).val ⬝ᵥ (M.out *ᵥ (M.frame *ᵥ h)) = 0 := by
          have hmem : (bRel i).val ᵥ* M.frameLogical = 0 := (bRel i).property
          calc (bRel i).val ⬝ᵥ (M.out *ᵥ (M.frame *ᵥ h))
              = (bRel i).val ⬝ᵥ (M.frameLogical *ᵥ h) := by
                  rw [RecordModel.frameLogical, mulVec_mulVec]
            _ = ((bRel i).val ᵥ* M.frameLogical) ⬝ᵥ h := dotProduct_mulVec _ _ _
            _ = 0 := by rw [hmem, zero_dotProduct]
        have hRHS : (V *ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)))) (.inl i) =
            (bRel i).val ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h))) := by
          change (V (.inl i)) ⬝ᵥ _ = _; rw [hVi]
        rw [hRHS]
        simp only [RecordModel.record, mulVec_add, dotProduct_add, hrel_h, add_zero,
          add_assoc, F2.add_self]
      · -- Complement basis vector `j`: frame shift `h` absorbs the fault parity exactly
        have hVj : V (.inr j) = (bC j).val := by
          funext o
          simp [V, B, eSum]
        have hRHS : (V *ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h)))) (.inr j) =
            (bC j).val ⬝ᵥ (M.out *ᵥ (M.ref + M.frame *ᵥ (g + h))) := by
          change (V (.inr j)) ⬝ᵥ _ = _; rw [hVj]
        change (bC j).val ⬝ᵥ (M.out *ᵥ M.record g f) = _
        have hhj : (bC j).val ⬝ᵥ (M.out *ᵥ (M.frame *ᵥ h)) =
            (bC j).val ⬝ᵥ (M.out *ᵥ (M.fault *ᵥ f)) := by
          have := congrFun hh j
          simpa [RecordModel.productValues, RecordModel.frameLogical, mulVec_mulVec] using this
        rw [hRHS]
        simp only [RecordModel.record, mulVec_add, dotProduct_add, hhj, add_assoc]
    -- Reindex `frameLaw` by the bijection `g ↦ g + h`
    change frameLaw (fun g => decodeOut (M.record g f)) =
      frameLaw (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ g))
    rw [hshift]
    exact frameLaw_comp_add (fun g => M.out *ᵥ (M.ref + M.frame *ᵥ g)) h
  -- Union bound over the `rRel ≤ |β|` reliable basis products
  have hunion : ∑ Φ with bad Φ, w Φ ≤ ∑ i : Fin rRel, ∑ Φ with failAt i Φ, w Φ := by
    have hsub : (univ.filter fun Φ => bad Φ) ⊆ univ.biUnion fun i : Fin rRel =>
        univ.filter fun Φ => failAt i Φ := by
      intro Φ hΦ
      obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hΦ).2
      exact Finset.mem_biUnion.2 ⟨i, mem_univ i, Finset.mem_filter.2 ⟨mem_univ _, hi⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw0 _).trans
      (Finset.sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => hw0 _)
  have heach : ∀ i : Fin rRel, ∑ Φ with failAt i Φ, w Φ ≤
      (Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
        (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p) := fun i =>
    S.subProblem_blossom_failProb_le hd hrow hcol hlr hlc hdist
      (S.backProp_zero_of_reliable hind ⟨(bRel i).val, (bRel i).property⟩ ()) () hls hp0 hp
  have hrRel_le : (rRel : ℝ) ≤ Fintype.card β := by
    have hle : rRel ≤ Fintype.card β := by
      calc rRel = Module.finrank F2 M.reliable := rfl
        _ ≤ Module.finrank F2 (β × Unit → F2) := Submodule.finrank_le _
        _ = Fintype.card β := by simp
    exact_mod_cast hle
  have hsingle_nn : 0 ≤ (Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
      (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p) := by
    have h24 : 24 * Real.exp 1 * Real.sqrt p < 1 := by
      have hpos : (0 : ℝ) < 24 * Real.exp 1 := by positivity
      have hsq : (24 * Real.exp 1 * Real.sqrt p) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hp0, one_pow]
        rw [inv_eq_one_div, lt_div_iff₀ (pow_pos hpos 2)] at hp
        linarith
      nlinarith [mul_nonneg hpos.le (Real.sqrt_nonneg p)]
    have hden : 0 < 1 - 24 * Real.exp 1 * Real.sqrt p := by linarith
    positivity
  calc tvDist _ _
      ≤ ∑ Φ with bad Φ, w Φ := hmix
    _ ≤ ∑ i : Fin rRel, ∑ Φ with failAt i Φ, w Φ := hunion
    _ ≤ ∑ _i : Fin rRel, ((Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
          (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p)) :=
        Finset.sum_le_sum fun i _ => heach i
    _ = (rRel : ℝ) * ((Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
          (24 * Real.exp 1 * Real.sqrt p) ^ d / (1 - 24 * Real.exp 1 * Real.sqrt p)) := by
        simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hrRel_le hsingle_nn

end SectorCircuit

/-! ### Part 4: Unconditional surface-code transversal Clifford instantiations -/

namespace FoldCode

private theorem surfaceCodeZLog_linearIndependent' (m : ℕ) :
    LinearIndependent F2 fun (_ : Unit) => surfaceCodeZLog m := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  rw [Fintype.sum_unique] at hg
  cases u
  rcases smul_eq_zero.1 hg with h0 | h0
  · exact h0
  · exact absurd h0 (surfaceCodeZLog_ne_zero m)

/-- **Cain et al., arXiv:2505.13587v2, Theorem *single product* on surface-code transversal
Clifford circuits**: for `C = (surfaceFoldCode m).circuit ls pb xb` built from any list `ls` of
transversal CNOT, fold-`H`, and fold-`S` layers, and any reliable logical product `c`, the
concrete Edmonds' blossom decoder on the matchable decoding subgraph fails with probability at
most `(|Mech| / (12 * e)) * (24 * e * √p) ^ (m + 1) / (1 - 24 * e * √p)` for every local
stochastic noise `w` of rate `0 ≤ p < ((24 * e) ^ 2)⁻¹ ≈ 2.35 × 10⁻⁴`. -/
theorem surface_singleProduct_blossom_le {m B : ℕ} (ls : List (JLayer B))
    (pb xb : Fin B → Bool)
    (c : ((surfaceFoldCode m).circuit ls pb xb).sector.recordModel.ReliableParity)
    {w : Finset ((surfaceFoldCode m).circuit ls pb xb).sector.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < ((24 * Real.exp 1) ^ 2)⁻¹) :
    let S := ((surfaceFoldCode m).circuit ls pb xb).sector
    let a : Fin B × Bool → F2 := fun b => c.val (b, ())
    let P := S.subProblem a ()
    let dec := S.subProblemBlossomDecoder (colWeightLe_surfaceCodeHZ m)
      (circuit_colWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb)) a ()
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
        (24 * Real.exp 1 * Real.sqrt p) ^ (m + 1) / (1 - 24 * Real.exp 1 * Real.sqrt p) := by
  let S := ((surfaceFoldCode m).circuit ls pb xb).sector
  exact S.subProblem_blossom_failProb_le (d := m + 1) (Nat.succ_pos m)
    (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m)
    (circuit_rowWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb))
    (circuit_colWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb))
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (S.backProp_zero_of_reliable (surfaceCodeZLog_linearIndependent' m) c ()) () hw hp0 hp

/-- **Cain et al., arXiv:2505.13587v2, complete-basis subgraph Edmonds' blossom TVD bound on
surface-code transversal Clifford circuits**: for `C = (surfaceFoldCode m).circuit ls pb xb`
built from any list `ls` of transversal CNOT, fold-`H`, and fold-`S` layers, there is an explicit
complete-basis decoder built entirely from concrete Edmonds' blossom matching on matchable
reliable-product subgraphs whose joint decoded output distribution is within
`(2 * B : ℝ) * (|Mech| / (12 * e)) * (24 * e * √p) ^ (m + 1) / (1 - 24 * e * √p)`
of the ideal output distribution for every local stochastic noise of rate
`0 ≤ p < ((24 * e) ^ 2)⁻¹ ≈ 2.35 × 10⁻⁴`. -/
theorem surface_exists_blossomSubgraph_tvDist_le {m B : ℕ} (ls : List (JLayer B))
    (pb xb : Fin B → Bool) :
    let S := ((surfaceFoldCode m).circuit ls pb xb).sector
    ∃ (decodeOut : (S.Meas → F2) → ((Fin B × Bool) × Unit → F2)),
      ∀ {w : Finset S.Mech → ℝ} {p : ℝ},
        (∀ Φ, 0 ≤ w Φ) → (∑ Φ, w Φ = 1) →
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p < ((24 * Real.exp 1) ^ 2)⁻¹ →
        tvDist (fun o => ∑ Φ, w Φ * frameLaw
            (fun g => decodeOut (S.recordModel.record g (F2.indicator Φ))) o)
          S.recordModel.idealDist ≤
          (2 * B : ℝ) * ((Fintype.card S.Mech : ℝ) / (12 * Real.exp 1) *
            (24 * Real.exp 1 * Real.sqrt p) ^ (m + 1) / (1 - 24 * Real.exp 1 * Real.sqrt p)) := by
  let S := ((surfaceFoldCode m).circuit ls pb xb).sector
  obtain ⟨dec, hdec⟩ := S.exists_blossomSubgraph_tvDist_le (d := m + 1) (Nat.succ_pos m)
    (rowWeightLe_surfaceCodeHZ m) (colWeightLe_surfaceCodeHZ m)
    (circuit_rowWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb))
    (circuit_colWeightLe (Q := surfaceFoldCode m) (pb := pb) (xb := xb))
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m hx hl)
    (surfaceCodeZLog_linearIndependent' m)
  refine ⟨dec, fun {w p} hw0 hw1 hls hp0 hp => (hdec hw0 hw1 hls hp0 hp).trans_eq ?_⟩
  have hcard : (Fintype.card (Fin B × Bool) : ℝ) = 2 * B := by
    simp [Fintype.card_prod]; ring
  rw [hcard]

end FoldCode

end AFT
