/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AFTCNOTLocalStochastic
import FTQCLean.FT.Counting.ToricSpacetimePeierls
import FTQCLean.FT.Decoding.SubgraphBlossomThreshold

/-!
# Local stochastic error propagation through one transversal CNOT on toric blocks

Cain et al., arXiv:2505.13587v2, Appendix *Bounding error propagation in a single CNOT*,
Theorem `thm:local_stochastic`: for a transversal CNOT from the first toric spacetime block
(`Toric.Spacetime`, `L ≥ 2`, `T` noisy syndrome rounds) to a second toric block executed at
round `t₀ : Fin T`, decoding the first block by minimum-weight (Edmonds' blossom) matching
produces a residual closed spacetime chain `s = f + dec₁(H f)` whose error copied across the
CNOT slice into the second block is equivalent—modulo spatial `Z`-stabilizers `(toricCode L hL).C_Z`
outside an exponentially small `O(T L² (20 e √p)^L)` decoding-failure event—to an effective
projected error `propagatedChain` whose support is unconditionally **local stochastic of rate
`4 e³ · 14² · p = 784 e³ p`** for all local stochastic fault laws of rate
`0 ≤ p ≤ (32 e³ · 14³)⁻¹`.

## Construction and proof

1. **Concrete Edmonds' blossom decoders** (`spatialBlossomDecoder`, `spacetimeBlossomDecoder`):
   both the 3D toric spacetime check matrix (`checkMatrix hL T`, row weight `≤ 6`, column weight
   `≤ 2`, adjacency degree `≤ 10`) and the 2D spatial star-check matrix (`spatialProblem hL`,
   row weight `≤ 4`, column weight `≤ 2`, adjacency degree `≤ 6`) have column weight at most `2`,
   so `DistProblem.blossomMinWeightDecoder` provides concrete `Decoder.IsMinWeight` decoders
   backed by `Edmonds.Blossom.algorithm_correct`.
2. **Componentwise minimum-weight slice projection** (`compProj`, `propagatedChain`,
   `propagatedSupp`): decompose the closed residual `s` into its connected components `C` in the
   3D spacetime adjacency graph `Γ₁`. Each component `C` is itself closed (`chainBoundary (ofSet C)
   = 0`), so its accumulated data error before the CNOT (`beforeChain (ofSet C) t₀`) and its
   remaining data error after the CNOT (`afterChain (ofSet C) t₀`) both have spatial star boundary
   equal to the crossing temporal edges `(ofSet C).readout t₀`. Projecting each component to a
   minimum-weight 2D chain `π(C) = dec₀.decode ((ofSet C).readout t₀)` yields:
   * `2 * |π(C)| ≤ |beforeChain| + |afterChain| ≤ |C|` (`two_mul_card_support_compProj_le`);
   * every connected component of `π(C)` in the 2D slice graph `Γ₀` has nonempty boundary inside
     `(ofSet C).readout t₀`, so `C ⊔ supp(π(C))` is connected in `cnotJoinGraph hL cut t₀` of
     maximum degree `z = 14` (`isConnectedFinset_compUnion`);
   * whenever `#C < L`, `beforeChain (ofSet C) t₀ + π(C)` is a spatial cycle of weight `< L` and
     therefore lies in `(toricCode L hL).C_Z` (`beforeChain_add_compProj_mem_C_Z`).
3. **Instantiation of `AFT.OneCNOT.isLocalStochasticSet_propagated`**:
   * `toricCNOT_propagatedSupp_isLocalStochastic` and `toricCNOT_propagatedChain_isLocalStochastic`:
     unconditional `O(p)` local stochasticity (`4 e³ · 14² · p`) for any minimum-weight decoders.
   * `toricCNOT_accumulated_add_propagatedChain_mem_C_Z` and
     `toricCNOT_prob_not_equiv_stabilizer_le`: exact equivalence to the physical accumulated error
     `accumulated (ofSet (F2.support s)) t₀.castSucc.succ` modulo `(toricCode L hL).C_Z` outside
     an event of probability at most `(3 T L² / (10 e)) * (20 e √p)^L / (1 - 20 e √p)`.
   * `toricCNOT_blossom_localStochastic`: concrete Edmonds' blossom statement with zero
     decoder-existence hypotheses, eliminating `docs/paper-gaps/cain25_local_stochastic_cnot.tex`.
-/

open Finset Matrix SmallSetFlip

namespace Toric.Spacetime

variable {L T : ℕ}

/-! ### Part 1: Spatial and spacetime problems, degrees, and concrete blossom decoders -/

/-- The 2D toric star-check decoding problem on a single time slice (`Edge L`), with check matrix
`hgpHX (ringRepCheck L hL) (ringRepCheck L hL)` (row weight `≤ 4`, column weight `≤ 2`). -/
def spatialProblem (hL : 2 ≤ L) : DistProblem (Site L) Empty (Edge L) where
  H := hgpHX (ringRepCheck L hL) (ringRepCheck L hL)
  L := 0

theorem spatialProblem_H_mulVec (hL : 2 ≤ L) (e : Edge L → F2) :
    (spatialProblem hL).H *ᵥ e = boundary e :=
  checks_mulVec_eq_boundary hL e

theorem spatialProblem_rowWeight (hL : 2 ≤ L) : (spatialProblem hL).H.RowWeightLe 4 :=
  rowWeightLe_hgpHX_ringRepCheck L hL

theorem spatialProblem_colWeight (hL : 2 ≤ L) : (spatialProblem hL).H.ColWeightLe 2 :=
  colWeightLe_hgpHX_ringRepCheck L hL

noncomputable instance instDecidableRelSpatialAdj (hL : 2 ≤ L) :
    DecidableRel (spatialProblem hL).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

noncomputable instance instDecidableRelSpacetimeAdj (hL : 2 ≤ L) (cut : Site L) :
    DecidableRel (windingProblem (T := T) hL cut).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem spatialProblem_degree_le_six (hL : 2 ≤ L) (q : Edge L) :
    #((spatialProblem hL).adjGraph.neighborFinset q) ≤ 6 := by
  have h := (spatialProblem hL).degree_adjGraph_le (r := 4) (c := 2)
    (spatialProblem_rowWeight hL) (spatialProblem_colWeight hL) q
  simpa using h

theorem spacetimeProblem_degree_le_ten (hL : 2 ≤ L) (cut : Site L) (b : Location L T) :
    #((windingProblem hL cut).adjGraph.neighborFinset b) ≤ 10 := by
  have h := (windingProblem (T := T) hL cut).degree_adjGraph_le (r := 6) (c := 2)
    (checkMatrix_rowWeight hL) (checkMatrix_colWeight hL) b
  simpa using h

/-- Concrete Edmonds' blossom minimum-weight decoder on the 2D toric slice. -/
noncomputable def spatialBlossomDecoder (hL : 2 ≤ L) : Decoder (spatialProblem hL) :=
  (spatialProblem hL).blossomMinWeightDecoder (spatialProblem_colWeight hL)

theorem isMinWeight_spatialBlossomDecoder (hL : 2 ≤ L) :
    (spatialBlossomDecoder hL).IsMinWeight :=
  (spatialProblem hL).isMinWeight_blossomMinWeightDecoder (spatialProblem_colWeight hL)

/-- Concrete Edmonds' blossom minimum-weight decoder on the 3D toric spacetime block. -/
noncomputable def spacetimeBlossomDecoder (hL : 2 ≤ L) (cut : Site L) :
    Decoder (windingProblem (T := T) hL cut) :=
  (windingProblem hL cut).blossomMinWeightDecoder (checkMatrix_colWeight hL)

theorem isMinWeight_spacetimeBlossomDecoder (hL : 2 ≤ L) (cut : Site L) :
    (spacetimeBlossomDecoder (T := T) hL cut).IsMinWeight :=
  (windingProblem hL cut).isMinWeight_blossomMinWeightDecoder (checkMatrix_colWeight hL)

/-! ### Part 2: Attachment at the CNOT slice and joined graph degree ≤ 14 -/

/-- Attachment relation between a spatial qubit `q : Edge L` on the target CNOT slice and a fault
location `b : Location L T` of the first block: `b` is a crossing temporal readout fault at
`(t₀, v)` for a star site `v` incident to `q`. -/
def cnotAttach (hL : 2 ≤ L) (t₀ : Fin T) (q : Edge L) (b : Location L T) : Prop :=
  ∃ v : Site L, b = Sum.inr (t₀, v) ∧ (spatialProblem hL).H v q ≠ 0

instance instDecidableCnotAttach (hL : 2 ≤ L) (t₀ : Fin T) (q : Edge L) (b : Location L T) :
    Decidable (cnotAttach hL t₀ q b) := by
  unfold cnotAttach
  cases b with
  | inl _ => exact isFalse fun ⟨_, h, _⟩ => Sum.inl_ne_inr h
  | inr p =>
    by_cases ht : p.1 = t₀
    · by_cases hH : (spatialProblem hL).H p.2 q ≠ 0
      · exact isTrue ⟨p.2, by rw [← ht], hH⟩
      · exact isFalse fun ⟨v, hv, hne⟩ => by
          have hp : p = (t₀, v) := Sum.inr.inj hv
          have hv2 : p.2 = v := congrArg Prod.snd hp
          exact hH (hv2 ▸ hne)
    · exact isFalse fun ⟨v, hv, _⟩ => ht (congrArg Prod.fst (Sum.inr.inj hv))

/-- Each qubit of the target slice is attached to at most `2` crossing readout faults (`a = 2`). -/
theorem card_cnotAttach_left_le (hL : 2 ≤ L) (t₀ : Fin T) (q : Edge L) :
    #(univ.filter (cnotAttach hL t₀ q)) ≤ 2 := by
  have hsub : (univ.filter (cnotAttach hL t₀ q)) ⊆
      (univ.filter fun v : Site L => (spatialProblem hL).H v q ≠ 0).image
        (fun v => Sum.inr (t₀, v)) := by
    intro b hb
    obtain ⟨v, rfl, hne⟩ := (mem_filter.1 hb).2
    exact mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, hne⟩, rfl⟩
  calc #(univ.filter (cnotAttach hL t₀ q))
      ≤ #((univ.filter fun v : Site L => (spatialProblem hL).H v q ≠ 0).image
            (fun v => Sum.inr (t₀, v))) := card_le_card hsub
    _ ≤ #(univ.filter fun v : Site L => (spatialProblem hL).H v q ≠ 0) := card_image_le
    _ = hammingNorm ((spatialProblem hL).H.col q) := rfl
    _ ≤ 2 := spatialProblem_colWeight hL q

/-- Each fault location of block 1 is attached to at most `4` qubits of the target slice
(`c = 4`). -/
theorem card_cnotAttach_right_le (hL : 2 ≤ L) (t₀ : Fin T) (b : Location L T) :
    #(univ.filter (cnotAttach hL t₀ · b)) ≤ 4 := by
  cases b with
  | inl p =>
    have hempty : (univ.filter (cnotAttach hL t₀ · (Sum.inl p))) = ∅ := by
      ext q; simp [cnotAttach]
    simp [hempty]
  | inr p =>
    by_cases ht : p.1 = t₀
    · have hsub : (univ.filter (cnotAttach hL t₀ · (Sum.inr p))) ⊆
          univ.filter fun q : Edge L => (spatialProblem hL).H p.2 q ≠ 0 := by
        intro q hq
        obtain ⟨v, hv, hne⟩ := (mem_filter.1 hq).2
        have hv2 : p.2 = v := congrArg Prod.snd (Sum.inr.inj hv)
        exact mem_filter.2 ⟨mem_univ _, hv2 ▸ hne⟩
      calc #(univ.filter (cnotAttach hL t₀ · (Sum.inr p)))
          ≤ #(univ.filter fun q : Edge L => (spatialProblem hL).H p.2 q ≠ 0) := card_le_card hsub
        _ = hammingNorm ((spatialProblem hL).H.row p.2) := rfl
        _ ≤ 4 := spatialProblem_rowWeight hL p.2
    · have hempty : (univ.filter (cnotAttach hL t₀ · (Sum.inr p))) = ∅ := by
        ext q
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨v, hv, _⟩
        exact ht (congrArg Prod.fst (Sum.inr.inj hv))
      simp [hempty]

/-- The joined graph `H = Γ₁ + Γ₀` attaching the target CNOT time slice to the first toric
spacetime block at round `t₀`. -/
noncomputable def cnotJoinGraph (hL : 2 ≤ L) (cut : Site L) (t₀ : Fin T) :
    SimpleGraph (Location L T ⊕ Edge L) :=
  AFT.OneCNOT.joinGraph (windingProblem hL cut).adjGraph (spatialProblem hL).adjGraph
    (cnotAttach hL t₀)

/-! ### Part 3: Before/after slice decomposition of closed spacetime chains -/

/-- The accumulated data error up through round `t₀` (copied across the CNOT into block 2). -/
def beforeChain (f : History L T) (t₀ : Fin T) : Edge L → F2 :=
  ∑ t with t ≤ t₀, f.data t

/-- The remaining data error strictly after round `t₀`. -/
def afterChain (f : History L T) (t₀ : Fin T) : Edge L → F2 :=
  ∑ t with t₀ < t, f.data t

theorem beforeChain_add_afterChain (f : History L T) (t₀ : Fin T) :
    beforeChain f t₀ + afterChain f t₀ = project f := by
  unfold beforeChain afterChain project
  have hdisj : Disjoint (univ.filter fun t : Fin T => t ≤ t₀)
      (univ.filter fun t : Fin T => t₀ < t) := by
    rw [disjoint_filter]
    intro t _ hle hlt
    exact (not_lt.2 hle) hlt
  rw [← sum_union hdisj]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
  exact le_or_gt t t₀

theorem accumulated_eq_sum_lt (f : History L T) (k : Fin (T + 2)) :
    accumulated f k = ∑ t : Fin T with t.val < k.val, f.data t := by
  induction k using Fin.inductionOn with
  | zero =>
    simp [accumulated]
  | succ j ih =>
    rw [accumulated, Fin.partialSum_succ]
    change accumulated f j.castSucc + Fin.snoc (α := fun _ => Edge L → F2) f.data 0 j = _
    rw [ih]
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, add_zero]
      refine sum_congr ?_ fun _ _ => rfl
      ext t
      simp
    | cast t' =>
      rw [Fin.snoc_castSucc]
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hnot : t' ∉ univ.filter (fun t : Fin T => t.val < t'.val) := by simp
      have hins : insert t' (univ.filter fun t : Fin T => t.val < t'.val) =
          univ.filter fun t : Fin T => t.val < t'.val + 1 := by
        ext t
        simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
        omega
      rw [← hins, sum_insert hnot, add_comm]

theorem accumulated_cnot_eq_beforeChain (f : History L T) (t₀ : Fin T) :
    accumulated f t₀.castSucc.succ = beforeChain f t₀ := by
  rw [accumulated_eq_sum_lt, beforeChain]
  refine sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

theorem boundary_beforeChain_of_closed {f : History L T} (hf : chainBoundary f = 0) (t₀ : Fin T) :
    boundary (beforeChain f t₀) = f.readout t₀ := by
  have hrec : record f t₀.castSucc.succ = 0 := by
    rw [← integrate_detectors f, hf]
    have : (Fin.partialSum (0 : Fin (T + 1) → Site L → F2)) = 0 := by
      funext k
      induction k using Fin.inductionOn with
      | zero => simp
      | succ j ih => simp [Fin.partialSum_succ, ih]
    exact congrFun this _
  rw [record, accumulated_cnot_eq_beforeChain, Fin.cons_succ, Fin.snoc_castSucc] at hrec
  funext v
  have hv := congrFun hrec v
  simp only [Pi.add_apply, Pi.zero_apply] at hv
  set a := boundary (beforeChain f t₀) v
  set b := f.readout t₀ v
  rw [← add_zero a, ← F2.add_self b, ← add_assoc, hv, zero_add]

theorem boundary_afterChain_of_closed {f : History L T} (hf : chainBoundary f = 0) (t₀ : Fin T) :
    boundary (afterChain f t₀) = f.readout t₀ := by
  have hsum : boundary (beforeChain f t₀) + boundary (afterChain f t₀) = 0 := by
    rw [← map_add, beforeChain_add_afterChain, ← sum_chainBoundary, hf]
    simp
  rw [boundary_beforeChain_of_closed hf t₀] at hsum
  funext v
  have hv := congrFun hsum v
  simp only [Pi.add_apply, Pi.zero_apply] at hv
  set a := f.readout t₀ v
  set b := boundary (afterChain f t₀) v
  rw [← add_zero b, ← F2.add_self a, ← add_assoc, add_comm b a, hv, zero_add]

open Classical in
theorem hammingNorm_sum_data_filter_le (C : Finset (Location L T)) (P : Fin T → Prop)
    [DecidablePred P] :
    hammingNorm (∑ t with P t, (ofSet C).data t) ≤
      #(C.filter (Sum.elim (fun p => P p.1) (fun _ => False))) := by
  have hstep : ∀ S : Finset (Fin T),
      hammingNorm (∑ t ∈ S, (ofSet C).data t) ≤ ∑ t ∈ S, hammingNorm ((ofSet C).data t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine (hstep _).trans ?_
  have hcard : ∀ t : Fin T,
      hammingNorm ((ofSet C).data t) =
        #(C.filter (Sum.elim (fun p => p.1 = t) (fun _ => False))) := by
    intro t
    rw [hammingNorm]
    refine Finset.card_bij (fun q _ => Sum.inl (t, q))
      (fun q hq => by
        have h1 : F2.indicator C (Sum.inl (t, q)) ≠ 0 := (mem_filter.1 hq).2
        have hmem : Sum.inl (t, q) ∈ C := by
          by_contra hnot
          exact h1 (by simp [F2.indicator, hnot])
        exact mem_filter.2 ⟨hmem, rfl⟩)
      (fun q₁ _ q₂ _ heq => congrArg Prod.snd (Sum.inl.inj heq))
      (fun b hb => ?_)
    obtain ⟨hbC, hmatch⟩ := mem_filter.1 hb
    cases b with
    | inl p =>
      obtain ⟨t', q⟩ := p
      dsimp only [Sum.elim_inl] at hmatch
      subst hmatch
      refine ⟨q, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      simp [ofSet, F2.indicator, hbC]
    | inr _ => exact hmatch.elim
  simp_rw [hcard]
  rw [← card_biUnion]
  · refine card_le_card fun b hb => ?_
    obtain ⟨t, ht, hbt⟩ := mem_biUnion.1 hb
    obtain ⟨hbC, hmatch⟩ := mem_filter.1 hbt
    cases b with
    | inl p =>
      obtain ⟨t', q⟩ := p
      dsimp only [Sum.elim_inl] at hmatch
      subst hmatch
      exact mem_filter.2 ⟨hbC, (mem_filter.1 ht).2⟩
    | inr _ => exact hmatch.elim
  · intro t₁ _ t₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro b hb₁ hb₂
    obtain ⟨_, h1⟩ := mem_filter.1 hb₁
    obtain ⟨_, h2⟩ := mem_filter.1 hb₂
    cases b with
    | inl p => exact hne (h1.symm.trans h2)
    | inr _ => exact h1.elim

open Classical in
theorem hammingNorm_beforeChain_add_afterChain_le (C : Finset (Location L T)) (t₀ : Fin T) :
    hammingNorm (beforeChain (ofSet C) t₀) + hammingNorm (afterChain (ofSet C) t₀) ≤ #C := by
  have h1 := hammingNorm_sum_data_filter_le C (fun t => t ≤ t₀)
  have h2 := hammingNorm_sum_data_filter_le C (fun t => t₀ < t)
  have hdisj :
      Disjoint
        (C.filter (Sum.elim (fun p => p.1 ≤ t₀) (fun _ => False)))
        (C.filter (Sum.elim (fun p => t₀ < p.1) (fun _ => False))) := by
    rw [disjoint_filter]
    intro b _ hb1 hb2
    cases b with
    | inl p => exact (not_lt.2 hb1) hb2
    | inr _ => exact hb1
  calc hammingNorm (beforeChain (ofSet C) t₀) + hammingNorm (afterChain (ofSet C) t₀)
      ≤ #(C.filter (Sum.elim (fun p => p.1 ≤ t₀) (fun _ => False))) +
        #(C.filter (Sum.elim (fun p => t₀ < p.1) (fun _ => False))) :=
          Nat.add_le_add h1 h2
    _ = #((C.filter (Sum.elim (fun p => p.1 ≤ t₀) (fun _ => False))) ∪
          (C.filter (Sum.elim (fun p => t₀ < p.1) (fun _ => False)))) :=
          (card_union_of_disjoint hdisj).symm
    _ ≤ #C := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-! ### Part 4: Componentwise minimum-weight 2D projection & connectivity -/

/-- Minimum-weight 2D spatial chain matching the crossing temporal boundary `(ofSet C).readout t₀`
of a spacetime component `C`. -/
def compProj (hL : 2 ≤ L) (dec₀ : Decoder (spatialProblem hL)) (t₀ : Fin T)
    (C : Finset (Location L T)) : Edge L → F2 :=
  dec₀.decode ((ofSet C).readout t₀)

theorem boundary_compProj (hL : 2 ≤ L) {dec₀ : Decoder (spatialProblem hL)}
    (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T) {C : Finset (Location L T)}
    (hclosed : chainBoundary (ofSet C) = 0) :
    boundary (compProj hL dec₀ t₀ C) = (ofSet C).readout t₀ := by
  have hb : (spatialProblem hL).H *ᵥ beforeChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
    rw [spatialProblem_H_mulVec, boundary_beforeChain_of_closed hclosed t₀]
  rw [← spatialProblem_H_mulVec hL, compProj, ← hb]
  exact hmin₀.1 _

theorem two_mul_card_support_compProj_le (hL : 2 ≤ L) {dec₀ : Decoder (spatialProblem hL)}
    (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T) {C : Finset (Location L T)}
    (hclosed : chainBoundary (ofSet C) = 0) :
    2 * #(F2.support (compProj hL dec₀ t₀ C)) ≤ #C := by
  have hb : (spatialProblem hL).H *ᵥ beforeChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
    rw [spatialProblem_H_mulVec, boundary_beforeChain_of_closed hclosed t₀]
  have ha : (spatialProblem hL).H *ᵥ afterChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
    rw [spatialProblem_H_mulVec, boundary_afterChain_of_closed hclosed t₀]
  have hle1 : hammingNorm (compProj hL dec₀ t₀ C) ≤ hammingNorm (beforeChain (ofSet C) t₀) := by
    rw [compProj, ← hb]
    exact hmin₀.2 _ _ rfl
  have hle2 : hammingNorm (compProj hL dec₀ t₀ C) ≤ hammingNorm (afterChain (ofSet C) t₀) := by
    rw [compProj, ← hb]
    exact hmin₀.2 _ _ (ha.trans hb.symm)
  rw [F2.card_support]
  have hsum := hammingNorm_beforeChain_add_afterChain_le C t₀
  omega

theorem beforeChain_add_compProj_mem_C_Z (hL : 2 ≤ L) {dec₀ : Decoder (spatialProblem hL)}
    (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T) {C : Finset (Location L T)}
    (hclosed : chainBoundary (ofSet C) = 0) (hsmall : #C < L) :
    beforeChain (ofSet C) t₀ + compProj hL dec₀ t₀ C ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L := CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  have hb : (spatialProblem hL).H *ᵥ beforeChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
    rw [spatialProblem_H_mulVec, boundary_beforeChain_of_closed hclosed t₀]
  have ha : (spatialProblem hL).H *ᵥ afterChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
    rw [spatialProblem_H_mulVec, boundary_afterChain_of_closed hclosed t₀]
  have hle2 : hammingNorm (compProj hL dec₀ t₀ C) ≤ hammingNorm (afterChain (ofSet C) t₀) := by
    rw [compProj, ← hb]
    exact hmin₀.2 _ _ (ha.trans hb.symm)
  have hwt : hammingNorm (beforeChain (ofSet C) t₀ + compProj hL dec₀ t₀ C) < L := by
    have h1 := hammingNorm_add_le (beforeChain (ofSet C) t₀) (compProj hL dec₀ t₀ C)
    have h2 := hammingNorm_beforeChain_add_afterChain_le C t₀
    omega
  have hcyc : boundary (beforeChain (ofSet C) t₀ + compProj hL dec₀ t₀ C) = 0 := by
    rw [map_add, boundary_beforeChain_of_closed hclosed t₀,
      boundary_compProj hL hmin₀ t₀ hclosed, F2.vec_add_self]
  exact hd _ ((mem_dual_xStabilizers_iff hL _).mpr hcyc) hwt

/-- Every vertex in `supp(compProj hL dec₀ t₀ C)` can reach a crossing temporal fault in `C`
inside `C.map inl ∪ (supp (compProj ...)).map inr` in `cnotJoinGraph hL cut t₀`. -/
private theorem exists_crossing_of_mem_compProj (hL : 2 ≤ L) {dec₀ : Decoder (spatialProblem hL)}
    (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T) {C : Finset (Location L T)}
    (hclosed : chainBoundary (ofSet C) = 0) {q : Edge L}
    (hq : q ∈ F2.support (compProj hL dec₀ t₀ C)) :
    let P₀ := spatialProblem hL
    let M := P₀.adjGraph.componentOf (F2.support (compProj hL dec₀ t₀ C)) q
    ∃ q' ∈ M, ∃ v : Site L, Sum.inr (t₀, v) ∈ C ∧ cnotAttach hL t₀ q' (Sum.inr (t₀, v)) := by
  classical
  let P₀ := spatialProblem hL
  let x := compProj hL dec₀ t₀ C
  let S := F2.support x
  let M := P₀.adjGraph.componentOf S q
  have hqM : q ∈ M := SimpleGraph.self_mem_componentOf hq
  have hMS : M ⊆ S := SimpleGraph.componentOf_subset P₀.adjGraph S q
  have hiso : ∀ u ∈ M, ∀ v ∈ S \ M, ¬ P₀.adjGraph.Adj u v :=
    SimpleGraph.componentOf_isolated
  have hnz : P₀.H *ᵥ F2.restrict M x ≠ 0 := by
    intro hzero
    have hb : P₀.H *ᵥ beforeChain (ofSet C) t₀ = (ofSet C).readout t₀ := by
      rw [spatialProblem_H_mulVec, boundary_beforeChain_of_closed hclosed t₀]
    have hsyn : P₀.H *ᵥ (x + F2.restrict M x) = P₀.H *ᵥ beforeChain (ofSet C) t₀ := by
      rw [Matrix.mulVec_add, hzero, add_zero, hb, spatialProblem_H_mulVec]
      exact boundary_compProj hL hmin₀ t₀ hclosed
    have hmin_le : hammingNorm x ≤ hammingNorm (x + F2.restrict M x) := by
      change hammingNorm (dec₀.decode ((ofSet C).readout t₀)) ≤ _
      rw [← hb]
      exact hmin₀.2 _ _ hsyn
    have hsupp_eq : F2.support (x + F2.restrict M x) = S \ M := by
      ext e
      simp only [F2.mem_support, Pi.add_apply, F2.restrict_apply, mem_sdiff, S]
      by_cases he : e ∈ M
      · simp [he, F2.add_self]
      · simp [he]
    have hlt : hammingNorm (x + F2.restrict M x) < hammingNorm x := by
      rw [← F2.card_support, ← F2.card_support, hsupp_eq, card_sdiff,
        inter_eq_left.2 hMS]
      have hpos : 0 < #M := Finset.card_pos.2 ⟨q, hqM⟩
      have hle : #M ≤ #S := card_le_card hMS
      change #S - #M < #S
      omega
    omega
  have hex_v : ∃ v : Site L, (P₀.H *ᵥ F2.restrict M x) v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnz (funext hall)
  obtain ⟨v, hv⟩ := hex_v
  have hex_q' : ∃ q' ∈ M, P₀.H v q' ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    simp only [Matrix.mulVec, dotProduct]
    refine sum_eq_zero fun e _ => ?_
    by_cases he : e ∈ M
    · simp [hall e he]
    · simp [F2.restrict_apply, he]
  obtain ⟨q', hq'M, hHq'⟩ := hex_q'
  have hout : ∀ e ∈ S \ M, P₀.H v e = 0 := by
    intro e he
    by_contra hHe
    have hne : q' ≠ e := fun h => (mem_sdiff.1 he).2 (h ▸ hq'M)
    exact hiso q' hq'M e he ⟨hne, v, hHq', hHe⟩
  have hfull : (P₀.H *ᵥ x) v = (P₀.H *ᵥ F2.restrict M x) v := by
    simp only [Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ M
    · simp [F2.restrict_apply, he]
    · by_cases heS : e ∈ S
      · simp [F2.restrict_apply, he, hout e (mem_sdiff.2 ⟨heS, he⟩)]
      · have hx0 : x e = 0 := by
          by_contra hxne
          exact heS (F2.mem_support.2 hxne)
        simp [F2.restrict_apply, he, hx0]
  have hro : (ofSet C).readout t₀ v ≠ 0 := by
    rw [← boundary_compProj hL hmin₀ t₀ hclosed, ← spatialProblem_H_mulVec hL, hfull]
    exact hv
  have hmemC : Sum.inr (t₀, v) ∈ C := by
    by_contra hnot
    exact hro (by simp [ofSet, F2.indicator, hnot])
  exact ⟨q', hq'M, v, hmemC, ⟨v, rfl, hHq'⟩⟩

private theorem reachable_induce_mono {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : A ⊆ B) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h : (G.induce (A : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce (B : Set V)).Reachable ⟨u, hAB hu⟩ ⟨v, hAB hv⟩ := by
  let f : G.induce (A : Set V) →g G.induce (B : Set V) :=
    ⟨fun x => ⟨x.val, hAB x.property⟩, fun hadj => hadj⟩
  exact h.map f

open Classical in
/-- For any connected closed spacetime component `C`, the union
`C.map inl ∪ (F2.support (compProj hL dec₀ t₀ C)).map inr` is connected in `cnotJoinGraph`. -/
theorem isConnectedFinset_compUnion (hL : 2 ≤ L) (cut : Site L)
    {dec₀ : Decoder (spatialProblem hL)} (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T)
    {C : Finset (Location L T)} (hconn : (windingProblem hL cut).adjGraph.IsConnectedFinset C)
    (hclosed : chainBoundary (ofSet C) = 0) :
    (cnotJoinGraph hL cut t₀).IsConnectedFinset
      (C.map Function.Embedding.inl ∪
        (F2.support (compProj hL dec₀ t₀ C)).map Function.Embedding.inr) := by
  classical
  let G := cnotJoinGraph hL cut t₀
  let S₀ := F2.support (compProj hL dec₀ t₀ C)
  let K := C.map Function.Embedding.inl ∪ S₀.map Function.Embedding.inr
  obtain ⟨c₀, hc₀⟩ := hconn.nonempty
  have hc₀K : Sum.inl c₀ ∈ K := mem_union_left _ (mem_map_of_mem _ hc₀)
  let fInl : (windingProblem hL cut).adjGraph.induce (C : Set _) →g G.induce (K : Set _) :=
    ⟨fun x => ⟨Sum.inl x.val, mem_union_left _ (mem_map_of_mem _ x.property)⟩, fun hadj => hadj⟩
  have hreach_inl : ∀ c (hc : c ∈ C),
      (G.induce (K : Set _)).Reachable ⟨Sum.inl c₀, hc₀K⟩
        ⟨Sum.inl c, mem_union_left _ (mem_map_of_mem _ hc)⟩ := fun c hc =>
    (hconn.preconnected ⟨c₀, hc₀⟩ ⟨c, hc⟩).map fInl
  have hreach_all : ∀ x (hx : x ∈ K),
      (G.induce (K : Set _)).Reachable ⟨Sum.inl c₀, hc₀K⟩ ⟨x, hx⟩ := by
    intro x hx
    rcases mem_union.1 hx with hL' | hR'
    · obtain ⟨c, hc, rfl⟩ := mem_map.1 hL'
      exact hreach_inl c hc
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 hR'
      obtain ⟨q', hq'M, v, hvC, hatt⟩ := exists_crossing_of_mem_compProj hL hmin₀ t₀ hclosed hq
      let M := (spatialProblem hL).adjGraph.componentOf S₀ q
      have hMS : M ⊆ S₀ := SimpleGraph.componentOf_subset _ _ _
      have hqM : q ∈ M := SimpleGraph.self_mem_componentOf hq
      have hMconn :=
        SimpleGraph.isConnectedFinset_componentOf (G := (spatialProblem hL).adjGraph) hq
      have hstep1 := hreach_inl (Sum.inr (t₀, v)) hvC
      have hstep2 : (G.induce (K : Set _)).Adj
          ⟨Sum.inl (Sum.inr (t₀, v)), mem_union_left _ (mem_map_of_mem _ hvC)⟩
          ⟨Sum.inr q', mem_union_right _ (mem_map_of_mem _ (hMS hq'M))⟩ := hatt
      let fInr : (spatialProblem hL).adjGraph.induce (M : Set _) →g G.induce (K : Set _) :=
        ⟨fun y => ⟨Sum.inr y.val, mem_union_right _ (mem_map_of_mem _ (hMS y.property))⟩,
          fun hadj => hadj⟩
      have hstep3 : (G.induce (K : Set _)).Reachable
          ⟨Sum.inr q', mem_union_right _ (mem_map_of_mem _ (hMS hq'M))⟩
          ⟨Sum.inr q, mem_union_right _ (mem_map_of_mem _ hq)⟩ :=
        (hMconn.preconnected ⟨q', hq'M⟩ ⟨q, hqM⟩).map fInr
      exact (hstep1.trans hstep2.reachable).trans hstep3
  have : Nonempty (K : Set (Location L T ⊕ Edge L)) := ⟨⟨Sum.inl c₀, Finset.mem_coe.2 hc₀K⟩⟩
  exact SimpleGraph.Connected.mk fun a b =>
    (hreach_all a.val a.property).symm.trans (hreach_all b.val b.property)

/-! ### Part 5: Propagated error on the CNOT slice and Theorem `thm:local_stochastic` -/

/-- The finite set of distinct connected components of the decoding residual
`s = F2.indicator F + dec₁.decode (H F)` in the spacetime adjacency graph `Γ₁`. -/
noncomputable def residualComponents (hL : 2 ≤ L) (cut : Site L)
    (dec₁ : Decoder (windingProblem (T := T) hL cut)) (F : Finset (Location L T)) :
    Finset (Finset (Location L T)) := by
  classical
  let P₁ := windingProblem (T := T) hL cut
  let S := F2.support (F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F))
  exact S.image (P₁.adjGraph.componentOf S)

/-- The effective projected error chain on the target CNOT slice `t₀` obtained by summing the
minimum-weight 2D slice projections of all connected residual components of block 1. -/
noncomputable def propagatedChain (hL : 2 ≤ L) (cut : Site L)
    (dec₁ : Decoder (windingProblem (T := T) hL cut)) (dec₀ : Decoder (spatialProblem hL))
    (t₀ : Fin T) (F : Finset (Location L T)) : Edge L → F2 :=
  ∑ C ∈ residualComponents hL cut dec₁ F, compProj hL dec₀ t₀ C

/-- The union of the supports of all componentwise slice projections. -/
noncomputable def propagatedSupp (hL : 2 ≤ L) (cut : Site L)
    (dec₁ : Decoder (windingProblem (T := T) hL cut)) (dec₀ : Decoder (spatialProblem hL))
    (t₀ : Fin T) (F : Finset (Location L T)) : Finset (Edge L) :=
  (residualComponents hL cut dec₁ F).biUnion fun C => F2.support (compProj hL dec₀ t₀ C)

theorem support_propagatedChain_subset (hL : 2 ≤ L) (cut : Site L)
    (dec₁ : Decoder (windingProblem (T := T) hL cut)) (dec₀ : Decoder (spatialProblem hL))
    (t₀ : Fin T) (F : Finset (Location L T)) :
    F2.support (propagatedChain hL cut dec₁ dec₀ t₀ F) ⊆
      propagatedSupp hL cut dec₁ dec₀ t₀ F := by
  intro q hq
  rw [F2.mem_support, propagatedChain, Finset.sum_apply] at hq
  by_contra hnot
  apply hq
  refine sum_eq_zero fun C hC => ?_
  by_contra hne
  exact hnot (mem_biUnion.2 ⟨C, hC, F2.mem_support.2 hne⟩)

private theorem residualComponents_spec (hL : 2 ≤ L) (cut : Site L)
    {dec₁ : Decoder (windingProblem (T := T) hL cut)} (hmin₁ : dec₁.IsMinWeight)
    (F : Finset (Location L T)) :
    let P₁ := windingProblem (T := T) hL cut
    let s := F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)
    let 𝒞 := residualComponents hL cut dec₁ F
    (∀ C ∈ 𝒞, C ⊆ F2.support s ∧ P₁.adjGraph.IsConnectedFinset C ∧
      chainBoundary (ofSet C) = 0 ∧ #C ≤ 2 * #(C ∩ F)) ∧
    Set.PairwiseDisjoint (𝒞 : Set (Finset (Location L T))) id ∧
    𝒞.biUnion id = F2.support s := by
  classical
  let P₁ := windingProblem (T := T) hL cut
  let s := F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)
  let S := F2.support s
  let 𝒞 := residualComponents hL cut dec₁ F
  have hs0 : P₁.H *ᵥ s = 0 := by
    change P₁.H *ᵥ (F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)) = 0
    rw [Matrix.mulVec_add, hmin₁.1, F2.vec_add_self]
  have hhalv := hmin₁.isClusterHalving
  refine ⟨fun C hC => ?_, ?_, ?_⟩
  · obtain ⟨u, huS, rfl⟩ := mem_image.1 hC
    have hsub : P₁.adjGraph.componentOf S u ⊆ S := SimpleGraph.componentOf_subset _ _ _
    have hconn := SimpleGraph.isConnectedFinset_componentOf (G := P₁.adjGraph) huS
    have hiso : ∀ x ∈ P₁.adjGraph.componentOf S u, ∀ y ∈ S \ P₁.adjGraph.componentOf S u,
        ¬ P₁.adjGraph.Adj x y := SimpleGraph.componentOf_isolated
    have hC0 : P₁.H *ᵥ F2.indicator (P₁.adjGraph.componentOf S u) = 0 := by
      rw [← F2.restrict_eq_indicator_of_subset hsub]
      exact P₁.mulVec_eq_zero_of_component hs0 hiso
    have hcb : chainBoundary (ofSet (P₁.adjGraph.componentOf S u)) = 0 := by
      funext k v
      have := congrFun hC0 (k, v)
      simpa only [P₁, windingProblem, ← faultVector_ofSet, checkMatrix_mulVec, Pi.zero_apply]
        using this
    have hhw := hhalv.2 (F2.indicator F) (P₁.adjGraph.componentOf S u) hsub hiso
    rw [F2.support_indicator] at hhw
    exact ⟨hsub, hconn, hcb, hhw⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u₁, _, rfl⟩ := mem_image.1 hC₁
    obtain ⟨u₂, _, rfl⟩ := mem_image.1 hC₂
    exact SimpleGraph.disjoint_componentOf_of_ne hne
  · ext u
    simp only [mem_biUnion, id_eq, residualComponents, mem_image]
    constructor
    · rintro ⟨_, ⟨v, _, rfl⟩, hu⟩
      exact SimpleGraph.componentOf_subset _ _ _ hu
    · intro hu
      exact ⟨P₁.adjGraph.componentOf S u, ⟨u, hu, rfl⟩, SimpleGraph.self_mem_componentOf hu⟩

/-- **Cain et al., arXiv:2505.13587v2, Theorem `thm:local_stochastic` on the toric spacetime block
(union support form)**: for any minimum-weight decoders `dec₁` on block 1 and `dec₀` on the target
slice and any local stochastic fault law `w` of rate `0 ≤ p ≤ (32 e³ · 14³)⁻¹`, the propagated
error support `propagatedSupp` is unconditionally local stochastic of rate
`4 e³ · 14² · p = 784 e³ p`. -/
theorem toricCNOT_propagatedSupp_isLocalStochastic (hL : 2 ≤ L) (cut : Site L)
    {dec₁ : Decoder (windingProblem (T := T) hL cut)} (hmin₁ : dec₁.IsMinWeight)
    {dec₀ : Decoder (spatialProblem hL)} (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T)
    {w : Finset (Location L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : 32 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 3 * p ≤ 1) :
    IsLocalStochasticSet w (propagatedSupp hL cut dec₁ dec₀ t₀)
      (4 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 2 * p) := by
  classical
  have hE : IsLocalStochasticSet w id p := fun A => by
    simpa [Finset.prod_const] using hw.sum_superset_le A
  refine AFT.OneCNOT.isLocalStochasticSet_propagated
    (Γ₁ := (windingProblem (T := T) hL cut).adjGraph)
    (Γ₀ := (spatialProblem hL).adjGraph)
    (att := cnotAttach hL t₀)
    (z₁ := 10) (z₀ := 6) (a := 2) (c := 4) (z := 14)
    (spacetimeProblem_degree_le_ten hL cut)
    (spatialProblem_degree_le_six hL)
    (card_cnotAttach_left_le hL t₀)
    (card_cnotAttach_right_le hL t₀)
    (by omega) (by omega) (by omega)
    hw.nonneg hw.sum_eq_one hE hp0 hp ?_
  intro F A hAP _
  obtain ⟨hspec, hdisj, _⟩ := residualComponents_spec hL cut hmin₁ F
  set 𝒞 := residualComponents hL cut dec₁ F
  set 𝒞A := 𝒞.filter fun C => (A ∩ F2.support (compProj hL dec₀ t₀ C)).Nonempty
  let Kof : Finset (Location L T) → Finset (Location L T ⊕ Edge L) := fun C =>
    C.map Function.Embedding.inl ∪ (F2.support (compProj hL dec₀ t₀ C)).map Function.Embedding.inr
  set K := 𝒞A.biUnion Kof
  have hdisjA : Set.PairwiseDisjoint (𝒞A : Set (Finset (Location L T))) id :=
    hdisj.subset (by exact_mod_cast filter_subset _ 𝒞)
  have hfirst : AFT.OneCNOT.firstPart K = 𝒞A.biUnion id := by
    ext b
    simp only [AFT.OneCNOT.firstPart, mem_filter, mem_univ, true_and, K, mem_biUnion, Kof,
      mem_union, mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right, id_eq]
  have hsubA : A.map Function.Embedding.inr ⊆ K := by
    intro x hx
    obtain ⟨q, hqA, rfl⟩ := mem_map.1 hx
    obtain ⟨C, hC, hqC⟩ := mem_biUnion.1 (hAP hqA)
    have hCA : C ∈ 𝒞A := mem_filter.2 ⟨hC, ⟨q, mem_inter.2 ⟨hqA, hqC⟩⟩⟩
    exact mem_biUnion.2 ⟨C, hCA, mem_union_right _ (mem_map_of_mem _ hqC)⟩
  have hcov : (cnotJoinGraph hL cut t₀).IsClusterCover (A.map Function.Embedding.inr) K := by
    refine ⟨hsubA, fun v hv => ?_⟩
    obtain ⟨C, hCA, hvC⟩ := mem_biUnion.1 hv
    have hC := (mem_filter.1 hCA).1
    obtain ⟨q, hq⟩ := (mem_filter.1 hCA).2
    have hqA := (mem_inter.1 hq).1
    have hqC := (mem_inter.1 hq).2
    obtain ⟨_, hconnC, hclosedC, _⟩ := hspec C hC
    have hKconn := isConnectedFinset_compUnion hL cut hmin₀ t₀ hconnC hclosedC
    have hsubK : Kof C ⊆ K := subset_biUnion_of_mem Kof hCA
    have hrC : Sum.inr q ∈ Kof C := mem_union_right _ (mem_map_of_mem _ hqC)
    exact ⟨Sum.inr q, mem_map_of_mem _ hqA,
      reachable_induce_mono hsubK hrC hvC (hKconn.preconnected ⟨Sum.inr q, hrC⟩ ⟨v, hvC⟩)⟩
  have hKcard : 2 * #K ≤ 3 * #(AFT.OneCNOT.firstPart K) := by
    have hcard_first : #(AFT.OneCNOT.firstPart K) = ∑ C ∈ 𝒞A, #C := by
      rw [hfirst, card_biUnion hdisjA]
      rfl
    have hK_le : #K ≤ ∑ C ∈ 𝒞A, (#C + #(F2.support (compProj hL dec₀ t₀ C))) := by
      calc #K ≤ ∑ C ∈ 𝒞A, #(Kof C) := card_biUnion_le
        _ ≤ ∑ C ∈ 𝒞A, (#C + #(F2.support (compProj hL dec₀ t₀ C))) :=
            sum_le_sum fun C _ => (card_union_le _ _).trans_eq (by rw [card_map, card_map])
    have hsum2 : ∑ C ∈ 𝒞A, 2 * #(F2.support (compProj hL dec₀ t₀ C)) ≤ ∑ C ∈ 𝒞A, #C :=
      sum_le_sum fun C hCA =>
        two_mul_card_support_compProj_le hL hmin₀ t₀ (hspec C (mem_filter.1 hCA).1).2.2.1
    rw [hcard_first]
    have hlin : 2 * ∑ C ∈ 𝒞A, (#C + #(F2.support (compProj hL dec₀ t₀ C))) =
        2 * ∑ C ∈ 𝒞A, #C + ∑ C ∈ 𝒞A, 2 * #(F2.support (compProj hL dec₀ t₀ C)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun C _ => by ring
    omega
  have hhalf : #(AFT.OneCNOT.firstPart K) ≤ 2 * #(AFT.OneCNOT.firstPart K ∩ F) := by
    have hcard_first : #(AFT.OneCNOT.firstPart K) = ∑ C ∈ 𝒞A, #C := by
      rw [hfirst, card_biUnion hdisjA]
      rfl
    have hdisjF : Set.PairwiseDisjoint (𝒞A : Set (Finset (Location L T))) (fun C => C ∩ F) :=
      fun C₁ h₁ C₂ h₂ hne => (hdisjA h₁ h₂ hne).mono inter_subset_left inter_subset_left
    have hcard_inter : #(AFT.OneCNOT.firstPart K ∩ F) = ∑ C ∈ 𝒞A, #(C ∩ F) := by
      rw [hfirst, biUnion_inter]
      simp only [id_eq]
      exact card_biUnion hdisjF
    rw [hcard_first, hcard_inter, mul_sum]
    exact sum_le_sum fun C hCA => (hspec C (mem_filter.1 hCA).1).2.2.2
  exact ⟨K, hcov, hKcard, hhalf⟩

/-- **Cain et al., arXiv:2505.13587v2, Theorem `thm:local_stochastic` on the toric spacetime block
(effective projected chain form)**: the support of `propagatedChain` is unconditionally local
stochastic of rate `4 e³ · 14² · p = 784 e³ p`. -/
theorem toricCNOT_propagatedChain_isLocalStochastic (hL : 2 ≤ L) (cut : Site L)
    {dec₁ : Decoder (windingProblem (T := T) hL cut)} (hmin₁ : dec₁.IsMinWeight)
    {dec₀ : Decoder (spatialProblem hL)} (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T)
    {w : Finset (Location L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : 32 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 3 * p ≤ 1) :
    IsLocalStochasticSet w (fun F => F2.support (propagatedChain hL cut dec₁ dec₀ t₀ F))
      (4 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 2 * p) := by
  have hsup := toricCNOT_propagatedSupp_isLocalStochastic hL cut hmin₁ hmin₀ t₀ hw hp0 hp
  intro A
  refine (sum_le_sum_of_subset_of_nonneg (fun F hF => mem_filter.2 ⟨mem_univ _,
      (mem_filter.1 hF).2.trans (support_propagatedChain_subset hL cut dec₁ dec₀ t₀ F)⟩)
    fun _ _ _ => hw.nonneg _).trans (hsup A)

/-- **Stabilizer equivalence of the projected error**: whenever every connected component of the
decoding residual `s = f + dec₁(H f)` has size `< L`, the exact physical error
`accumulated (ofSet (F2.support s)) t₀.castSucc.succ` copied across the transversal CNOT into
block 2 agrees with `propagatedChain` modulo the spatial `Z`-stabilizers `(toricCode L hL).C_Z`. -/
theorem toricCNOT_accumulated_add_propagatedChain_mem_C_Z (hL : 2 ≤ L) (cut : Site L)
    {dec₁ : Decoder (windingProblem (T := T) hL cut)} (hmin₁ : dec₁.IsMinWeight)
    {dec₀ : Decoder (spatialProblem hL)} (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T)
    (F : Finset (Location L T))
    (hsmall : ∀ C ∈ residualComponents hL cut dec₁ F, #C < L) :
    let P₁ := windingProblem (T := T) hL cut
    let s := F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)
    accumulated (ofSet (F2.support s)) t₀.castSucc.succ +
        propagatedChain hL cut dec₁ dec₀ t₀ F ∈ (toricCode L hL).C_Z := by
  classical
  let P₁ := windingProblem (T := T) hL cut
  let s := F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)
  let 𝒞 := residualComponents hL cut dec₁ F
  obtain ⟨hspec, hdisj, hunion⟩ := residualComponents_spec hL cut hmin₁ F
  have hacc : accumulated (ofSet (F2.support s)) t₀.castSucc.succ =
      ∑ C ∈ 𝒞, beforeChain (ofSet C) t₀ := by
    rw [accumulated_cnot_eq_beforeChain, beforeChain]
    funext q
    simp only [beforeChain, Finset.sum_apply, ofSet]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have hind : F2.indicator (F2.support s) (Sum.inl (t, q)) =
        ∑ C ∈ 𝒞, F2.indicator C (Sum.inl (t, q)) := by
      rw [← hunion]
      by_cases hmem : Sum.inl (t, q) ∈ 𝒞.biUnion id
      · obtain ⟨C₀, hC₀, hmem₀⟩ := mem_biUnion.1 hmem
        dsimp only [id_eq] at hmem₀
        rw [F2.indicator_apply, ite_eq_left hmem]
        rw [Finset.sum_eq_single C₀]
        · rw [F2.indicator_apply, ite_eq_left hmem₀]
        · intro C hC hne
          have hnot : Sum.inl (t, q) ∉ C :=
            Finset.disjoint_left.1 (hdisj hC₀ hC hne.symm) hmem₀
          rw [F2.indicator_apply, ite_eq_right hnot]
        · intro hnot; exact absurd hC₀ hnot
      · rw [F2.indicator_apply, ite_eq_right hmem]
        symm
        refine sum_eq_zero fun C hC => ?_
        have hnot : Sum.inl (t, q) ∉ C := fun h => hmem (mem_biUnion.2 ⟨C, hC, h⟩)
        rw [F2.indicator_apply, ite_eq_right hnot]
    exact hind
  change accumulated (ofSet (F2.support s)) t₀.castSucc.succ +
      propagatedChain hL cut dec₁ dec₀ t₀ F ∈ (toricCode L hL).C_Z
  rw [hacc, propagatedChain, ← Finset.sum_add_distrib]
  exact Submodule.sum_mem _ fun C hC =>
    beforeChain_add_compProj_mem_C_Z hL hmin₀ t₀ (hspec C hC).2.2.1 (hsmall C hC)

open Classical in
/-- **Exponential suppression of the non-equivalent event**: for any local stochastic fault law of
rate `0 ≤ p < ((20 * e) ^ 2)⁻¹`, the probability that the exact accumulated CNOT error fails to be
stabilizer-equivalent to `propagatedChain` is at most
`(3 T L² / (10 e)) * (20 e √p)^L / (1 - 20 e √p)`. -/
theorem toricCNOT_prob_not_equiv_stabilizer_le (hL : 2 ≤ L) (cut : Site L)
    {dec₁ : Decoder (windingProblem (T := T) hL cut)} (hmin₁ : dec₁.IsMinWeight)
    {dec₀ : Decoder (spatialProblem hL)} (hmin₀ : dec₀.IsMinWeight) (t₀ : Fin T)
    {w : Finset (Location L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < ((20 * Real.exp 1) ^ 2)⁻¹) :
    let P₁ := windingProblem (T := T) hL cut
    ∑ F with accumulated (ofSet (F2.support
        (F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)))) t₀.castSucc.succ +
          propagatedChain hL cut dec₁ dec₀ t₀ F ∉ (toricCode L hL).C_Z, w F ≤
      (3 * T * (L : ℝ) ^ 2) / (Real.exp 1 * 10) *
        (20 * Real.exp 1 * Real.sqrt p) ^ L / (1 - 20 * Real.exp 1 * Real.sqrt p) := by
  let P₁ := windingProblem (T := T) hL cut
  have hr : 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt p < 1 := by
    have h20 : (0 : ℝ) < 20 * Real.exp 1 := by positivity
    have hsq : (20 * Real.exp 1 * Real.sqrt p) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp0, one_pow]
      rw [inv_eq_one_div, lt_div_iff₀ (pow_pos h20 2)] at hp
      linarith
    have hlt : 20 * Real.exp 1 * Real.sqrt p < 1 := by
      nlinarith [mul_nonneg h20.le (Real.sqrt_nonneg p)]
    push_cast
    linarith
  have hsub :
      (univ.filter fun F : Finset (Location L T) =>
        accumulated (ofSet (F2.support
          (F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)))) t₀.castSucc.succ +
          propagatedChain hL cut dec₁ dec₀ t₀ F ∉ (toricCode L hL).C_Z) ⊆
      (univ.filter fun F : Finset (Location L T) =>
        ∃ C : Finset (Location L T), L ≤ C.card ∧ P₁.adjGraph.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ F).card) := by
    intro F hF
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hno
    push Not at hno
    apply (mem_filter.1 hF).2
    refine toricCNOT_accumulated_add_propagatedChain_mem_C_Z hL cut hmin₁ hmin₀ t₀ F fun C hC => ?_
    obtain ⟨_, hconn, _, hhalf⟩ := (residualComponents_spec hL cut hmin₁ F).1 C hC
    by_contra hge
    exact absurd hhalf (not_le.2 (hno C (not_lt.1 hge) hconn))
  have hpeierls := SimpleGraph.prob_exists_halfFaulty_connected_le P₁.adjGraph
    (Δ := 10) (d := L) (spacetimeProblem_degree_le_ten hL cut) (by omega) (by omega) hw hr
  have hcard : (Fintype.card (Location L T) : ℝ) = 3 * T * (L : ℝ) ^ 2 := by
    have hnat : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
      simp [Location, Edge, Site, Fintype.card_prod]; ring
    exact_mod_cast hnat
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hw.nonneg _).trans ?_
  refine hpeierls.trans_eq ?_
  rw [hcard]
  push_cast
  ring

open Classical in
/-- **Concrete Edmonds' blossom Theorem `thm:local_stochastic` on the toric spacetime block**
(Cain et al., arXiv:2505.13587v2, Appendix *Bounding error propagation in a single CNOT*):
using concrete Edmonds' blossom minimum-weight decoding (`spacetimeBlossomDecoder` on block 1 and
`spatialBlossomDecoder` on the CNOT slice, with zero decoder-existence hypotheses), for every
local stochastic fault law `w` of rate `0 ≤ p ≤ (32 e³ · 14³)⁻¹`:
1. the effective projected error support on block 2 is unconditionally local stochastic of rate
   `4 e³ · 14² · p = 784 e³ p`;
2. the probability that the exact physical accumulated error copied across the CNOT differs from
   this projected error by anything outside the `Z`-stabilizer group `(toricCode L hL).C_Z` is at
   most `(3 T L² / (10 e)) * (20 e √p)^L / (1 - 20 e √p)`. -/
theorem toricCNOT_blossom_localStochastic (hL : 2 ≤ L) (cut : Site L) (t₀ : Fin T)
    {w : Finset (Location L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : 32 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 3 * p ≤ 1) :
    let dec₁ := spacetimeBlossomDecoder (T := T) hL cut
    let dec₀ := spatialBlossomDecoder hL
    let P₁ := windingProblem (T := T) hL cut
    IsLocalStochasticSet w (fun F => F2.support (propagatedChain hL cut dec₁ dec₀ t₀ F))
      (4 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 2 * p) ∧
    ∑ F with accumulated (ofSet (F2.support
        (F2.indicator F + dec₁.decode (P₁.H *ᵥ F2.indicator F)))) t₀.castSucc.succ +
          propagatedChain hL cut dec₁ dec₀ t₀ F ∉ (toricCode L hL).C_Z, w F ≤
      (3 * T * (L : ℝ) ^ 2) / (Real.exp 1 * 10) *
        (20 * Real.exp 1 * Real.sqrt p) ^ L / (1 - 20 * Real.exp 1 * Real.sqrt p) := by
  have hp_peierls : p < ((20 * Real.exp 1) ^ 2)⁻¹ := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h20 : (0 : ℝ) < (20 * Real.exp 1) ^ 2 := by positivity
    rw [inv_eq_one_div, lt_div_iff₀ h20]
    have hcoef : (20 * Real.exp 1) ^ 2 < 32 * Real.exp 1 ^ 3 * (14 : ℕ) ^ 3 := by
      have : (400 : ℝ) < 32 * (14 : ℕ) ^ 3 * Real.exp 1 := by norm_num; linarith
      nlinarith [Real.exp_pos 1]
    nlinarith
  exact ⟨toricCNOT_propagatedChain_isLocalStochastic hL cut
      (isMinWeight_spacetimeBlossomDecoder hL cut) (isMinWeight_spatialBlossomDecoder hL)
      t₀ hw hp0 hp,
    toricCNOT_prob_not_equiv_stabilizer_le hL cut
      (isMinWeight_spacetimeBlossomDecoder hL cut) (isMinWeight_spatialBlossomDecoder hL)
      t₀ hw hp0 hp_peierls⟩

end Toric.Spacetime
