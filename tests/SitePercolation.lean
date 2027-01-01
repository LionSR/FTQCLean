/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Walks.SitePercolation
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoPercolation
import FTQCLean.FT.Counting.Percolation.KovalevPryadkoTheorem2
import FTQCLean.FT.Counting.Percolation.DumerKovalevPryadko
import FTQCLean.FT.Counting.Percolation.StabKovalevPryadko
import FTQCLean.FT.Counting.Peierls.StabPeierlsAndDKP
import FTQCLean.FT.Counting.Percolation.SpacetimeDKP
import FTQCLean.FT.Counting.Percolation.StabSpacetimeThreshold

open Finset SimpleGraph Matrix
open scoped Classical

/-! ### Sharp site-percolation decay rate (`SitePercolation.lean`) -/

example : SimpleGraph.sitePercRate 3 0 = 0 :=
  SimpleGraph.sitePercRate_zero 3

example : 0 ≤ SimpleGraph.sitePercRate 3 (1 / 4) :=
  SimpleGraph.sitePercRate_nonneg (by omega) (by norm_num) (by norm_num)

/-- At `z = 3`, `(z - 1)⁻¹ = 1 / 2`, so `p = 1 / 4` (far above Peierls `(3 e)⁻¹ ≈ 0.123`)
is strictly subcritical. -/
example : SimpleGraph.sitePercRate 3 (1 / 4) < 1 :=
  SimpleGraph.sitePercRate_lt_one (by omega) (by norm_num) (by norm_num)

/-- At `z = 4`, `(z - 1)⁻¹ = 1 / 3`, so `p = 1 / 4` (far above Peierls `(4 e)⁻¹ ≈ 0.092`)
is strictly subcritical. -/
example : SimpleGraph.sitePercRate 4 (1 / 4) < 1 :=
  SimpleGraph.sitePercRate_lt_one (by omega) (by norm_num) (by norm_num)

/-! ### Concrete finite-graph instances of sharp site-percolation cluster tails -/

/-- Complete graph `K₄` has degree `3` at every vertex; test the sharp cluster tail at
`p = 1 / 4 < (3 - 1)⁻¹ = 1 / 2`. -/
example (v : Fin 4) :
    ∑ Φ : Finset (Fin 4) with
        ∃ C : Finset (Fin 4), 2 ≤ C.card ∧ v ∈ C ∧
          (⊤ : SimpleGraph (Fin 4)).IsConnectedFinset C ∧ C ⊆ Φ,
        ((1 / 4 : ℝ) ^ Φ.card * (1 - 1 / 4) ^ (Fintype.card (Fin 4) - Φ.card)) ≤
      (1 - 1 / 4) ^ 2 * ((3 - 1 : ℕ) : ℝ) / ((3 - 2 : ℕ) : ℝ) ^ 2 *
        SimpleGraph.sitePercRate 3 (1 / 4) ^ 2 := by
  have hΔ : ∀ u : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborFinset u).card ≤ 3 := by
    intro u
    have hsub : (⊤ : SimpleGraph (Fin 4)).neighborFinset u ⊆ univ.erase u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_erase.mpr ⟨hw.ne', mem_univ w⟩
    exact (card_le_card hsub).trans (by simp)
  exact (⊤ : SimpleGraph (Fin 4)).prob_exists_connectedFinset_mem_subset_le_sitePercRate
    (by omega) hΔ (by norm_num) (by norm_num) v (by omega)

/-- Union-bound cluster tail over all vertices on `K₄` at `p = 1 / 4`. -/
example :
    ∑ Φ : Finset (Fin 4) with
        ∃ C : Finset (Fin 4), 3 ≤ C.card ∧
          (⊤ : SimpleGraph (Fin 4)).IsConnectedFinset C ∧ C ⊆ Φ,
        ((1 / 4 : ℝ) ^ Φ.card * (1 - 1 / 4) ^ (Fintype.card (Fin 4) - Φ.card)) ≤
      (Fintype.card (Fin 4) : ℝ) *
        ((1 - 1 / 4) ^ 2 * ((3 - 1 : ℕ) : ℝ) / ((3 - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate 3 (1 / 4) ^ 3 := by
  have hΔ : ∀ u : Fin 4, ((⊤ : SimpleGraph (Fin 4)).neighborFinset u).card ≤ 3 := by
    intro u
    have hsub : (⊤ : SimpleGraph (Fin 4)).neighborFinset u ⊆ univ.erase u := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact mem_erase.mpr ⟨hw.ne', mem_univ w⟩
    exact (card_le_card hsub).trans (by simp)
  exact (⊤ : SimpleGraph (Fin 4)).prob_exists_connectedFinset_subset_le_sitePercRate
    (by omega) (by omega) hΔ (by norm_num) (by norm_num)

/-- General exponential-tilting bound on `⊥ : SimpleGraph (Fin 3)` (`z = 2`) and degree-2 tail. -/
example (v : Fin 3) :
    ∑ Φ : Finset (Fin 3) with
        ∃ C : Finset (Fin 3), 2 ≤ C.card ∧ v ∈ C ∧
          (⊥ : SimpleGraph (Fin 3)).IsConnectedFinset C ∧ C ⊆ Φ,
        ((1 / 2 : ℝ) ^ Φ.card * (1 - 1 / 2) ^ (Fintype.card (Fin 3) - Φ.card)) ≤
      (1 / 2) * (1 + 1 / 2) ^ 2 * ((1 + 1 / 2) / 2) ^ (2 - 1) := by
  have hΔ : ∀ u : Fin 3, ((⊥ : SimpleGraph (Fin 3)).neighborFinset u).card ≤ 2 := by
    intro u; simp
  exact (⊥ : SimpleGraph (Fin 3)).prob_exists_connectedFinset_mem_subset_le_degTwo
    hΔ (by norm_num) (by norm_num) v (by omega)

example (v : Fin 3) :
    ∑ Φ : Finset (Fin 3) with
        ∃ C : Finset (Fin 3), 1 ≤ C.card ∧ v ∈ C ∧
          (⊥ : SimpleGraph (Fin 3)).IsConnectedFinset C ∧ C ⊆ Φ,
        ((1 / 3 : ℝ) ^ Φ.card * (1 - 1 / 3) ^ (Fintype.card (Fin 3) - Φ.card)) ≤
      (1 / 3) * (1 - 1 / 3 + (1 / 3) * 2) ^ 2 *
        ((1 - 1 / 3 + (1 / 3) * 2) ^ (2 - 1) / 2) ^ (1 - 1) := by
  have hΔ : ∀ u : Fin 3, ((⊥ : SimpleGraph (Fin 3)).neighborFinset u).card ≤ 2 := by
    intro u; simp
  exact (⊥ : SimpleGraph (Fin 3)).prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one
    hΔ (p := 1 / 3) (by norm_num) (by norm_num) (lam := 2) (by norm_num : (1 : ℝ) ≤ 2) v
    (s := 1) (by omega)

/-- Unified sharp site-percolation threshold existence for both `z = 2` and `z = 3`. -/
example : ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, (G.neighborFinset v).card ≤ 3) → ∀ (v : V) {s : ℕ}, 1 ≤ s →
        ∑ Φ with ∃ C : Finset V, s ≤ C.card ∧ v ∈ C ∧ G.IsConnectedFinset C ∧ C ⊆ Φ,
          ((1 / 3 : ℝ) ^ Φ.card * (1 - 1 / 3) ^ (Fintype.card V - Φ.card)) ≤ C * ρ ^ s := by
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbound⟩ :=
    SimpleGraph.exists_sitePerc_lt_one_of_lt_inv_pred (z := 3) (by omega) (p := 1 / 3)
      (by norm_num) (by norm_num)
  exact ⟨C, ρ, hC, hρ0, hρ1, fun G _ hΔ v _ hs => hbound G hΔ v hs⟩

/-! ### Sharp KP Lemma 2 & Theorem 1 erasure bounds (`KovalevPryadkoPercolation.lean`) -/

example {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
    {P : DistProblem Con Obs ι} {dec : ErasureDecoder P} (hmin : dec.IsMinWeight)
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (((z - 1 : ℕ) : ℝ))⁻¹) :
    ∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * ((z - 1 : ℕ) : ℝ) / ((z - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate z p ^ d :=
  hmin.prob_logicalFail_iid_le_sitePercRate hz hΔ hd hd1 hp0 hp

example {ι ρX ρZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι) {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {decX : ErasureDecoder (C.xDistProblem HZ)} (hdecX : decX.IsClusterHalving)
    {decZ : ErasureDecoder (C.zDistProblem HX)} (hdecZ : decZ.IsClusterHalving)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    (∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        f + decX.decode E (HZ *ᵥ f) ∉ C.C_X, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d) ∧
    (∑ E with ∃ f : ι → F2, F2.support f ⊆ E ∧
        f + decZ.decode E (HX *ᵥ f) ∉ C.C_Z, faultWeight (fun _ => p) E ≤
      (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d) ∧
    (∑ E with ¬ C.toStabCode.CorrectsErasure E, faultWeight (fun _ => p) E ≤
      2 * (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d) :=
  ⟨C.prob_xErasureLogicalFail_iid_le_of_ldpc_sharp hZ hdecX hrowZ hcolZ hrc hdX hd1 hp0 hp,
   C.prob_zErasureLogicalFail_iid_le_of_ldpc_sharp hX hdecZ hrowX hcolX hrc hdZ hd1 hp0 hp,
   C.prob_not_correctsErasure_iid_le_of_ldpc_sharp hX hZ hrowX hcolX hrowZ hcolZ
     hrc hdX hdZ hd1 hp0 hp⟩

example {ι ρX ρZ : Type*} [Fintype ι] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (E : Finset ι) :
    C.toStabCode.CorrectsErasure E ↔
      (∀ x : ι → F2, F2.support x ⊆ E → HZ *ᵥ x = 0 → x ∈ C.C_X) ∧
      (∀ z : ι → F2, F2.support z ⊆ E → HX *ᵥ z = 0 → z ∈ C.C_Z) :=
  C.correctsErasure_toStabCode_iff hX hZ E

/-! ### Two-erasure Singleton bound, finite-`n` erasure capacity converse, and KP K4 rate ceiling -/

/-- Concrete finite-`n` erasure capacity converse for any stabilizer code on `Fin 5`
at `p = 1/4`. -/
example (S : StabCode (Fin 5)) :
    (S.numLogical : ℝ) / (Fintype.card (Fin 5) : ℝ) ≤
      1 - 2 * (1 / 4 : ℝ) +
        2 * ∑ E : Finset (Fin 5) with ¬ S.CorrectsErasure E,
          faultWeight (fun _ => (1 / 4 : ℝ)) E :=
  S.rate_le_erasure_capacity (by decide) (by norm_num) (by norm_num)

example (S : StabCode (Fin 5)) {E₁ E₂ : Finset (Fin 5)}
    (h₁ : S.CorrectsErasure E₁) (h₂ : S.CorrectsErasure E₂) :
    S.numLogical ≤ (E₁ ∪ E₂)ᶜ.card :=
  S.numLogical_le_card_compl_union_of_correctsErasure h₁ h₂

example (S : StabCode (Fin 5)) {E₁ E₂ : Finset (Fin 5)} (hdisj : Disjoint E₁ E₂)
    (h₁ : S.CorrectsErasure E₁) (h₂ : S.CorrectsErasure E₂) :
    S.numLogical ≤ Fintype.card (Fin 5) - E₁.card - E₂.card :=
  S.numLogical_le_sub_card_of_disjoint_erasure hdisj h₁ h₂

example (S : StabCode (Fin 5)) :
    (S.numLogical : ℝ) ≤ (Fintype.card (Fin 5) : ℝ) *
      (1 - 2 * (1 / 5 : ℝ) +
        2 * ∑ E : Finset (Fin 5) with ¬ S.CorrectsErasure E,
          faultWeight (fun _ => (1 / 5 : ℝ)) E) :=
  S.numLogical_le_erasure_capacity (by norm_num) (by norm_num)

example {ι ρX ρZ : Type*} [Fintype ι] [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι) (hn : 0 < Fintype.card ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((((r - 1) * c - 1 : ℕ) : ℝ))⁻¹) :
    (C.toStabCode.numLogical : ℝ) / (Fintype.card ι : ℝ) ≤
      1 - 2 * p + 4 * (Fintype.card ι : ℝ) *
        ((1 - p) ^ 2 * (((r - 1) * c - 1 : ℕ) : ℝ) / (((r - 1) * c - 2 : ℕ) : ℝ) ^ 2) *
        SimpleGraph.sitePercRate ((r - 1) * c) p ^ d :=
  C.rate_le_one_sub_two_mul_add_sitePercRate hn hX hZ hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hp0 hp

example {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
        Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) :=
  CSSCode.limsup_rate_le_one_sub_two_div_pred_of_superlog C hn HX hX HZ hZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hsuper hd_top

example {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 0 < Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : (r - 1) * c = 3)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m => ((C m).toStabCode.numLogical : ℝ) / (Fintype.card (ιF m) : ℝ))
      Filter.atTop (nhds 0) :=
  CSSCode.tendsto_rate_zero_of_adjDeg_three C hn HX hX HZ hZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hgrow

/-! ### Kovalev–Pryadko Theorem 2: sharp Pauli, depolarizing, and ML decoding thresholds (`K5`) -/

example : 0 < kpPauliThreshold 3 ∧ kpPauliThreshold 3 < 1 / 2 :=
  ⟨kpPauliThreshold_pos (by omega), kpPauliThreshold_lt_half (by omega)⟩

example : ConstantOverhead.peierlsThreshold 4 < kpPauliThreshold 4 :=
  peierlsThreshold_lt_kpPauliThreshold (by omega)

example : 4 * kpPauliThreshold 5 * (1 - kpPauliThreshold 5) =
    ((((5 - 1 : ℕ) : ℝ))⁻¹) ^ 2 * (1 - (((5 - 1 : ℕ) : ℝ))⁻¹) ^ (2 * (5 - 2)) :=
  four_mul_kpPauliThreshold_mul_one_sub (by omega)

example : kpPauliRate 3 (1 / 100) < 1 := by
  rw [kpPauliRate_lt_one_iff (by omega) (by norm_num) (by norm_num)]
  norm_num

example : ∑ e : Symp (Fin 3) F2, depolWeight (1 / 10 : ℝ) e = 1 :=
  sum_depolWeight (1 / 10)

example {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
    (P : DistProblem Con Obs ι) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate z p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ +
          (P.mlDecoder (faultWeight (fun _ => p))).decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (fun _ => p) Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p)) *
        kpPauliRate z p ^ d :=
  (P.isML_mlDecoder (faultWeight (fun _ => p))).prob_logicalFail_iid_le_kp
    hz hΔ hd hd1 hp0 hp2 hr

example {ι ρX ρZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι) {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d) (hd1 : 1 ≤ d)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1) :
    ∑ e : Symp ι F2 with
        e + (C.sympMLDecoder HX HZ (depolWeight p)) (HZ *ᵥ Symp.x e, HX *ᵥ Symp.z e) ∉
          C.toStabCode.hat, depolWeight p e ≤
      2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - kpPauliRate ((r - 1) * c) (2 * p / 3))) *
        kpPauliRate ((r - 1) * c) (2 * p / 3) ^ d :=
  (C.isSympML_sympMLDecoder HX HZ (depolWeight p)).prob_depolFail_le_of_ldpc_kp
    hX hZ hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hp0 hp34 hr

example {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : kpPauliRate ((r - 1) * c) (2 * p / 3) < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with
          e + ((C m).sympMLDecoder (HX m) (HZ m) (depolWeight p))
            (HZ m *ᵥ Symp.x e, HX m *ᵥ Symp.z e) ∉ (C m).toStabCode.hat,
          depolWeight p e)
      Filter.atTop (nhds 0) :=
  CSSCode.tendsto_depolMLFail_zero_of_superlog_kp C hn HX hX HZ hZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hp0 hp34 hr
    (fun m => (C m).sympMLDecoder (HX m) (HZ m) (depolWeight p))
    (fun m => (C m).isSympML_sympMLDecoder (HX m) (HZ m) (depolWeight p))
    hsuper hd_top

/-! ### Dumer–Kovalev–Pryadko sharp mixed erasure + Pauli threshold -/

example : dkpRate 4 0 (1 / 100) = kpPauliRate 4 (1 / 100) :=
  dkpRate_zero_left 4 (1 / 100)

example : dkpRate 4 (1 / 10) (1 / 100) <
    Real.exp 1 * (4 : ℝ) * (1 / 10 + 2 * Real.sqrt (1 / 100)) :=
  dkpRate_lt_peierls (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (C : Finset (Fin 4)) :
    ∑ p : Finset (Fin 4) × Finset (Fin 4) with
        C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card,
        faultWeight (fun _ => (1 / 10 : ℝ)) p.1 * faultWeight (fun _ => (1 / 20 : ℝ)) p.2 ≤
      erasurePauliChernoffRate (1 / 10) (1 / 20) ^ C.card :=
  sum_erasurePauli_halfFaulty_le C (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
    (P : DistProblem Con Obs ι) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 +
          (P.mlErasureDecoder (fun E Φ => faultWeight (fun _ => pE) E *
            faultWeight (fun _ => pP) Φ)).decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  (P.isML_mlErasureDecoder (fun E Φ => faultWeight (fun _ => pE) E *
      faultWeight (fun _ => pP) Φ)).prob_erasurePauliFail_iid_le_dkp
    hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr

example {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (HX : ∀ m, Matrix (ρXF m) (ιF m) F2) (hX : ∀ m, LinearCode.ofGenerator (HX m) = (C m).C_X)
    (HZ : ∀ m, Matrix (ρZF m) (ιF m) F2) (hZ : ∀ m, LinearCode.ofGenerator (HZ m) = (C m).C_Z)
    (decX : ∀ m, ErasureDecoder ((C m).xDistProblem (HZ m)))
    (hdecX : ∀ m, (decX m).IsClusterHalving)
    (decZ : ∀ m, ErasureDecoder ((C m).zDistProblem (HX m)))
    (hdecZ : ∀ m, (decZ m).IsClusterHalving)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrowX : ∀ m k, hammingNorm ((HX m).row k) ≤ r)
    (hcolX : ∀ m i, hammingNorm ((HX m).col i) ≤ c)
    (hrowZ : ∀ m k, hammingNorm ((HZ m).row k) ≤ r)
    (hcolZ : ∀ m i, hammingNorm ((HZ m).col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + Symp.mk ((decX m).decode q.1 (HZ m *ᵥ Symp.x q.2))
              ((decZ m).decode q.1 (HX m *ᵥ Symp.z q.2)) ∉ (C m).toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) :=
  CSSCode.tendsto_erasureDepolFail_zero_of_superlog_dkp C hn HX hX HZ hZ decX hdecX decZ hdecZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hd1 hpE0 hpE1 hp0 hp34 hr hsuper hd_top

/-! ### General (non-CSS) stabilizer Kovalev–Pryadko Theorems 1, 2, and `K4` -/

example (Φ : Finset (Fin 3)) :
    ∑ e : Symp (Fin 3) F2 with Symp.support e = Φ, depolWeight (1 / 10 : ℝ) e =
      faultWeight (fun _ => (1 / 10 : ℝ)) Φ :=
  sum_depolWeight_support_marginal (1 / 10) Φ

example {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.limsup (fun m => ((S m).numLogical : ℝ) / (Fintype.card (ιF m) : ℝ)) Filter.atTop ≤
      1 - 2 / ((((r - 1) * c - 1 : ℕ) : ℝ)) :=
  StabCode.limsup_rate_le_one_sub_two_div_pred_of_superlog S hn G hG d hrow hcol hrc hd hd1
    hsuper hd_top

example {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2) (hr : kpPauliRate ((r - 1) * c) p < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ e : Symp (ιF m) F2 with
          e + ((S m).mlSynDecoder (G m) (depolWeight p)) (StabCode.stabSyn (G m) e) ∉ (S m).hat,
          depolWeight p e)
      Filter.atTop (nhds 0) :=
  StabCode.tendsto_depolMLFail_zero_of_superlog_kp S hn G hG d hrow hcol hrc hd hd1 hp0 hp2 hr
    (fun m => (S m).mlSynDecoder (G m) (depolWeight p))
    (fun m => (S m).isMLSyn_mlSynDecoder (G m) (depolWeight p))
    hsuper hd_top

/-! ### General (non-CSS) stabilizer Gottesman Thm 3, residual U12, and mixed DKP -/

example : IsLocalStochasticSymp (ι := Fin 4) (depolWeight (1 / 10 : ℝ)) (fun _ => (1 / 10 : ℝ)) :=
  isLocalStochasticSymp_depolWeight (by norm_num) (by norm_num)

example {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (S : StabCode ι) {G : ρ → Symp ι F2} (hG : Submodule.span F2 (Set.range G) = S.hat)
    {r c d : ℕ} (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc1 : 1 ≤ (r - 1) * c) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {w : Symp ι F2 → ℝ} {p : ℝ} (hw : IsLocalStochasticSymp w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ e : Symp ι F2 with e + StabCode.minWeightSynDecoder G (StabCode.stabSyn G e) ∉ S.hat, w e ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) :=
  (StabCode.isMinWeightSyn_minWeightSynDecoder G).isClusterHalvingSyn.prob_logicalFail_le_of_ldpc
    S hG hrow hcol hrc1 hd hd1 hw hr

example {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    {G : ρ → Symp ι F2} {r c : ℕ} (hrow : ∀ k : ρ, Symp.weight (G k) ≤ r)
    (hcol : ∀ i : ι, (univ.filter fun k : ρ => i ∈ Symp.support (G k)).card ≤ c)
    (hrc1 : 1 ≤ (r - 1) * c) {w : Symp ι F2 → ℝ} {p : ℝ}
    (hw : IsLocalStochasticSymp w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) (T : Finset ι) :
    ∑ e : Symp ι F2 with
        T ⊆ Symp.support (e + StabCode.minWeightSynDecoder G (StabCode.stabSyn G e)),
        w e ≤
      Decoder.peierlsResRate ((r - 1) * c) p ^ T.card :=
  (StabCode.isMinWeightSyn_minWeightSynDecoder G).isClusterHalvingSyn.prob_subset_residual_le
    hrow hcol hrc1 hw hr T

example {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)] [∀ m, Fintype (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (hn : ∀ m, 2 ≤ Fintype.card (ιF m))
    (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    {r c : ℕ} (d : ℕ → ℕ)
    (hrow : ∀ m (k : ρF m), Symp.weight (G m k) ≤ r)
    (hcol : ∀ m (i : ιF m), (univ.filter fun k : ρF m => i ∈ Symp.support (G m k)).card ≤ c)
    (hrc : 3 ≤ (r - 1) * c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp2 : p ≤ 1 / 2)
    (hr : dkpRate ((r - 1) * c) pE p < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + ((S m).mlErasureSynDecoder (G m)
            (fun E e => faultWeight (fun _ => pE) E * depolWeight p e))
            q.1 (StabCode.stabSyn (G m) q.2) ∉ (S m).hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) :=
  StabCode.tendsto_erasureDepolMLFail_zero_of_superlog_dkp S hn G hG d hrow hcol hrc hd hd1
    hpE0 hpE1 hp0 hp2 hr
    (fun m => (S m).mlErasureSynDecoder (G m)
      (fun E e => faultWeight (fun _ => pE) E * depolWeight p e))
    (fun m => (S m).isErasureMLSyn_mlErasureSynDecoder (G m)
      (fun E e => faultWeight (fun _ => pE) E * depolWeight p e))
    hsuper hd_top

/-! ### Sharp Kovalev–Pryadko K6 & Dumer–Kovalev–Pryadko spacetime thresholds -/

example : ConstantOverhead.peierlsThreshold ((4 + 1) * max 3 2) <
    kpPauliThreshold ((4 + 1) * max 3 2) :=
  SpacetimeDKP.peierlsThreshold_spacetime_lt_kpPauliThreshold (by omega)

example {QF CF OF : ℕ → Type*}
    [∀ m, Fintype (QF m)] [∀ m, DecidableEq (QF m)]
    [∀ m, Fintype (CF m)] [∀ m, DecidableEq (CF m)] [∀ m, Fintype (OF m)]
    (P : ∀ m, DistProblem (CF m) (OF m) (QF m)) (T : ℕ → ℕ)
    (hn : ∀ m, 2 ≤ Fintype.card (QF m)) {r c k : ℕ} (d : ℕ → ℕ) (hr1 : 1 ≤ r)
    (hrow : ∀ m j, hammingNorm ((P m).H.row j) ≤ r)
    (hcol : ∀ m q, hammingNorm ((P m).H.col q) ≤ c)
    (hd : ∀ m, (P m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    {C_B : ℝ}
    (hvol : ∀ m, (Fintype.card (ConstantOverheadCircuit.Bit (QF m) (CF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (QF m) : ℝ) ^ k)
    {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (QF m) : ℝ)) Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q :
            Finset (ConstantOverheadCircuit.Bit (QF m) (CF m) (T m)) ×
            Finset (ConstantOverheadCircuit.Bit (QF m) (CF m) (T m)) with
          (ConstantOverheadCircuit.spacetime (P m) (T m)).L *ᵥ
            (F2.indicator q.2 +
              ((ConstantOverheadCircuit.spacetime (P m) (T m)).mlErasureDecoder
                (fun E Φ => faultWeight (SpacetimeDKP.spacetimeErasureRate pE) E *
                  faultWeight (SpacetimeDKP.spacetimeBitRate pD pS) Φ)).decode q.1
                ((ConstantOverheadCircuit.spacetime (P m) (T m)).H *ᵥ F2.indicator q.2)) ≠ 0,
          faultWeight (SpacetimeDKP.spacetimeErasureRate pE) q.1 *
            faultWeight (SpacetimeDKP.spacetimeBitRate pD pS) q.2)
      Filter.atTop (nhds 0) :=
  SpacetimeDKP.tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp P T hn d hr1 hrow hcol hd hd1
    hvol hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr
    (fun m => (ConstantOverheadCircuit.spacetime (P m) (T m)).mlErasureDecoder
      (fun E Φ => faultWeight (SpacetimeDKP.spacetimeErasureRate pE) E *
        faultWeight (SpacetimeDKP.spacetimeBitRate pD pS) Φ))
    (fun m => (ConstantOverheadCircuit.spacetime (P m) (T m)).isML_mlErasureDecoder _)
    hsuper hd_top

/-! ### General non-CSS stabilizer spacetime thresholds & Gottesman Thm 4 (`StabSpacetime`) -/

example {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (G : ρ → Symp ι F2) {T r c : ℕ} (hT : 1 ≤ T)
    {dec : (ρ × Fin T → F2) → StabSpacetime.OpenStabErr ι ρ T}
    (hdec : StabSpacetime.IsClusterHalvingOpenStab G T dec)
    (hrow : ∀ j : ρ, Symp.weight (G j) ≤ r)
    (hcol : ∀ q : ι, (univ.filter fun j : ρ => q ∈ Symp.support (G j)).card ≤ c)
    {w : StabSpacetime.OpenStabErr ι ρ T → ℝ} {p : ℝ}
    (hw : StabSpacetime.IsLocalStochasticOpenStab w (fun _ => p))
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1) :
    IsLocalStochastic (StabSpacetime.stabFinalBoundaryDist G hT dec w)
      (fun _ => SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) p) :=
  StabSpacetime.isLocalStochastic_stabFinalBoundaryDist G hT hdec hrow hcol hw hr

example {ι ρ Sem : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (S : StabCode ι) {G : ρ → Symp ι F2}
    (hG : Submodule.span F2 (Set.range G) = S.hat)
    {T r c d : ℕ} (hT : 1 ≤ T) (hd : S.DistGE d) (hd1 : 1 ≤ d)
    {dec : (ρ × Fin T → F2) → StabSpacetime.OpenStabErr ι ρ T}
    (hdec : StabSpacetime.IsClusterHalvingOpenStab G T dec)
    (hrow : ∀ j : ρ, Symp.weight (G j) ≤ r)
    (hcol : ∀ q : ι, (univ.filter fun j : ρ => q ∈ Symp.support (G j)).card ≤ c)
    (pauliOf : Finset (OpenSpacetime.OpenBit ι ρ T) → StabSpacetime.OpenStabErr ι ρ T)
    (hpauli : ∀ Φ, StabSpacetime.openStabSupp (pauliOf Φ) ⊆ Φ)
    {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenSpacetime.OpenBit ι ρ T) Sem}
    {Circ' : IncompleteCircuit ι Sem}
    (hsim : ∀ {Φ : Finset (OpenSpacetime.OpenBit ι ρ T)} {s r_fin : Symp ι F2},
      s ∈ S.hat →
      Symp.support r_fin ⊆ StabSpacetime.stabFinalBoundaryQubits G hT dec (pauliOf Φ) →
      StabSpacetime.totalOpenStabData T
          (pauliOf Φ + dec (StabSpacetime.openStabDet G T (pauliOf Φ))) = s + r_fin →
      ∀ rl : Circ.Real Φ,
        ∃ rl' : Circ'.Real (StabSpacetime.stabFinalBoundaryQubits G hT dec (pauliOf Φ)),
          Circ'.sem rl' = Circ.sem rl) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => p₀ / 3)
      (Decoder.peierlsFailRate
        (Fintype.card (OpenSpacetime.OpenBit ι ρ T)) ((r + 1) * max c 2) d p) :=
  StabSpacetime.openStab_deltaReduces_div_three S hG hT hd hd1 hdec hrow hcol pauliOf hpauli
    hp₀ hr hp hsim

example {ιF ρF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρF m)] [∀ m, DecidableEq (ρF m)]
    (S : ∀ m, StabCode (ιF m)) (G : ∀ m, ρF m → Symp (ιF m) F2)
    (hG : ∀ m, Submodule.span F2 (Set.range (G m)) = (S m).hat)
    (T : ℕ → ℕ) {r c : ℕ} (hr1 : 1 ≤ r) (d : ℕ → ℕ)
    (hrow : ∀ m (j : ρF m), Symp.weight (G m j) ≤ r)
    (hcol : ∀ m (q : ιF m),
      (univ.filter fun j : ρF m => q ∈ Symp.support (G m j)).card ≤ c)
    (hd : ∀ m, (S m).DistGE (d m)) (hd1 : ∀ m, 1 ≤ d m)
    (hn : ∀ m, 2 ≤ Fintype.card (ιF m)) {C_B : ℝ} {k : ℕ}
    (hvol : ∀ m, (Fintype.card (ConstantOverheadCircuit.Bit (ιF m) (ρF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (ιF m) : ℝ) ^ k)
    {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (dec : ∀ m, Finset (ConstantOverheadCircuit.Bit (ιF m) (ρF m) (T m)) →
      (ρF m × Fin (T m + 1) → F2) → StabSpacetime.ClosedStabErr (ιF m) (ρF m) (T m))
    (hml : ∀ m, StabSpacetime.IsErasureMLClosedStab (S m) (G m) (T m) (fun E x =>
      faultWeight (SpacetimeDKP.spacetimeErasureRate pE) E *
        StabSpacetime.stabSpacetimeDepolWeight pD pS x) (dec m))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ))
      Filter.atTop Filter.atTop)
    (hd_top : Filter.Tendsto (fun m => (d m : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ConstantOverheadCircuit.Bit (ιF m) (ρF m) (T m)) ×
            StabSpacetime.ClosedStabErr (ιF m) (ρF m) (T m) with
          StabSpacetime.totalClosedStabData (T m)
              (q.2 + dec m q.1 (StabSpacetime.closedStabDet (G m) (T m) q.2)) ∉ (S m).hat,
          faultWeight (SpacetimeDKP.spacetimeErasureRate pE) q.1 *
            StabSpacetime.stabSpacetimeDepolWeight pD pS q.2)
      Filter.atTop (nhds 0) :=
  StabSpacetime.tendsto_spacetimeErasureDepolMLFail_zero_of_superlog_dkp S G hG T hr1 d hrow
    hcol hd hd1 hn hvol hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr dec hml hsuper hd_top
