/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.ErasureTilt

/-!
# Dumer–Kovalev–Pryadko sharp mixed erasure + Pauli threshold

This file establishes the sharp unified i.i.d. mixed heralded-erasure + Pauli threshold
(Dumer–Kovalev–Pryadko, arXiv:1412.6172v1 / PRL 115, 050502 (2015)), strictly improving on the
Peierls mixed bound `e * Δ * (pE + 2 * √pP) < 1` in `FTQCLean/FT/Counting/Peierls.lean` in
all three factors simultaneously (`fglK z < e * z`, `√(4 pP (1 - pP)) ≤ 2 √pP`, and the disjoint
factor `(1 - pE)`):

The Chernoff rate, the tail bound for one cluster and the graph percolation bound
(`erasurePauliChernoffRate`, `dkpRate`, `dkpRate_lt_one_iff`, `dkpRate_lt_peierls`,
`sum_erasurePauli_halfFaulty_le`, `SimpleGraph.prob_exists_erasureHalfFaulty_iid_le_dkp`) are in
`FTQCLean/FT/Counting/Percolation/ErasureTilt.lean`. This file gives the decoding thresholds:

1. **Sharp mixed decoding thresholds for cluster-halving, minimum-weight, and ML erasure decoders**:
   - `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_iid_le_dkp` and
     `ErasureDecoder.IsMinWeight.prob_erasurePauliFail_iid_le_dkp`.
   - `ErasureDecoder.IsML`, `DistProblem.mlErasureDecoder`, `DistProblem.isML_mlErasureDecoder`,
     `ErasureDecoder.IsML.prob_erasurePauliFail_le`, and
     `ErasureDecoder.IsML.prob_erasurePauliFail_iid_le_dkp`: exact optimality of heralded-erasure
     maximum-likelihood decoding over every consistent erasure decoder under any joint erasure-error
     law `w E Φ`, yielding the sharp DKP threshold for ML decoding.

2. **`(r, c)`-LDPC CSS codes under mixed heralded erasures and depolarizing noise**:
   - `CSSCode.prob_erasureDepolFail_le_of_ldpc_dkp`: for `0 ≤ pE ≤ 1`, `0 ≤ p ≤ 3 / 4` with
     `pE + (1 - pE) * √(4 (2p/3)(1 - 2p/3)) < p₀ * (1 - p₀)^{z - 2}` (`z = (r - 1) c ≥ 3`,
     `p₀ = (z - 1)⁻¹`), logical failure decays as `2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`.
   - `CSSCode.tendsto_erasureDepolFail_zero_of_ldpc_dkp` and
     `CSSCode.tendsto_erasureDepolFail_zero_of_superlog_dkp`: asymptotic convergence to `0` for
     every superlogarithmic (in particular power-law) distance LDPC CSS family.

## References

* I. Dumer, A. A. Kovalev, and L. P. Pryadko, *Thresholds for correcting errors, erasures, and
  faulty syndrome measurements in degenerate quantum codes*, PRL 115, 050502 (2015),
  arXiv:1412.6172v1.
* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, PRA 87, 020304 (2013), arXiv:1208.2317v2.
-/

open Finset Matrix

/-! ### Part 3: Sharp mixed decoding bounds (cluster-halving, min-weight, and heralded-erasure ML)
-/

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
/-- **Sharp mixed erasure + Pauli threshold for cluster-halving erasure decoders**:
under independent i.i.d. heralded erasures (`pE ∈ [0, 1]`) and Pauli faults (`pP ∈ [0, 1 / 2]`)
with `dkpRate z pE pP < 1`, the probability that there exists a fault vector supported in `E ∪ F`
causing logical failure of `dec` is at most
`|ι| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`. -/
theorem IsClusterHalving.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧
          P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d := by
  have hpP1 : pP ≤ 1 := by linarith
  have hsub :
      (univ.filter fun p : Finset ι × Finset ι =>
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧ P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0) ⊆
      univ.filter fun p : Finset ι × Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ p.1).card + 2 * ((C \ p.1) ∩ p.2).card := by
    intro p hp
    obtain ⟨f, hcompat, hfail⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ p,
      hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat hfail⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) p.1)
        (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) p.2)).trans
    (P.adjGraph.prob_exists_erasureHalfFaulty_iid_le_dkp hz hΔ hpE0 hpE1 hpP0 hpP2 hr)

open scoped Classical in
/-- Minimum-weight specialization of `IsClusterHalving.prob_erasurePauliFail_iid_le_dkp`. -/
theorem IsMinWeight.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    (hmin : dec.IsMinWeight) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧
          P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  hmin.isClusterHalving.prob_erasurePauliFail_iid_le_dkp hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr

open scoped Classical in
/-- Exact-error form for a fixed fault vector `F2.indicator Φ` (the error is `Φ`, not worst-case
over `E`): specialized from `prob_erasurePauliFail_iid_le_dkp`. -/
theorem IsClusterHalving.prob_erasurePauliExactFail_iid_le_dkp {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d := by
  have hpP1 : pP ≤ 1 := by linarith
  have hsub :
      (univ.filter fun p : Finset ι × Finset ι =>
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0) ⊆
      univ.filter fun p : Finset ι × Finset ι =>
        ∃ f : ι → F2, F2.support f \ p.1 ⊆ p.2 ∧ P.L *ᵥ (f + dec.decode p.1 (P.H *ᵥ f)) ≠ 0 := by
    intro p hp
    refine mem_filter.mpr ⟨mem_univ p, F2.indicator p.2, ?_, (mem_filter.mp hp).2⟩
    rw [F2.support_indicator]
    exact sdiff_subset
  exact (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) p.1)
        (faultWeight_nonneg (fun _ => hpP0) (fun _ => hpP1) p.2)).trans
    (hdec.prob_erasurePauliFail_iid_le_dkp hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr)

/-! #### Maximum-Likelihood (ML) heralded-erasure decoding -/

open scoped Classical in
/-- An erasure decoder `dec` is **maximum-likelihood (ML)** with respect to joint erasure-fault
weights `w : Finset ι → Finset ι → ℝ` if it is consistent and, for every erasure set `E` and every
valid syndrome `s = P.H *ᵥ c`, the logical coset chosen by `dec.decode E s` maximizes total
`w E Φ`-weight among all consistent cosets. -/
def IsML (dec : ErasureDecoder P) (w : Finset ι → Finset ι → ℝ) : Prop :=
  dec.IsConsistent ∧
    ∀ (E : Finset ι) (s : Con → F2) (c : ι → F2), P.H *ᵥ c = s →
      ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ ≤
        ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + dec.decode E s) = 0, w E Φ

/-- Canonical maximum-likelihood erasure decoder for `P` under joint weights `w E Φ`. -/
noncomputable def _root_.DistProblem.mlErasureDecoder (P : DistProblem Con Obs ι)
    (w : Finset ι → Finset ι → ℝ) : ErasureDecoder P where
  decode E s :=
    open Classical in
    if hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = s).Nonempty then
      Classical.choose <|
        Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = s)
          (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧ P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ) hs
    else
      0

/-- The canonical `P.mlErasureDecoder w` satisfies `ErasureDecoder.IsML w`. -/
theorem _root_.DistProblem.isML_mlErasureDecoder (P : DistProblem Con Obs ι)
    (w : Finset ι → Finset ι → ℝ) : (P.mlErasureDecoder w).IsML w := by
  classical
  constructor
  · intro E f
    have hs : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty :=
      ⟨f, mem_filter.mpr ⟨mem_univ f, rfl⟩⟩
    change P.H *ᵥ (if hs' : (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f).Nonempty then
        Classical.choose (Finset.exists_max_image _ _ hs') else 0) = P.H *ᵥ f
    simp only [hs, ↓reduceDIte]
    exact (mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c : ι → F2 => P.H *ᵥ c = P.H *ᵥ f)
        (fun c => ∑ Φ with P.H *ᵥ F2.indicator Φ = P.H *ᵥ f ∧
          P.L *ᵥ (F2.indicator Φ + c) = 0, w E Φ) hs)).1).2
  · intro E s c hc
    have hs : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty :=
      ⟨c, mem_filter.mpr ⟨mem_univ c, hc⟩⟩
    have hspec := Classical.choose_spec
      (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
        (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
          P.L *ᵥ (F2.indicator Φ + c') = 0, w E Φ) hs)
    have hdec : (P.mlErasureDecoder w).decode E s = Classical.choose
        (Finset.exists_max_image (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s)
          (fun c' => ∑ Φ with P.H *ᵥ F2.indicator Φ = s ∧
            P.L *ᵥ (F2.indicator Φ + c') = 0, w E Φ) hs) := by
      change (if hs' : (univ.filter fun c' : ι → F2 => P.H *ᵥ c' = s).Nonempty then _ else 0) = _
      simp only [hs, ↓reduceDIte]
    rw [hdec]
    exact hspec.2 c (mem_filter.mpr ⟨mem_univ c, hc⟩)

open scoped Classical in
/-- **Heralded-erasure ML optimality**: under any joint weight `w : Finset ι → Finset ι → ℝ`,
any ML erasure decoder `dec` has logical failure weight at most that of every consistent erasure
decoder `dec'`. -/
theorem IsML.prob_erasurePauliFail_le {dec dec' : ErasureDecoder P}
    {w : Finset ι → Finset ι → ℝ} (hml : dec.IsML w) (hcons : dec'.IsConsistent) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2 ≤
      ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec'.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2 := by
  have hrew : ∀ d : ErasureDecoder P,
      (∑ p : Finset ι × Finset ι with
          P.L *ᵥ (F2.indicator p.2 + d.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0, w p.1 p.2) =
        ∑ E : Finset ι,
          ∑ Φ with P.L *ᵥ (F2.indicator Φ + d.decode E (P.H *ᵥ F2.indicator Φ)) ≠ 0, w E Φ := by
    intro d
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_filter]
  rw [hrew dec, hrew dec']
  refine sum_le_sum fun E _ => ?_
  have hdE_ml : Decoder.IsML (⟨dec.decode E⟩ : Decoder P) (w E) :=
    ⟨fun f => hml.1 E f, fun s c hc => hml.2 E s c hc⟩
  have hdE'_cons : Decoder.IsConsistent (⟨dec'.decode E⟩ : Decoder P) := fun f => hcons E f
  simpa using hdE_ml.prob_logicalFail_le hdE'_cons

open scoped Classical in
/-- **Sharp mixed erasure + Pauli threshold for ML heralded-erasure decoding**:
under independent i.i.d. erasures (`pE ∈ [0, 1]`) and Pauli faults (`pP ∈ [0, 1 / 2]`) with
`dkpRate z pE pP < 1`, any ML erasure decoder has logical failure probability at most
`|ι| / ((z - 2) (1 - dkpRate z pE pP)) * (dkpRate z pE pP) ^ d`. -/
theorem IsML.prob_erasurePauliFail_iid_le_dkp {dec : ErasureDecoder P}
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z)
    (hd : P.DistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate z pE pP < 1)
    (hml : dec.IsML (fun E Φ => faultWeight (fun _ => pE) E * faultWeight (fun _ => pP) Φ)) :
    ∑ p : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator p.2 + dec.decode p.1 (P.H *ᵥ F2.indicator p.2)) ≠ 0,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE pP)) *
        dkpRate z pE pP ^ d :=
  (hml.prob_erasurePauliFail_le P.isMinWeight_minWeightErasureDecoder.1).trans
    (P.isMinWeight_minWeightErasureDecoder.isClusterHalving.prob_erasurePauliExactFail_iid_le_dkp
      hz hΔ hd hpE0 hpE1 hpP0 hpP2 hr)

end ErasureDecoder

/-! ### Part 4: `(r, c)`-LDPC CSS codes under mixed heralded erasures + depolarizing noise -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `X`-sector mixed erasure + Pauli threshold
(`dkpRate ((r - 1) c) pE pP < 1`) for any erasure-cluster-halving decoder. -/
theorem prob_xErasurePauliFail_iid_le_of_ldpc_dkp {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : ErasureDecoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.XDistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate ((r - 1) * c) pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        F2.indicator p.2 + dec.decode p.1 (HZ *ᵥ F2.indicator p.2) ∉ C.C_X,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE pP)) *
        dkpRate ((r - 1) * c) pE pP ^ d := by
  have hEq :
      (univ.filter fun p : Finset ι × Finset ι =>
        F2.indicator p.2 + dec.decode p.1 (HZ *ᵥ F2.indicator p.2) ∉ C.C_X) =
      univ.filter fun p : Finset ι × Finset ι =>
        (C.xDistProblem HZ).L *ᵥ
          (F2.indicator p.2 + dec.decode p.1 ((C.xDistProblem HZ).H *ᵥ F2.indicator p.2)) ≠ 0 := by
    ext p
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hEq]
  exact hdec.prob_erasurePauliExactFail_iid_le_dkp hrc
    ((C.xDistProblem HZ).degree_adjGraph_le hrow hcol)
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hpE0 hpE1 hpP0 hpP2 hr

open scoped Classical in
/-- Sharp `(r, c)`-LDPC CSS `Z`-sector mixed erasure + Pauli threshold
(`dkpRate ((r - 1) c) pE pP < 1`) for any erasure-cluster-halving decoder. -/
theorem prob_zErasurePauliFail_iid_le_of_ldpc_dkp {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : ErasureDecoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hd : C.ZDistGE d)
    {pE pP : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hpP0 : 0 ≤ pP) (hpP2 : pP ≤ 1 / 2)
    (hr : dkpRate ((r - 1) * c) pE pP < 1) :
    ∑ p : Finset ι × Finset ι with
        F2.indicator p.2 + dec.decode p.1 (HX *ᵥ F2.indicator p.2) ∉ C.C_Z,
        faultWeight (fun _ => pE) p.1 * faultWeight (fun _ => pP) p.2 ≤
      (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE pP)) *
        dkpRate ((r - 1) * c) pE pP ^ d :=
  C.dual.prob_xErasurePauliFail_iid_le_of_ldpc_dkp hX hdec hrow hcol hrc hd hpE0 hpE1 hpP0 hpP2 hr

/-- A joint erasure-depolarizing event on one Pauli component has the probability of the same
event on pairs of fault sets. -/
private theorem sum_erasure_depolWeight_eq (p : ℝ) (w : Finset ι → ℝ)
    (P : Finset ι → (ι → F2) → Prop) [∀ E, DecidablePred (P E)] (y : Symp ι F2 → ι → F2)
    (hy : ∀ E, ∑ e with P E (y e), depolWeight p e =
      ∑ Φ with P E (F2.indicator Φ), faultWeight (fun _ => 2 * p / 3) Φ) :
    ∑ q : Finset ι × Symp ι F2 with P q.1 (y q.2), w q.1 * depolWeight p q.2 =
      ∑ q : Finset ι × Finset ι with P q.1 (F2.indicator q.2),
        w q.1 * faultWeight (fun _ => 2 * p / 3) q.2 := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun E _ => ?_
  dsimp only
  rw [← sum_filter, ← sum_filter, ← mul_sum, ← mul_sum, hy]

open scoped Classical in
/-- **Sharp mixed heralded-erasure + depolarizing threshold on `(r, c)`-LDPC CSS codes**
(Dumer–Kovalev–Pryadko, arXiv:1412.6172v1):
under independent i.i.d. heralded erasures (`pE ∈ [0, 1]`) and single-qubit depolarizing errors
(`p ∈ [0, 3 / 4]`) below `dkpRate ((r - 1) * c) pE (2 * p / 3) < 1` (equivalently
`pE + (1 - pE) * √(4 (2 p / 3) (1 - 2 p / 3)) < p₀ * (1 - p₀)^{z - 2}` with
`z = (r - 1) c ≥ 3`, `p₀ = (z - 1)⁻¹`), independent `X`/`Z` erasure-cluster-halving decoding fails
logically with probability at most
`2 |ι| / ((z - 2) (1 - ρ)) * ρ ^ d`, `ρ = dkpRate ((r - 1) * c) pE (2 * p / 3)`. -/
theorem prob_erasureDepolFail_le_of_ldpc_dkp {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {decX : ErasureDecoder (C.xDistProblem HZ)} (hdecX : decX.IsClusterHalving)
    {decZ : ErasureDecoder (C.zDistProblem HX)} (hdecZ : decZ.IsClusterHalving)
    {r c d : ℕ}
    (hrowX : ∀ k, hammingNorm (HX.row k) ≤ r) (hcolX : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrowZ : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcolZ : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 3 ≤ (r - 1) * c) (hdX : C.XDistGE d) (hdZ : C.ZDistGE d)
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1) :
    ∑ q : Finset ι × Symp ι F2 with
        q.2 + Symp.mk (decX.decode q.1 (HZ *ᵥ Symp.x q.2))
            (decZ.decode q.1 (HX *ᵥ Symp.z q.2)) ∉ C.toStabCode.hat,
        faultWeight (fun _ => pE) q.1 * depolWeight p q.2 ≤
      2 * (Fintype.card ι : ℝ) /
          ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - dkpRate ((r - 1) * c) pE (2 * p / 3))) *
        dkpRate ((r - 1) * c) pE (2 * p / 3) ^ d := by
  have hp1 : p ≤ 1 := by linarith
  have hw0 : ∀ q : Finset ι × Symp ι F2,
      0 ≤ faultWeight (fun _ => pE) q.1 * depolWeight p q.2 := fun q =>
    mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) q.1)
      (depolWeight_nonneg hp0 hp1 q.2)
  let SX := univ.filter fun q : Finset ι × Symp ι F2 =>
    Symp.x q.2 + decX.decode q.1 (HZ *ᵥ Symp.x q.2) ∉ C.C_X
  let SZ := univ.filter fun q : Finset ι × Symp ι F2 =>
    Symp.z q.2 + decZ.decode q.1 (HX *ᵥ Symp.z q.2) ∉ C.C_Z
  have hsub :
      (univ.filter fun q : Finset ι × Symp ι F2 =>
        q.2 + Symp.mk (decX.decode q.1 (HZ *ᵥ Symp.x q.2))
            (decZ.decode q.1 (HX *ᵥ Symp.z q.2)) ∉ C.toStabCode.hat) ⊆ SX ∪ SZ := by
    intro q hq
    have hnot := (mem_filter.mp hq).2
    rw [CSSCode.mem_hat_toStabCode] at hnot
    rcases not_and_or.mp hnot with hx | hz
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ q, hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ q, hz⟩)
  have hXeq := sum_erasure_depolWeight_eq p (faultWeight fun _ => pE)
    (fun E x => x + decX.decode E (HZ *ᵥ x) ∉ C.C_X) Symp.x
    fun E => sum_depolWeight_x_event p (fun x => x + decX.decode E (HZ *ᵥ x) ∉ C.C_X)
  have hZeq := sum_erasure_depolWeight_eq p (faultWeight fun _ => pE)
    (fun E z => z + decZ.decode E (HX *ᵥ z) ∉ C.C_Z) Symp.z
    fun E => sum_depolWeight_z_event p (fun z => z + decZ.decode E (HX *ᵥ z) ∉ C.C_Z)
  have hXbound := C.prob_xErasurePauliFail_iid_le_of_ldpc_dkp hZ hdecX hrowZ hcolZ hrc hdX
    hpE0 hpE1 (by linarith) (by linarith) hr
  have hZbound := C.prob_zErasurePauliFail_iid_le_of_ldpc_dkp hX hdecZ hrowX hcolX hrc hdZ
    hpE0 hpE1 (by linarith) (by linarith) hr
  refine (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hw0 q).trans ?_
  refine (show _ ≤ (∑ q ∈ SX, faultWeight (fun _ => pE) q.1 * depolWeight p q.2) +
      ∑ q ∈ SZ, faultWeight (fun _ => pE) q.1 * depolWeight p q.2 by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => hw0 q)).trans ?_
  rw [hXeq, hZeq]
  exact (add_le_add hXbound hZbound).trans_eq (by ring)

open scoped Classical in
/-- **Asymptotic Dumer–Kovalev–Pryadko mixed erasure + depolarizing threshold**:
for any `(r, c)`-LDPC CSS family with `(r - 1) c ≥ 3` and `|ι m| * ρ ^ (d m) → 0` for all
`ρ ∈ [0, 1)`, below `dkpRate ((r - 1) * c) pE (2 * p / 3) < 1`, logical failure of any
erasure-cluster-halving decoders tends to `0`. -/
theorem tendsto_erasureDepolFail_zero_of_ldpc_dkp {ιF ρXF ρZF : ℕ → Type*}
    [∀ m, Fintype (ιF m)] [∀ m, DecidableEq (ιF m)]
    [∀ m, Fintype (ρXF m)] [∀ m, Fintype (ρZF m)]
    (C : ∀ m, CSSCode (ιF m))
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
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m))
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1)
    (hgrow : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      Filter.Tendsto (fun m => (Fintype.card (ιF m) : ℝ) * ρ ^ d m) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + Symp.mk ((decX m).decode q.1 (HZ m *ᵥ Symp.x q.2))
              ((decZ m).decode q.1 (HX m *ᵥ Symp.z q.2)) ∉ (C m).toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) := by
  let ρ : ℝ := dkpRate ((r - 1) * c) pE (2 * p / 3)
  let K : ℝ := 2 / ((((r - 1) * c - 2 : ℕ) : ℝ) * (1 - ρ))
  have hρ0 : 0 ≤ ρ := dkpRate_nonneg hrc hpE0 hpE1
  have hupper : Filter.Tendsto (fun m => K * ((Fintype.card (ιF m) : ℝ) * ρ ^ d m))
      Filter.atTop (nhds 0) := by
    simpa using (hgrow ρ hρ0 hr).const_mul K
  refine squeeze_zero (fun m => sum_nonneg fun q _ =>
      mul_nonneg (faultWeight_nonneg (fun _ => hpE0) (fun _ => hpE1) q.1)
        (depolWeight_nonneg hp0 (by linarith) q.2))
    (fun m => ?_) hupper
  have h := (C m).prob_erasureDepolFail_le_of_ldpc_dkp (hX m) (hZ m) (hdecX m) (hdecZ m)
    (hrowX m) (hcolX m) (hrowZ m) (hcolZ m) hrc (hdX m) (hdZ m) hpE0 hpE1 hp0 hp34 hr
  simpa only [K, ρ, div_mul_eq_mul_div, mul_div_assoc, mul_assoc, mul_comm, mul_left_comm] using h

open scoped Classical in
/-- **Superlogarithmic-distance specialization of `tendsto_erasureDepolFail_zero_of_ldpc_dkp`**. -/
theorem tendsto_erasureDepolFail_zero_of_superlog_dkp {ιF ρXF ρZF : ℕ → Type*}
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
    (hdX : ∀ m, (C m).XDistGE (d m)) (hdZ : ∀ m, (C m).ZDistGE (d m))
    {pE p : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1) (hp0 : 0 ≤ p) (hp34 : p ≤ 3 / 4)
    (hr : dkpRate ((r - 1) * c) pE (2 * p / 3) < 1)
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (ιF m) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (ιF m) × Symp (ιF m) F2 with
          q.2 + Symp.mk ((decX m).decode q.1 (HZ m *ᵥ Symp.x q.2))
              ((decZ m).decode q.1 (HX m *ᵥ Symp.z q.2)) ∉ (C m).toStabCode.hat,
          faultWeight (fun _ => pE) q.1 * depolWeight p q.2)
      Filter.atTop (nhds 0) := by
  refine tendsto_erasureDepolFail_zero_of_ldpc_dkp C HX hX HZ hZ decX hdecX decZ hdecZ d
    hrowX hcolX hrowZ hcolZ hrc hdX hdZ hpE0 hpE1 hp0 hp34 hr fun ρ hρ0 hρ1 => ?_
  simpa using tendsto_card_pow_mul_pow_zero_of_superlog 1 hn hρ0 hρ1 hsuper

end CSSCode
