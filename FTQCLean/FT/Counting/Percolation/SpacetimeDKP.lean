/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Circuit
import FTQCLean.FT.Counting.Percolation.DumerKovalevPryadko
import FTQCLean.FT.Counting.Peierls.StabPeierlsAndDKP

/-!
# Sharp Kovalev–Pryadko & Dumer–Kovalev–Pryadko spacetime thresholds for faulty syndromes (K6)

This module lifts the sharp Kovalev–Pryadko (`arXiv:1208.2317v2`, row `K6`) and
Dumer–Kovalev–Pryadko (`arXiv:1412.6172v1` / PRL 115, 050502: *"Thresholds for correcting errors,
erasures, and faulty syndrome measurements in degenerate quantum codes"*) thresholds from
code-capacity decoding to **multi-round phenomenological noisy syndrome extraction**
(`ConstantOverheadCircuit.spacetime P T`), allowing **unequal data and syndrome error rates**
(`pD`, `pS`) as well as **heralded data erasures** (`pE`, with zero erasure probability on syndrome
bits) under cluster-halving, minimum-weight, AND full spacetime maximum-likelihood (`IsML`)
decoding.

## Main results

1. **Decoder bounds for site-dependent rates**:
   `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_nonuniform_le_dkp`,
   `ErasureDecoder.IsML.prob_erasurePauliFail_nonuniform_le_dkp`,
   `Decoder.IsClusterHalving.prob_logicalFail_nonuniform_le_kp`, and
   `Decoder.IsML.prob_logicalFail_nonuniform_le_kp`. The underlying cluster tail and percolation
   bounds are in `FTQCLean/FT/Counting/Percolation/ErasureTilt.lean`.

2. **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`)**:
   * `SpacetimeDKP.spacetimeBitRate pD pS`: assigns data rate `pD` to data bits and syndrome rate
     `pS` to syndrome bits of `Bit Q C T`.
   * `SpacetimeDKP.spacetime_prob_logicalFail_le_kp` &
     `SpacetimeDKP.spacetime_prob_logicalFail_ml_le_kp`: sharp threshold
     `4 p_max (1 - p_max) < p₀² (1 - p₀)^{2(Δ' - 2)}` (`Δ' = (r + 1) * max c 2`,
     `p₀ = (Δ' - 1)⁻¹`, `p_max = max pD pS ≤ 1 / 2`), strictly beating Peierls' `(2 e Δ')⁻²`
     (`SpacetimeDKP.peierlsThreshold_spacetime_lt_kpPauliThreshold`), for cluster-halving,
     minimum-weight, and full spacetime ML decoding.
   * `SpacetimeDKP.tendsto_spacetimeMLFail_zero_of_superlog_kp`: for any polynomial spacetime
     volume `|Bit| ≤ C_B * n_m ^ k` (in particular any polynomial number of rounds `T m`) and
     superlogarithmic distance `d m / log n_m → ∞`, logical failure `→ 0` at the exact sharp
     `kpPauliThreshold ((r + 1) * max c 2)`.

3. **Full Dumer–Kovalev–Pryadko mixed errors + erasures + faulty syndromes threshold**:
   * `SpacetimeDKP.spacetimeErasureRate pE`: assigns erasure probability `pE` to data bits and `0`
     to syndrome measurement bits of `Bit Q C T`.
   * `SpacetimeDKP.spacetime_prob_erasurePauliFail_le_dkp` &
     `SpacetimeDKP.spacetime_prob_erasurePauliFail_ml_le_dkp`:
     sharp mixed threshold `dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1` (equivalently
     `pE + (1 - pE) √(4 p_max (1 - p_max)) < p₀ (1 - p₀)^{Δ' - 2}`) under cluster-halving,
     minimum-weight, and full spacetime heralded-erasure ML decoding.
   * `SpacetimeDKP.tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp`: asymptotic `P_fail → 0`
     for polynomial spacetime volume and superlogarithmic distance `d m / log n_m → ∞`.

## References

* A. A. Kovalev and L. P. Pryadko, *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check
  Codes*, Phys. Rev. A 87, 020304 (2013), `arXiv:1208.2317v2`, Section IV (faulty syndromes).
* I. Dumer, A. A. Kovalev, and L. P. Pryadko, *Thresholds for correcting errors, erasures, and
  faulty syndrome measurements in degenerate quantum codes*, Phys. Rev. Lett. 115, 050502 (2015),
  `arXiv:1412.6172v1`.
-/

open Finset Matrix SimpleGraph ConstantOverheadCircuit

/-! ### Decoder bounds for site-dependent rates -/

section NonuniformDecoders

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

open scoped Classical in
theorem Decoder.IsClusterHalving.prob_logicalFail_nonuniform_le_kp {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {p : ι → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) (hr : kpPauliRate z p_max < 1) :
    ∑ Φ : Finset ι with
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight p Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p_max)) *
        kpPauliRate z p_max ^ d := by
  have hp1 : ∀ i, p i ≤ 1 := fun i => (hp_le i).trans (by linarith)
  have hsub : (univ.filter fun Φ : Finset ι =>
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ⊆
      univ.filter fun Φ : Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ Φ).card := by
    intro Φ hΦ
    obtain ⟨C, hdC, hconn, hhalf⟩ :=
      hdec.exists_halfFaulty_cluster_of_fail hd (mem_filter.mp hΦ).2
    rw [F2.support_indicator] at hhalf
    exact mem_filter.mpr ⟨mem_univ _, C, hdC, hconn, hhalf⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => faultWeight_nonneg hp0 hp1 Φ).trans
    (P.adjGraph.prob_exists_halfFaulty_nonuniform_le_kp hz hΔ hp0 hp_le hp_max0 hp2 hr)

open scoped Classical in
theorem Decoder.IsML.prob_logicalFail_nonuniform_le_kp {dec : Decoder P} {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {p : ι → ℝ} {p_max : ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ p_max) (hp_max0 : 0 ≤ p_max)
    (hp2 : p_max ≤ 1 / 2) (hr : kpPauliRate z p_max < 1)
    (hml : dec.IsML (faultWeight p)) :
    ∑ Φ : Finset ι with
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight p Φ ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - kpPauliRate z p_max)) *
        kpPauliRate z p_max ^ d :=
  (hml.prob_logicalFail_le (P.isMinWeight_minWeightDecoder).1).trans
    ((P.isMinWeight_minWeightDecoder).isClusterHalving.prob_logicalFail_nonuniform_le_kp
      hz hΔ hd hp0 hp_le hp_max0 hp2 hr)

open scoped Classical in
theorem ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_nonuniform_le_dkp
    {dec : ErasureDecoder P} (hdec : dec.IsClusterHalving) {z d : ℕ} (hz : 3 ≤ z)
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ι → ℝ} {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE_max0 : 0 ≤ pE_max)
    (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) (hr : dkpRate z pE_max pP_max < 1) :
    ∑ q : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
        dkpRate z pE_max pP_max ^ d := by
  have hpE_i1 : ∀ i, pE i ≤ 1 := fun i => (hpE_le i).trans hpE1
  have hpP_i1 : ∀ i, pP i ≤ 1 := fun i => (hpP_le i).trans (by linarith)
  have hsub : (univ.filter fun q : Finset ι × Finset ι =>
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0) ⊆
      univ.filter fun q : Finset ι × Finset ι =>
        ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ q.1).card + 2 * ((C \ q.1) ∩ q.2).card := by
    intro q hq
    have hcompat : F2.support (F2.indicator q.2) \ q.1 ⊆ q.2 := by
      rw [F2.support_indicator]
      exact sdiff_subset
    exact mem_filter.mpr ⟨mem_univ _,
      hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat (mem_filter.mp hq).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      mul_nonneg (faultWeight_nonneg hpE0 hpE_i1 q.1) (faultWeight_nonneg hpP0 hpP_i1 q.2)).trans
    (P.adjGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp hz hΔ
      hpE0 hpE_le hpE_max0 hpE1 hpP0 hpP_le hpP_max0 hpP2 hr)

open scoped Classical in
theorem ErasureDecoder.IsML.prob_erasurePauliFail_nonuniform_le_dkp {dec : ErasureDecoder P}
    {z d : ℕ} (hz : 3 ≤ z) (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ z) (hd : P.DistGE d)
    {pE pP : ι → ℝ} {pE_max pP_max : ℝ}
    (hpE0 : ∀ i, 0 ≤ pE i) (hpE_le : ∀ i, pE i ≤ pE_max) (hpE_max0 : 0 ≤ pE_max)
    (hpE1 : pE_max ≤ 1)
    (hpP0 : ∀ i, 0 ≤ pP i) (hpP_le : ∀ i, pP i ≤ pP_max) (hpP_max0 : 0 ≤ pP_max)
    (hpP2 : pP_max ≤ 1 / 2) (hr : dkpRate z pE_max pP_max < 1)
    (hml : dec.IsML (fun E Φ => faultWeight pE E * faultWeight pP Φ)) :
    ∑ q : Finset ι × Finset ι with
        P.L *ᵥ (F2.indicator q.2 + dec.decode q.1 (P.H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight pE q.1 * faultWeight pP q.2 ≤
      (Fintype.card ι : ℝ) / (((z - 2 : ℕ) : ℝ) * (1 - dkpRate z pE_max pP_max)) *
        dkpRate z pE_max pP_max ^ d :=
  (hml.prob_erasurePauliFail_le (P.isMinWeight_minWeightErasureDecoder).1).trans
    ((P.isMinWeight_minWeightErasureDecoder).isClusterHalving
      |>.prob_erasurePauliFail_nonuniform_le_dkp hz hΔ hd
        hpE0 hpE_le hpE_max0 hpE1 hpP0 hpP_le hpP_max0 hpP2 hr)

end NonuniformDecoders

/-! ### Sharp Kovalev–Pryadko `K6` & Full Dumer–Kovalev–Pryadko Spacetime Thresholds -/

namespace SpacetimeDKP

/-- Per-bit phenomenological error rate on `Bit Q C T`: data bits fail at rate `pD`,
syndrome measurements fail at rate `pS`. -/
def spacetimeBitRate {Q C : Type*} {T : ℕ} (pD pS : ℝ) : Bit Q C T → ℝ :=
  Sum.elim (fun _ => pD) (fun _ => pS)

/-- Per-bit heralded erasure rate on `Bit Q C T`: data bits are erased at rate `pE`,
while syndrome measurement bits have erasure rate `0` (not heralded-erased). -/
def spacetimeErasureRate {Q C : Type*} {T : ℕ} (pE : ℝ) : Bit Q C T → ℝ :=
  Sum.elim (fun _ => pE) (fun _ => 0)

/-- For every `r ≥ 1` and `c : ℕ`, the spacetime adjacency degree `(r + 1) * max c 2` is at
least `4 ≥ 3`, so the sharp Kovalev–Pryadko spacetime threshold strictly beats Gottesman's Peierls
threshold `(2 e Δ')⁻²`. -/
theorem peierlsThreshold_spacetime_lt_kpPauliThreshold {r c : ℕ} (hr1 : 1 ≤ r) :
    ConstantOverhead.peierlsThreshold ((r + 1) * max c 2) <
      kpPauliThreshold ((r + 1) * max c 2) :=
  peierlsThreshold_lt_kpPauliThreshold (by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith)

section SpacetimeSingle

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C]

open scoped Classical in
/-- **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`, cluster-halving /
minimum-weight form)**:
for `T` noisy syndrome rounds followed by transversal readout on an `(r, c)`-LDPC problem `P`
(`1 ≤ r`, `P.DistGE d`, spacetime degree `Δ' = (r + 1) * max c 2 ≥ 4`), under independent data
flips (`pD`) and syndrome flips (`pS`) with `0 ≤ pD, pS ≤ 1 / 2` and
`kpPauliRate Δ' (max pD pS) < 1` (equivalently
`4 p_max (1 - p_max) < p₀² (1 - p₀)^{2(Δ' - 2)}` at `p₀ = (Δ' - 1)⁻¹`),
logical failure is at most
`|Bit Q C T| / ((Δ' - 2) (1 - kpPauliRate Δ' (max pD pS))) * kpPauliRate Δ' (max pD pS) ^ d`. -/
theorem spacetime_prob_logicalFail_le_kp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : Decoder (spacetime P T)} (hdec : dec.IsClusterHalving) (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS)
    (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1) :
    ∑ Φ : Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (spacetimeBitRate pD pS) Φ ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - kpPauliRate ((r + 1) * max c 2) (max pD pS))) *
        kpPauliRate ((r + 1) * max c 2) (max pD pS) ^ d := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  have hΔ : ∀ v, ((spacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := fun v => by
    simpa using (spacetime P T).degree_adjGraph_le (hammingNorm_stH_row_le hrow T)
      (hammingNorm_stH_col_le hcol T) v
  exact hdec.prob_logicalFail_nonuniform_le_kp hz hΔ (distGE_spacetime hd T)
    (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
    (fun b => by rcases b with _ | _ <;> [exact le_max_left pD pS; exact le_max_right pD pS])
    (le_max_of_le_left hpD0) (max_le hpD2 hpS2) hr

open scoped Classical in
/-- **Sharp Kovalev–Pryadko phenomenological faulty-syndrome threshold (`K6`, full spacetime ML
decoding)**. -/
theorem spacetime_prob_logicalFail_ml_le_kp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : Decoder (spacetime P T)} (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS)
    (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1)
    (hml : dec.IsML (faultWeight (spacetimeBitRate pD pS))) :
    ∑ Φ : Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0,
        faultWeight (spacetimeBitRate pD pS) Φ ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - kpPauliRate ((r + 1) * max c 2) (max pD pS))) *
        kpPauliRate ((r + 1) * max c 2) (max pD pS) ^ d :=
  (hml.prob_logicalFail_le ((spacetime P T).isMinWeight_minWeightDecoder).1).trans
    (spacetime_prob_logicalFail_le_kp P
      ((spacetime P T).isMinWeight_minWeightDecoder).isClusterHalving
      hr1 hrow hcol hd hpD0 hpS0 hpD2 hpS2 hr)

open scoped Classical in
/-- **Full Dumer–Kovalev–Pryadko (PRL 115, 050502 / arXiv:1412.6172v1) spacetime threshold for
mixed heralded data erasures + data Pauli errors + faulty syndrome measurements (cluster-halving
/ minimum-weight form)**:
under independent heralded data erasures (`pE ∈ [0, 1]`, zero erasures on syndrome bits), data
errors (`pD`), and syndrome measurement errors (`pS`) with `0 ≤ pD, pS ≤ 1 / 2` and
`dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1`, logical failure is at most
`|Bit Q C T| / ((Δ' - 2) (1 - dkpRate Δ' pE (max pD pS))) * dkpRate Δ' pE (max pD pS) ^ d`. -/
theorem spacetime_prob_erasurePauliFail_le_dkp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : ErasureDecoder (spacetime P T)} (hdec : dec.IsClusterHalving) (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1) :
    ∑ q : Finset (Bit Q C T) × Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator q.2 + dec.decode q.1 ((spacetime P T).H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2 ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - dkpRate ((r + 1) * max c 2) pE (max pD pS))) *
        dkpRate ((r + 1) * max c 2) pE (max pD pS) ^ d := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  have hΔ : ∀ v, ((spacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := fun v => by
    simpa using (spacetime P T).degree_adjGraph_le (hammingNorm_stH_row_le hrow T)
      (hammingNorm_stH_col_le hcol T) v
  exact hdec.prob_erasurePauliFail_nonuniform_le_dkp hz hΔ (distGE_spacetime hd T)
    (fun b => by rcases b with _ | _ <;> [exact hpE0; exact le_rfl])
    (fun b => by rcases b with _ | _ <;> [exact le_rfl; exact hpE0])
    hpE0 hpE1
    (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
    (fun b => by rcases b with _ | _ <;> [exact le_max_left pD pS; exact le_max_right pD pS])
    (le_max_of_le_left hpD0) (max_le hpD2 hpS2) hr

open scoped Classical in
/-- **Full Dumer–Kovalev–Pryadko spacetime threshold (full spacetime heralded-erasure ML
decoding)**. -/
theorem spacetime_prob_erasurePauliFail_ml_le_dkp (P : DistProblem C O Q) {T r c d : ℕ}
    {dec : ErasureDecoder (spacetime P T)} (hr1 : 1 ≤ r)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (hml : dec.IsML (fun E Φ =>
      faultWeight (spacetimeErasureRate pE) E * faultWeight (spacetimeBitRate pD pS) Φ)) :
    ∑ q : Finset (Bit Q C T) × Finset (Bit Q C T) with
        (spacetime P T).L *ᵥ
          (F2.indicator q.2 + dec.decode q.1 ((spacetime P T).H *ᵥ F2.indicator q.2)) ≠ 0,
        faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2 ≤
      (Fintype.card (Bit Q C T) : ℝ) /
          (((((r + 1) * max c 2) - 2 : ℕ) : ℝ) *
            (1 - dkpRate ((r + 1) * max c 2) pE (max pD pS))) *
        dkpRate ((r + 1) * max c 2) pE (max pD pS) ^ d :=
  (hml.prob_erasurePauliFail_le ((spacetime P T).isMinWeight_minWeightErasureDecoder).1).trans
    (spacetime_prob_erasurePauliFail_le_dkp P
      ((spacetime P T).isMinWeight_minWeightErasureDecoder).isClusterHalving
      hr1 hrow hcol hd hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr)

end SpacetimeSingle

/-! ### Asymptotic polynomial-round superlogarithmic-distance convergence (`P_fail → 0`) -/

section Asymptotics

open scoped Classical in
/-- **Asymptotic sharp Kovalev–Pryadko `K6` threshold for polynomial rounds and superlogarithmic
distance under full spacetime ML decoding**:
for any family of `(r, c)`-LDPC distance problems `P m` (`1 ≤ r`) with distance `d m` satisfying
`d m / log n_m → ∞` and polynomial spacetime volume `|Bit| ≤ C_B * n_m ^ k`, below
`kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1`, the spacetime ML logical failure probability
tends to `0`. -/
theorem tendsto_spacetimeMLFail_zero_of_superlog_kp {QF CF OF : ℕ → Type*}
    [∀ m, Fintype (QF m)] [∀ m, DecidableEq (QF m)]
    [∀ m, Fintype (CF m)] [∀ m, DecidableEq (CF m)] [∀ m, Fintype (OF m)]
    (P : ∀ m, DistProblem (CF m) (OF m) (QF m)) (T : ℕ → ℕ)
    (hn : ∀ m, 2 ≤ Fintype.card (QF m)) {r c k : ℕ} (d : ℕ → ℕ) (hr1 : 1 ≤ r)
    (hrow : ∀ m j, hammingNorm ((P m).H.row j) ≤ r)
    (hcol : ∀ m q, hammingNorm ((P m).H.col q) ≤ c)
    (hd : ∀ m, (P m).DistGE (d m))
    {C_B : ℝ}
    (hvol : ∀ m, (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (QF m) : ℝ) ^ k)
    {pD pS : ℝ} (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : kpPauliRate ((r + 1) * max c 2) (max pD pS) < 1)
    (dec : ∀ m, Decoder (spacetime (P m) (T m)))
    (hml : ∀ m, (dec m).IsML (faultWeight (spacetimeBitRate pD pS)))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (QF m) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ Φ : Finset (Bit (QF m) (CF m) (T m)) with
          (spacetime (P m) (T m)).L *ᵥ
            (F2.indicator Φ + (dec m).decode ((spacetime (P m) (T m)).H *ᵥ F2.indicator Φ)) ≠ 0,
          faultWeight (spacetimeBitRate pD pS) Φ)
      Filter.atTop (nhds 0) := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  exact tendsto_zero_of_le_card_div_mul_pow
    (fun m => sum_nonneg fun Φ _ =>
      faultWeight_nonneg
        (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
        (fun b => by rcases b with _ | _ <;> (dsimp [spacetimeBitRate]; linarith)) Φ)
    (fun m => spacetime_prob_logicalFail_ml_le_kp (P m) hr1 (hrow m) (hcol m) (hd m)
      hpD0 hpS0 hpD2 hpS2 hr (hml m))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hr.le)) hvol hn
    (kpPauliRate_nonneg hz _) hr hsuper

open scoped Classical in
/-- **Asymptotic full Dumer–Kovalev–Pryadko (PRL 115, 050502) spacetime threshold for polynomial
rounds and superlogarithmic distance under full spacetime heralded-erasure ML decoding**:
below `dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1`, logical failure tends to `0`. -/
theorem tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp {QF CF OF : ℕ → Type*}
    [∀ m, Fintype (QF m)] [∀ m, DecidableEq (QF m)]
    [∀ m, Fintype (CF m)] [∀ m, DecidableEq (CF m)] [∀ m, Fintype (OF m)]
    (P : ∀ m, DistProblem (CF m) (OF m) (QF m)) (T : ℕ → ℕ)
    (hn : ∀ m, 2 ≤ Fintype.card (QF m)) {r c k : ℕ} (d : ℕ → ℕ) (hr1 : 1 ≤ r)
    (hrow : ∀ m j, hammingNorm ((P m).H.row j) ≤ r)
    (hcol : ∀ m q, hammingNorm ((P m).H.col q) ≤ c)
    (hd : ∀ m, (P m).DistGE (d m))
    {C_B : ℝ}
    (hvol : ∀ m, (Fintype.card (Bit (QF m) (CF m) (T m)) : ℝ) ≤
      C_B * (Fintype.card (QF m) : ℝ) ^ k)
    {pE pD pS : ℝ} (hpE0 : 0 ≤ pE) (hpE1 : pE ≤ 1)
    (hpD0 : 0 ≤ pD) (hpS0 : 0 ≤ pS) (hpD2 : pD ≤ 1 / 2) (hpS2 : pS ≤ 1 / 2)
    (hr : dkpRate ((r + 1) * max c 2) pE (max pD pS) < 1)
    (dec : ∀ m, ErasureDecoder (spacetime (P m) (T m)))
    (hml : ∀ m, (dec m).IsML (fun E Φ =>
      faultWeight (spacetimeErasureRate pE) E * faultWeight (spacetimeBitRate pD pS) Φ))
    (hsuper : Filter.Tendsto
      (fun m => (d m : ℝ) / Real.log (Fintype.card (QF m) : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m => ∑ q : Finset (Bit (QF m) (CF m) (T m)) × Finset (Bit (QF m) (CF m) (T m)) with
          (spacetime (P m) (T m)).L *ᵥ
            (F2.indicator q.2 +
              (dec m).decode q.1 ((spacetime (P m) (T m)).H *ᵥ F2.indicator q.2)) ≠ 0,
          faultWeight (spacetimeErasureRate pE) q.1 * faultWeight (spacetimeBitRate pD pS) q.2)
      Filter.atTop (nhds 0) := by
  have hz : 3 ≤ (r + 1) * max c 2 := by have : 2 ≤ max c 2 := le_max_right c 2; nlinarith
  exact tendsto_zero_of_le_card_div_mul_pow
    (fun m => sum_nonneg fun q _ =>
      mul_nonneg
        (faultWeight_nonneg
          (fun b => by rcases b with _ | _ <;> [exact hpE0; exact le_rfl])
          (fun b => by rcases b with _ | _ <;> [exact hpE1; exact zero_le_one]) q.1)
        (faultWeight_nonneg
          (fun b => by rcases b with _ | _ <;> [exact hpD0; exact hpS0])
          (fun b => by rcases b with _ | _ <;> (dsimp [spacetimeBitRate]; linarith)) q.2))
    (fun m => spacetime_prob_erasurePauliFail_ml_le_dkp (P m) hr1 (hrow m) (hcol m) (hd m)
      hpE0 hpE1 hpD0 hpS0 hpD2 hpS2 hr (hml m))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hr.le)) hvol hn
    (dkpRate_nonneg hz hpE0 hpE1) hr hsuper

end Asymptotics

end SpacetimeDKP
