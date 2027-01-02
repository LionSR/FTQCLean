/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.FT.Counting.Peierls

/-!
# Peierls thresholds for Detector Error Models

The Peierls percolation decoding thresholds of `FTQCLean.FT.Counting.Peierls`, applied at the
circuit level through the Detector Error Model of `FTQCLean.Circuit.Dem`: under local stochastic
fault noise, the observable decoding failure probability of a cluster-halving (in particular a
minimum-weight) DEM decoder is exponentially suppressed in the fault distance.

These theorems are kept apart from `FTQCLean.Circuit.Dem` so that the modules that use only the
DEM construction do not depend on the probability theory of `FTQCLean.FT.Counting.Peierls`; see
`docs/build_cost_imports.md`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Theorem 3;
* N. Delfosse and A. Paetznick, *Spacetime codes of Clifford circuits* (`2304.05943v2`).

## Main statements

* `dem_prob_logicalFail_le_of_isClusterHalving`, `dem_prob_logicalFail_le_of_isMinWeight`,
  `dem_prob_logicalFail_le_of_ldpc`: circuit-level Peierls local-stochastic decoding thresholds
  via the DEM.
* `phenomDem_prob_logicalFail_le_of_ldpc`: the threshold for the phenomenological DEM of repeated
  stabilizer extraction.
-/

open Finset Matrix

section DemDecoding

variable {ι D O : Type*} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype O]

/-- **Circuit-level Peierls threshold for cluster-halving DEM decoders**: if the DEM has fault
distance at least `d ≥ 1` and adjacency-graph degree at most `Δ ≥ 1`, then under local stochastic
fault noise of uniform rate `p` with `2 * e * Δ * √p < 1`, the circuit-level observable decoding
failure probability is exponentially suppressed in `d`. -/
theorem dem_prob_logicalFail_le_of_isClusterHalving (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hsum_eq :
      (∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ) =
        ∑ Φ with (dem c δ Λ).L *ᵥ
          (F2.indicator Φ + dec.decode ((dem c δ Λ).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dem_logicalFail_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le hΔ hΔ1 ((le_faultMinWt_iff c δ Λ).1 hd) hd1 hw hr

/-- **Circuit-level Peierls threshold for minimum-weight DEM decoders**: specialization of
`Decoder.IsMinWeight.prob_logicalFail_le` to `dem c δ Λ` via `dem_sound_comb`. -/
theorem dem_prob_logicalFail_le_of_isMinWeight (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hmin : dec.IsMinWeight) {Δ d : ℕ}
    (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  dem_prob_logicalFail_le_of_isClusterHalving c δ Λ hmin.isClusterHalving hΔ hΔ1 hd hd1 hw hr

/-- **LDPC circuit-level Peierls threshold**: when `(dem c δ Λ).H` has row weights at most `r` and
column weights at most `c_w` with `1 ≤ (r - 1) * c_w`, any cluster-halving (in particular
minimum-weight) DEM decoder achieves exponential logical error suppression below
`2 * e * (r - 1) * c_w * √p < 1`. -/
theorem dem_prob_logicalFail_le_of_ldpc (c : FlatCircuit ι) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving) {r c_w d : ℕ}
    (hrow : ∀ k, hammingNorm ((dem c δ Λ).H.row k) ≤ r)
    (hcol : ∀ μ, hammingNorm ((dem c δ Λ).H.col μ) ≤ c_w)
    (hrc : 1 ≤ (r - 1) * c_w) (hd : (d : ℕ∞) ≤ faultMinWt c δ Λ) (hd1 : 1 ≤ d)
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with δ.obs *ᵥ Λ.rShift Φ ≠ (dem c δ Λ).L *ᵥ dec.decode (δ.det *ᵥ Λ.rShift Φ), w Φ ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c_w : ℕ) : ℝ) * Real.sqrt p) :=
  dem_prob_logicalFail_le_of_isClusterHalving c δ Λ hdec
    ((dem c δ Λ).degree_adjGraph_le hrow hcol) hrc hd hd1 hw hr

end DemDecoding

section RepeatMeas

/-- **LDPC phenomenological Peierls threshold**: for any stabilizer extraction circuit
`repeatMeasCircuit M T` whose generators have Pauli weight at most `r_row` and qubit participation
at most `c_col`, any minimum-weight (or cluster-halving) decoder on the phenomenological DEM has
exponentially suppressed logical failure probability in `d ≤ faultMinWt` below the explicit
threshold `2 * e * (3 * r_row + 1) * max 2 c_col * √p < 1`. -/
theorem phenomDem_prob_logicalFail_le_of_ldpc {ι O : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype O] {r : ℕ} (M : Fin r → Pauli ι) (T : ℕ)
    (obs : Matrix O (Fin (repeatMeasCircuit M T).numMeas) F2)
    {dec : Decoder (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T))}
    (hdec : dec.IsClusterHalving) {r_row c_col d : ℕ}
    (hr : ∀ i : Fin r, (M i).weight ≤ r_row)
    (hc : ∀ q : ι, (Finset.univ.filter fun i : Fin r => q ∈ (M i).support).card ≤ c_col)
    (hd : (d : ℕ∞) ≤ faultMinWt (repeatMeasCircuit M T) (diffDetectors M T obs)
      (phenomFaultModel M T))
    (hd1 : 1 ≤ d) {w : Finset (phenomFaultModel M T).Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp : 2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with
        (diffDetectors M T obs).obs *ᵥ (phenomFaultModel M T).rShift Φ ≠
          (dem (repeatMeasCircuit M T) (diffDetectors M T obs) (phenomFaultModel M T)).L *ᵥ
            dec.decode ((diffDetectors M T obs).det *ᵥ (phenomFaultModel M T).rShift Φ), w Φ ≤
      (Fintype.card (phenomFaultModel M T).Mech : ℝ) /
          (Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((3 * r_row + 1) * max 2 c_col : ℕ) : ℝ) * Real.sqrt p) := by
  have hrc : 1 ≤ ((3 * r_row + 2) - 1) * max 2 c_col := by
    have h2 : 2 ≤ max 2 c_col := le_max_left _ _
    have h1 : 1 ≤ 3 * r_row + 1 := Nat.succ_le_succ (Nat.zero_le _)
    simpa [Nat.add_sub_cancel] using Nat.mul_le_mul h1 (le_trans (by decide : 1 ≤ 2) h2)
  simpa [Nat.add_sub_cancel] using
    dem_prob_logicalFail_le_of_ldpc (repeatMeasCircuit M T) (diffDetectors M T obs)
      (phenomFaultModel M T) hdec (hammingNorm_row_phenomDem_le M T obs hr)
      (hammingNorm_col_phenomDem_le M T obs hc) hrc hd hd1 hw
      (by simpa [Nat.add_sub_cancel] using hp)

end RepeatMeas
