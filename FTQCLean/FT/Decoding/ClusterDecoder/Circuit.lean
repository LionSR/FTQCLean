/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Gallager
import FTQCLean.FT.ConstantOverhead.Protocol.CSS
import FTQCLean.FT.Decoding.ClusterDecoder.Topological

/-!
# Cluster decoders of quantum LDPC codes under circuit noise

`FTQCLean/FT/ConstantOverhead/Protocol/CSS.lean` formalizes the bounded-depth syndrome-extraction
circuits of a CSS code (Gottesman, arXiv:1310.2984v3, Sections 3–4): one ancilla per check, `CNOT`s
at the steps of a schedule, faults that are arbitrary Pauli errors at every preparation, idle step,
gate, measurement and readout, chosen by an adversary on a local stochastic fault path, and the hook
errors by which an ancilla error is copied onto later data qubits of its check. The errors left by
the circuit on the spacetime bits of one sector (the data flips of every round and the outcome
flips) are derived from the circuit, the detectors of the circuit are those of the spacetime
matrix `stH`, and the bits are local stochastic with rate `spRate K m p = (K p) ^ (1 / m)` when a
fault spreads onto at most `m` bits and at most `K` locations spread onto a bit. The decoders of
that file are cluster-halving decoders, such as minimum-weight decoding.

Here the same circuit is decoded by the cluster decoder of
`FTQCLean/FT/Decoding/ClusterDecoder/Threshold.lean` applied to the detectors (`IsClusterDecoder`):
grow the unsolvable clusters, then take any solution inside each cluster. Its threshold follows from
`ClusterGrowth.prob_fail_le`, with exponent `k` where `(Δ + 1) ^ k < d`.

## Main results

* `exists_isClusterDecoder`: cluster decoders exist for every decoding problem.
* `prob_logicalFail_of_spread_le_cluster`: the failure bound for any circuit with bounded spreading.
* `prob_bitFail_le_cluster`, `prob_phaseFail_le_cluster`: the two sectors of a CSS block under
  circuit noise, hooks included.
* `gallager_bitFail_le_cluster`, `gallager_phaseFail_le_cluster`: for the hypergraph products of
  Gallager codes of `ConstantOverheadGallager` (rate at least `1/5`, checks of weight at most `12`,
  distance at least `m + 2`, polynomial in the number of qubits), every block, every number of
  rounds and every schedule: failure at most `|Bit| / (e Δ) · r ^ k / (1 - r)` with `Δ = 168` for
  all `k ≥ 1` with `169 ^ k < m + 2`, if the circuit noise has `(K p) ^ (1 / M) ≤ q ^ 145`,
  `r = 2 e Δ q < 1`, `K = secK 12 12 S` and `M = secM 12 12 = 182`.

## Comparison with the sources

Kovalev and Pryadko, arXiv:1208.2317, prove that any LDPC family whose distance grows as a power of
the length has a threshold for erasures and for depolarizing noise on the qubits, with
maximum-likelihood decoding. Gottesman, arXiv:1310.2984v3, proves the threshold under circuit noise
for LDPC families whose distance grows, with minimum-weight decoding ("a (not necessarily efficient)
decoding algorithm"), and notes that some code families lack an efficient decoder, so that his
result then needs free classical computation. The library has his theorem for cluster-halving
decoders such as minimum-weight decoding. Here the decoder is the cluster decoder, which runs in
polynomial time (growth for at most as many rounds as there are detectors, Gaussian elimination per
cluster; the running time is not formalized). Fawzi, Grospellier and Leverrier, arXiv:1808.03821,
prove a threshold under circuit noise for small-set-flip on quantum expander codes, which needs
expansion; the statement here needs only bounded weights and polynomial distance, a stronger
condition on the distance than Gottesman's. A search of the literature was limited; we found no
earlier proof of a circuit-level threshold for a union-find decoder of LDPC codes with polynomial
distance.

## What the numbers say

The bound tends to zero only if `r ^ k` beats the number of bits. For the Gallager family the
distance is about `N ^ (1 / 14)`, so `k` is about `log N / (14 log 169)`, and the rate `q` must be
below about `169 ^ (-14)`, while `p` enters through `(K p) ^ (1 / 182)`: the threshold is positive
but astronomically small. As in `ConstantOverheadCSS`, that the noiseless circuit measures the
stabilizers (a valid order of the gates) is not formalized; it does not affect the error
propagation.
-/

open Finset Matrix ConstantOverheadCircuit ConstantOverheadCSS

namespace ClusterGrowth

section Decoder

variable {Con Obs ι : Type*} [Fintype Con] [DecidableEq Con] [Fintype Obs] [Fintype ι]
  [DecidableEq ι]

/-- A decoder that returns an output of the cluster decoder for the syndrome of every error. -/
def IsClusterDecoder (P : DistProblem Con Obs ι) (dec : Decoder P) : Prop :=
  ∀ f : ι → F2, IsOutput P.H (P.H *ᵥ f) (dec.decode (P.H *ᵥ f))

omit [DecidableEq ι] in
theorem exists_isClusterDecoder (P : DistProblem Con Obs ι) :
    ∃ dec : Decoder P, IsClusterDecoder P dec := by
  classical
  refine ⟨⟨fun σ => if h : ∃ f, P.H *ᵥ f = σ then
    (exists_isOutput (H := P.H) h.choose_spec).choose else 0⟩, fun f => ?_⟩
  have h : ∃ g, P.H *ᵥ g = P.H *ᵥ f := ⟨f, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_isOutput h.choose_spec).choose_spec

end Decoder

section Engine

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C]
  {S T : ℕ} {Loc X : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype X]

/-- **Cluster decoding of a circuit with bounded spreading.** As
`ConstantOverheadCSS.prob_logicalFail_of_spread_le`, for the cluster decoder of the spacetime
problem: if the bits are hit at rate `spRate K m p ≤ q ^ (12 max c 2 + 1)` and
`r = 2 e Δ q < 1` with `Δ = max c 2 (r + 2)`, the circuit fails with probability at most
`|Bit| / (e Δ) · r ^ k / (1 - r)` for every `k ≥ 1` with `(Δ + 1) ^ k < d`. -/
theorem prob_logicalFail_of_spread_le_cluster (P : DistProblem C O Q) (τ : C → Q → Fin S)
    {dec : Decoder (spacetime P T)} (hdec : IsClusterDecoder (spacetime P T) dec) {r c d k : ℕ}
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd : P.DistGE d) {w : Finset Loc → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p) {κ : Finset Loc → X → ℝ} (hκ0 : ∀ ω x, 0 ≤ κ ω x)
    (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (vec : Finset Loc → X → ExtLoc Q C S T → F2)
    (sp : Loc → Finset (Bit Q C T))
    (hsp : ∀ ω x, F2.support (bitVec P.H τ (vec ω x)) ⊆ ω.biUnion sp) {m K : ℕ}
    (hm0 : 0 < m) (hm : ∀ l, #(sp l) ≤ m) (hK : ∀ b, #(univ.filter fun l => b ∈ sp l) ≤ K)
    (hp0 : 0 ≤ p) (hp1 : (K : ℝ) * p ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : spRate K m p ≤ q ^ (12 * max c 2 + 1))
    (hr : 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q < 1) (hk : 1 ≤ k)
    (hkd : (max c 2 * (r + 2) + 1) ^ k < d) :
    ∑ ω, ∑ x, (if P.L *ᵥ readout (vec ω x) +
        stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0 then w ω * κ ω x else 0) ≤
      (Fintype.card (Bit Q C T) : ℝ) / (Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) ^ k /
          (1 - 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) := by
  classical
  set E : Finset Loc → X → Finset (Bit Q C T) := fun ω x => F2.support (bitVec P.H τ (vec ω x))
  let Bad : Finset (Bit Q C T) → Prop := fun Φ => (spacetime P T).L *ᵥ
    (F2.indicator Φ + dec.decode ((spacetime P T).H *ᵥ F2.indicator Φ)) ≠ 0
  have hevent : ∀ ω x, (P.L *ᵥ readout (vec ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0) ↔ Bad (E ω x) := by
    intro ω x
    simp only [Bad, E, F2.indicator_support, spacetime]
    rw [readout_eq P.H τ, ← stL_mulVec (C := C), physDet_eq, mulVec_add]
  have hsum : (∑ ω, ∑ x, (if P.L *ᵥ readout (vec ω x) +
      stL P.L T *ᵥ dec.decode (physDet P.H τ (vec ω x)) ≠ 0 then w ω * κ ω x else 0)) =
      ∑ Φ with Bad Φ, inducedWeight w κ E Φ := by
    rw [sum_inducedWeight_filter]
    exact sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr (hevent ω x) rfl rfl
  have hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => spRate K m p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 sp hsp hm0 hm
      (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK b) hp0)
      (spRate_nonneg K m hp0) (spRate_le_one K m hp0 hp1) (spRate_pow K hm0 hp0).ge
  set Sk : Submodule F2 (Bit Q C T → F2) := LinearMap.ker (stL P.L T).mulVecLin with hSk
  have hmono : eventProb (inducedWeight w κ E) Bad ≤
      eventProb (inducedWeight w κ E) (Fails (stH P.H T) Sk) := by
    refine eventProb_mono hLS.nonneg fun Φ hΦ => ⟨F2.indicator Φ,
      dec.decode (stH P.H T *ᵥ F2.indicator Φ), fun f hf => ?_, hdec _, fun hmem => hΦ ?_⟩
    · by_contra h
      exact hf (by simp [F2.indicator_apply, h])
    · rw [hSk, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      exact hmem
  have hd' : ∀ y, stH P.H T *ᵥ y = 0 → #(univ.filter (y · ≠ 0)) < d → y ∈ Sk := by
    intro y hy hlt
    by_contra hS
    have h1 := distGE_spacetime hd T y ⟨hy, fun h0 => hS (by
      rw [hSk, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact h0)⟩
    exact absurd h1 (not_le.2 hlt)
  have hwcol : ∀ b, #(FlipDecoder.nbr (stH P.H T) b) ≤ max c 2 := fun b =>
    hammingNorm_stH_col_le hcol T b
  have hΔ := card_neighbor_le (H := stH P.H T) hwcol fun x => hammingNorm_stH_row_le hrow T x
  have hΔ1 : 1 ≤ max c 2 * (r + 2) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := le_max_right c 2; omega) (by omega))
  rw [hsum, sum_filter_eq_eventProb]
  exact hmono.trans (prob_fail_le hd' hwcol hΔ hΔ1 hLS (spRate_nonneg K m hp0) hq0 hq1 hpq hr hk
    hkd)

end Engine

section CSS

variable {Q Cp Cb : Type*} [Fintype Q] [DecidableEq Q] {S T : ℕ}

/-- **The bit sector of a CSS block under circuit noise, with hooks, decoded by clusters.** -/
theorem prob_bitFail_le_cluster [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb]
    {Ob : Type*} [Fintype Ob] (Hp : Matrix Cp Q F2) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S)
    {decB : Decoder (spacetime Pb T)} (hdec : IsClusterDecoder (spacetime Pb T) decB)
    {r c d k : ℕ}
    (hrowp : ∀ j, hammingNorm (Hp.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Hp.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hd : Pb.DistGE d) {w : Finset (CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc Q Cp Cb S T) → (CSSLoc Q Cp Cb S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : spRate (secK r c S) (secM r c) p ≤ q ^ (12 * max c 2 + 1))
    (hr : 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q < 1) (hk : 1 ≤ k)
    (hkd : (max c 2 * (r + 2) + 1) ^ k < d) :
    ∑ ω, ∑ e, (if BitFail Hp τp Pb τb decB (realize ω e) then w ω * κ ω e else 0) ≤
      (Fintype.card (Bit Q Cb T) : ℝ) / (Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) ^ k /
          (1 - 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) := by
  classical
  exact prob_logicalFail_of_spread_le_cluster Pb τb hdec hrowb hcolb hd hw hκ0 hκ1
    (fun ω e => bitSecVec Hp τp Pb.H τb (realize ω e)) (bitSpread Hp τp Pb.H τb)
    (fun ω e => (support_bit_subset Hp τp Pb.H τb _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos r c) (card_bitSpread_le hrowp hcolb τp τb)
    (card_filter_bitSpread_le hrowp hcolp hrowb hcolb τp τb) hp0 hp1 hq0 hq1 hpq hr hk hkd

/-- **The phase sector of a CSS block under circuit noise, with hooks, decoded by clusters.** -/
theorem prob_phaseFail_le_cluster [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb]
    {Op : Type*} [Fintype Op] (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Hb : Matrix Cb Q F2) (τb : Cb → Q → Fin S)
    {decP : Decoder (spacetime Pp T)} (hdec : IsClusterDecoder (spacetime Pp T) decP)
    {r c d k : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Hb.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Hb.col q) ≤ c)
    (hd : Pp.DistGE d) {w : Finset (CSSLoc Q Cp Cb S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc Q Cp Cb S T) → (CSSLoc Q Cp Cb S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK r c S : ℝ) * p ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : spRate (secK r c S) (secM r c) p ≤ q ^ (12 * max c 2 + 1))
    (hr : 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q < 1) (hk : 1 ≤ k)
    (hkd : (max c 2 * (r + 2) + 1) ^ k < d) :
    ∑ ω, ∑ e, (if PhaseFail Pp τp Hb τb decP (realize ω e) then w ω * κ ω e else 0) ≤
      (Fintype.card (Bit Q Cp T) : ℝ) / (Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) ^ k /
          (1 - 2 * Real.exp 1 * ((max c 2 * (r + 2) : ℕ) : ℝ) * q) := by
  classical
  exact prob_logicalFail_of_spread_le_cluster Pp τp hdec hrowp hcolp hd hw hκ0 hκ1
    (fun ω e => phaseVec Pp.H τp Hb τb (realize ω e)) (phaseSpread Pp.H τp Hb τb)
    (fun ω e => (support_phase_subset Pp.H τp Hb τb _).trans
      (biUnion_subset_biUnion_of_subset_left _ (filter_realize_subset ω e)))
    (secM_pos r c) (card_phaseSpread_le hcolp hrowb τp τb)
    (card_filter_phaseSpread_le hrowp hcolp hrowb hcolb τp τb) hp0 hp1 hq0 hq1 hpq hr hk hkd

end CSS

/-! ### Hypergraph products of Gallager codes -/

section Gallager

open ConstantOverhead.GallagerHGP

set_option synthInstance.maxSize 1024 in
/-- **A positive-rate quantum LDPC family decoded by clusters under circuit noise: bit flips.** For
the block `m` of `ConstantOverheadGallager` (hypergraph product of a Gallager code, rate at least
`1/5`, `X`-distance at least `m + 2`), `T` rounds of the extraction circuits of both check types
with any schedules, arbitrary Pauli faults on a local stochastic fault path, hooks included, decoded
from the `Z`-type detectors by a cluster decoder: the bit-flip logical error has probability at most
`|Bit| / (e Δ) · r ^ k / (1 - r)` with `Δ = 168`, for every `k ≥ 1` with `169 ^ k < m + 2`. -/
theorem gallager_bitFail_le_cluster (m : ℕ) {S T : ℕ}
    (τp : Fin (M m) × (Fin (bLen m) × Fin 8) → Qubit m → Fin S)
    (τb : (Fin (bLen m) × Fin 8) × Fin (M m) → Qubit m → Fin S)
    {decB : Decoder (spacetime ((code m).xDistProblem (hgpHZ (H m) (H m))) T)}
    (hdec : IsClusterDecoder _ decB) {k : ℕ}
    {w : Finset (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
      ((Fin (bLen m) × Fin 8) × Fin (M m)) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
      ((Fin (bLen m) × Fin 8) × Fin (M m)) S T) →
      (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
        ((Fin (bLen m) × Fin 8) × Fin (M m)) S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK 12 12 S : ℝ) * p ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : spRate (secK 12 12 S) (secM 12 12) p ≤ q ^ 145)
    (hr : 2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q < 1) (hk : 1 ≤ k) (hkd : 169 ^ k < m + 2) :
    ∑ ω, ∑ e, (if BitFail (hgpHX (H m) (H m)) τp ((code m).xDistProblem (hgpHZ (H m) (H m))) τb
        decB (realize ω e) then w ω * κ ω e else 0) ≤
      (Fintype.card (Bit (Qubit m) ((Fin (bLen m) × Fin 8) × Fin (M m)) T) : ℝ) /
          (Real.exp 1 * ((168 : ℕ) : ℝ)) * (2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) ^ k /
        (1 - 2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) :=
  prob_bitFail_le_cluster (r := 12) (c := 12) (d := m + 2) _ τp _ τb hdec
    (fun j => (H_spec m).2.2.2.1 j.1 j.2) (fun v => (H_spec m).2.2.2.2.1 v)
    (fun j => (H_spec m).2.1 j.1 j.2) (fun v => (H_spec m).2.2.1 v)
    (((code m).distGE_xDistProblem_iff rfl (m + 2)).mpr (H_spec m).2.2.2.2.2.2.1)
    hw hκ0 hκ1 hp0 hp1 hq0 hq1 hpq hr hk hkd

set_option synthInstance.maxSize 1024 in
/-- **The same for phase flips**, decoded from the `X`-type detectors. -/
theorem gallager_phaseFail_le_cluster (m : ℕ) {S T : ℕ}
    (τp : Fin (M m) × (Fin (bLen m) × Fin 8) → Qubit m → Fin S)
    (τb : (Fin (bLen m) × Fin 8) × Fin (M m) → Qubit m → Fin S)
    {decP : Decoder (spacetime ((code m).zDistProblem (hgpHX (H m) (H m))) T)}
    (hdec : IsClusterDecoder _ decP) {k : ℕ}
    {w : Finset (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
      ((Fin (bLen m) × Fin 8) × Fin (M m)) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
      ((Fin (bLen m) × Fin 8) × Fin (M m)) S T) →
      (CSSLoc (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8))
        ((Fin (bLen m) × Fin 8) × Fin (M m)) S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : (secK 12 12 S : ℝ) * p ≤ 1) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : spRate (secK 12 12 S) (secM 12 12) p ≤ q ^ 145)
    (hr : 2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q < 1) (hk : 1 ≤ k) (hkd : 169 ^ k < m + 2) :
    ∑ ω, ∑ e, (if PhaseFail ((code m).zDistProblem (hgpHX (H m) (H m))) τp (hgpHZ (H m) (H m)) τb
        decP (realize ω e) then w ω * κ ω e else 0) ≤
      (Fintype.card (Bit (Qubit m) (Fin (M m) × (Fin (bLen m) × Fin 8)) T) : ℝ) /
          (Real.exp 1 * ((168 : ℕ) : ℝ)) * (2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) ^ k /
        (1 - 2 * Real.exp 1 * ((168 : ℕ) : ℝ) * q) :=
  prob_phaseFail_le_cluster (r := 12) (c := 12) (d := m + 2) _ τp _ τb hdec
    (fun j => (H_spec m).2.2.2.1 j.1 j.2) (fun v => (H_spec m).2.2.2.2.1 v)
    (fun j => (H_spec m).2.1 j.1 j.2) (fun v => (H_spec m).2.2.1 v)
    (((code m).distGE_zDistProblem_iff rfl (m + 2)).mpr (H_spec m).2.2.2.2.2.2.2)
    hw hκ0 hκ1 hp0 hp1 hq0 hq1 hpq hr hk hkd

end Gallager

end ClusterGrowth
