/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadChainRun
import FTQCLean.FT.ConstantOverheadMemoryStages

/-!
# Teleported gates on quantum expander codes

This file instantiates the teleported-gate stage of `FT/ConstantOverheadGate.lean` and the chain
of `FT/ConstantOverheadGateChain.lean` for the quantum expander codes `hgp H₁ H₂` (Gottesman,
`arXiv:1310.2984v3`, Sections 5 to 7; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, §4 and
the proof of Theorem 1), and uses the chain in place of the exactness hypothesis on the gate
stages of `CSSCode.hgp_composed_tv_le_of_memory` (links 6 and 8 of the chain in
`docs/coverage/constant_overhead.md`).

## Main statements

* `CSSCode.hgp_gate_memory_stages_both`: both sectors of `hgp H₁ H₂` (the `Z`-error sector of
  `CSSCode.isSSFSector_hgpZ` and the `X`-error sector of `CSSCode.isSSFSector_hgpX`): a gate stage
  followed by `N` memory stages, combined by one union bound.
* `CSSCode.hgp_gateChain_tv_le`: the run of a chain of memory and gate stages on one block of
  `hgp H₁ H₂`, followed by a transversal readout (`CircuitMemory.GateChain.outcome`): the law of
  its logical outcome is within total variation
  `P(initial failure) + ∑_{k < N} (T ε + [k ∈ gate] (δ k + ε)) + ε` of the law of the ideal
  logical outcome, for spacetime bits with a local stochastic law on any probability space.
* `CSSCode.hgp_composed_tv_le_of_gates`: the same under local stochastic circuit noise on the
  bit-flip extraction circuit (the noise model of `CSSCode.hgp_composed_tv_le_of_memory`), with
  the ancilla errors given by any conditional law given the circuit faults, from a perfect block.
  The gate stages need no exactness hypothesis: what remains is `AncillaQuality` for the
  supplied ancilla pairs, modulo subspaces `Sp k` that match the corrections (`IsPairStab`), and
  the law of the final readout flips.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks; one sector
per circuit):** the constants are those of BE-17 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex` (threshold depending on the cluster radius `d`,
failure not decaying with the block length). Every ancilla pair is assumed to satisfy
`CircuitMemory.AncillaQuality` at rate `memResRate D k` with a given failure probability `δ k`:
its residual is supported, up to an element of a subspace `Sp k` of the errors of the two blocks,
in a random region of the two blocks that is local stochastic jointly with all other errors; its
preparation (link 7) is not formalized. The subspace `Sp k` is assumed to match the correction
of the gate (`CircuitMemory.IsPairStab`; Gottesman `1310.2984v3`, Section 6, lines 441–449), which
holds for the encoded Bell pair (`CircuitMemory.isPairStab_graphStab`) and, in one sector, only
for gates whose correction in that sector depends on that sector's outcomes (the one-sector
restriction of `FT/ConstantOverheadGate.lean`). The runs of `hgp_gateChain_tv_le` and
`hgp_composed_tv_le_of_gates` act on one sector (the `Z`-errors), the readout flips of a gate are
the readout bits of its stage, the flips of the final readout are a random set whose law is a
hypothesis, the ideal gate and final outcome strings are data assumed to have zero syndrome, and
the comparison with the ideal outcome is a coupling (the scope restriction of
`FT/ConstantOverheadChainRun.lean`: frame level, initial block, one sector).
-/

open Finset Matrix

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

open Classical in
/-- **A teleported gate followed by `N` memory stages, in both sectors of a quantum expander
code** (Gottesman `1310.2984v3`, Sections 5 to 7; FGL `1808.03821`, §4, Theorem 2 and the proof
of Theorem 1; LTZ `1504.00822`, Theorem 1 for both error types). Under the expansion hypotheses
for both orderings of the factors and `1 ≤ d ≤ min(m₁, m₂) + 1`, `d ≤ min(m₂', m₁') + 1`, let
`gZ` (the `Z`-errors) and `gX` (the `X`-errors) be the two sectors of one teleported gate, with
data, ancilla and readout regions local stochastic at the residual rates `memResRate` of their
sectors, ideal outcomes of zero syndrome and ancilla pairs taken modulo subspaces `SpZ`, `SpX`
that match the corrections (`IsPairStab`), and let the memory stages after the gate have
spacetime bits of rate `0 ≤ r` below the bit rates of both sectors (no independence between
sectors, stages or blocks assumed). Then the probability that, in either sector, the gate fails
or the residual after the `N` memory stages is not supported in the last region is at most the
sum over the sectors of the data failure probability, the ancilla failure probability (modulo
`SpZ`, `SpX`) and `(N T + 1) n / (e D) · (1/2)^d / (1 - 1/2)`; both last regions are local
stochastic at the residual rates.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks):** see the
module docstring. -/
theorem hgp_gate_memory_stages_both {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ Δ₁' Δ₂' m₁' m₂' : ℕ} {δ₁ δ₂ δ₁' δ₂' : ℝ}
    (hZ : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (hX : IsLTZExpanding H₂ H₁ Δ₂' Δ₁' m₂' m₁' δ₂' δ₁') {d : ℕ} (hd1 : 1 ≤ d)
    (hdZ : d ≤ min m₁ m₂ + 1) (hdX : d ≤ min m₂' m₁' + 1) {T : ℕ}
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (gZ gX : GateStage Ω ((n₁ × n₂) ⊕ (r₁ × r₂)))
    {corrZ corrX : ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) → (n₁ × n₂) ⊕ (r₁ × r₂) → F2}
    {SpZ SpX : Submodule F2
      (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂)) → F2)}
    (hSpZ : IsPairStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z SpZ corrZ)
    (hSpX : IsPairStab (hgpHZ H₁ H₂) (CSSCode.hgp H₁ H₂).C_X SpX corrX)
    (hmZ : ∀ ω q, gZ.readFlip ω q ≠ 0 → q ∈ gZ.readReg ω)
    (hmX : ∀ ω q, gX.readFlip ω q ≠ 0 → q ∈ gX.readReg ω)
    (hiZ : ∀ ω, hgpHX H₁ H₂ *ᵥ gZ.ideal ω = 0) (hiX : ∀ ω, hgpHZ H₁ H₂ *ᵥ gX.ideal ω = 0)
    (hPZ : IsLocalStochasticSet w gZ.dataReg
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)))
    (hJZ : IsLocalStochasticSet w gZ.ancReg
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)))
    (hFZ : IsLocalStochasticSet w gZ.readReg
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)))
    (hPX : IsLocalStochasticSet w gX.dataReg
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')))
    (hJX : IsLocalStochasticSet w gX.ancReg
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')))
    (hFX : IsLocalStochasticSet w gX.readReg
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')))
    (ΦZ : Ω → ℕ → Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T))
    (ΦX : Ω → ℕ → Finset (Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (n₁ × r₂) T)) {r : ℝ}
    (hΦZ : ∀ k, IsLocalStochasticSet w (fun ω ↦ ΦZ ω k) r)
    (hΦX : ∀ k, IsLocalStochasticSet w (fun ω ↦ ΦX ω k) r) (hr0 : 0 ≤ r)
    (hrZ : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂' : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (Δ₁' + Δ₂')))
    (hrX : r ≤ memBitRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁ : ℕ)) ^ d⌉₊
      (max (max Δ₂' Δ₁') (Δ₂ + Δ₁))) (N : ℕ) :
    ∑ ω with ((gZ.Fails (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z SpZ corrZ ω ∨
          ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z
            (memStageResidual (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (ΦZ ω)
              (gZ.output (hgpHX H₁ H₂) (hgpFlips H₁ H₂) corrZ ω) N)
            (memStageRegion (gZ.ancReg₂ ω) (hgpHX H₁ H₂)
              (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (ΦZ ω) N)) ∨
        (gX.Fails (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (CSSCode.hgp H₁ H₂).C_X SpX corrX ω ∨
          ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X
            (memStageResidual (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) (ΦX ω)
              (gX.output (hgpHZ H₁ H₂) (hgpFlipsX H₁ H₂) corrX ω) N)
            (memStageRegion (gX.ancReg₂ ω) (hgpHZ H₁ H₂)
              (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d (ΦX ω) N))), w ω ≤
      (∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z (gZ.data ω) (gZ.dataReg ω), w ω +
        ∑ ω with gZ.AncFails SpZ ω, w ω +
        (N * T + 1) * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') d) +
      (∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_X (gX.data ω) (gX.dataReg ω), w ω +
        ∑ ω with gX.AncFails SpX ω, w ω +
        (N * T + 1) * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) d) ∧
    IsLocalStochasticSet w (fun ω ↦ memStageRegion (gZ.ancReg₂ ω) (hgpHX H₁ H₂)
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d (ΦZ ω) N)
      (memResRate (hgpDeg Δ₁ Δ₂ Δ₁' Δ₂') (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) ∧
    IsLocalStochasticSet w (fun ω ↦ memStageRegion (gX.ancReg₂ ω) (hgpHZ H₁ H₂)
        (checkGraph (hgpHZ H₁ H₂) (hgpHX H₁ H₂)) d (ΦX ω) N)
      (memResRate (hgpDeg Δ₂' Δ₁' Δ₂ Δ₁) (1 + (Δ₂' + Δ₁') * max Δ₂' Δ₁')) := by
  obtain ⟨hZ1, hZ2⟩ := (isSSFSector_hgpZ hZ (fun i ↦ (hX.row_weight₂ i).le)
    (fun j ↦ (hX.col_weight₁ j).le) hX.pos₂).gate_memory_stages hd1 hdZ hw0 hw1 gZ hSpZ hmZ hiZ
    hPZ hJZ hFZ ΦZ hΦZ hr0 hrZ N
  obtain ⟨hX1, hX2⟩ := (isSSFSector_hgpX hX (fun j ↦ (hZ.col_weight₁ j).le)
    (fun i ↦ (hZ.row_weight₂ i).le) hZ.pos₂).gate_memory_stages hd1 hdX hw0 hw1 gX hSpX hmX hiX
    hPX hJX hFX ΦX hΦX hr0 hrX N
  exact ⟨sum_filter_or_le hw0 hZ1 hX1, hZ2, hX2⟩

open Classical in
/-- **A chain of memory and teleported-gate stages on a quantum expander code with a final
readout, in total variation** (Gottesman `1310.2984v3`, Main Theorem 1, lines 139–154, Sections
5 to 7; FGL `1808.03821`, §4, Theorem 2 and the proof of Theorem 1). Let `hgp H₁ H₂` be a quantum
expander code (`IsLTZExpanding`, rows of `H₁` of weight at most `w₁ ≥ 1`, columns of `H₂` of
weight at most `w₂`), `1 ≤ d ≤ min(m₁, m₂) + 1`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂` and
`k₀ = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`. Let `γ` be a chain of stages of `T` rounds of extraction and
small-set-flip on the `Z`-errors of one block, on a probability space `(Ω, w)`, every stage in
`γ.gate` followed by a teleported gate, with

* spacetime bits local stochastic of rate `0 ≤ r ≤ memBitRate D k₀ V V'` at every stage;
* an initial region local stochastic at rate `memResRate D k₀`;
* ideal gate outcomes of zero syndrome;
* every ancilla pair satisfying `AncillaQuality` modulo a subspace `Sp k` that matches the
  correction of its gate (`IsPairStab`), at rate `memResRate D k₀` with failure probability
  `δ k`;

and let the block be read out transversally after `N` stages (`ρ`: an ideal final string of
zero syndrome, readout flips in a region local stochastic at rate `memResRate D k₀`, a logical
readout vanishing on `C_Z`). Then the law of the logical outcome of the run
(`GateChain.outcome`) is within total variation
`P(initial failure) + ∑_{k < N} (T ε + [k ∈ gate] (δ k + ε)) + ε` of the law of the logical
readout of the ideal final string, `ε = n / (e D) · (1/2)^d / (1 - 1/2)`.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks; one sector
per circuit):** see the module docstring. -/
theorem hgp_gateChain_tv_le {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {T : ℕ} {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (γ : GateChain Ω ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) {r : ℝ}
    (hΦ : ∀ k, IsLocalStochasticSet w (fun ω ↦ γ.bits ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (w₁ + w₂)))
    (hinit : IsLocalStochasticSet w γ.initReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)))
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2
      (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂)) → F2)}
    (hSp : ∀ k ∈ γ.gate, IsPairStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ k ∈ γ.gate, AncillaQuality w (Sp k) (γ.anc k) (γ.ancReg k)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) (δ k))
    {K : Type*} [Fintype K] [DecidableEq K]
    (ρ : GateChain.Readout Ω ((n₁ × n₂) ⊕ (r₁ × r₂)) K)
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, ρ.logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ ρ.final ω = 0) (hm : ∀ ω q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω)
    (hflip : IsLocalStochasticSet w ρ.flipReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))) (N : ℕ) :
    tvDist (fun x ↦ ∑ ω with γ.outcome (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
          (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d ρ N ω = x, w ω)
        (fun x ↦ ∑ ω with ρ.logical (ρ.final ω) = x, w ω) ≤
      ∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
            (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
          if k ∈ γ.gate then
            δ k + memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
          else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d :=
  (isSSFSector_hgpZ hL hw₁ hw₂ hw₁0).gateChain_outcome_tv_le hd1 hdm hw0 hw1 γ hΦ hr0 hr hinit
    hideal hSp δ hanc ρ hℓ hfin hm hflip N

/-! ## Under circuit noise -/

section Circuit

variable {Ξ : Type*} [Fintype Ξ]

/-- A random set read off the first coordinate of `α × Ξ`, under a law `Wm a · ν a ξ` (a law of
`a` followed by a conditional law of `ξ`), has the local stochastic law of the random set under
`Wm`. -/
theorem _root_.SmallSetFlip.IsLocalStochasticSet.kernel {α β : Type*} [Fintype α]
    [DecidableEq β] {Wm : α → ℝ} {ν : α → Ξ → ℝ} (hν1 : ∀ a, ∑ ξ, ν a ξ = 1)
    {X : α → Finset β} {p : ℝ} (hX : IsLocalStochasticSet Wm X p) :
    IsLocalStochasticSet (fun ω : α × Ξ ↦ Wm ω.1 * ν ω.1 ω.2) (fun ω ↦ X ω.1) p := by
  intro A
  have h : ∑ ω : α × Ξ with A ⊆ X ω.1, Wm ω.1 * ν ω.1 ω.2 = ∑ a with A ⊆ X a, Wm a := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · dsimp only
      rw [← mul_sum, hν1, mul_one]
    · simp
  rw [h]
  exact hX A

/-- The chain of `γ` run on the stages of a bit pattern `E` on `N` stages, from a perfect block:
the bits of stage `k` are `stageBitsAt E k`, the initial residual is `0` and the initial region
empty; the other data of `γ` are kept. -/
noncomputable def _root_.CircuitMemory.GateChain.onStages {Q C : Type*} [Fintype Q] [Fintype C]
    [DecidableEq Q] [DecidableEq C]
    {N T : ℕ} (γ : GateChain (Finset (Σ _ : Fin N, Bit Q C T) × Ξ) Q C T) :
    GateChain (Finset (Σ _ : Fin N, Bit Q C T) × Ξ) Q C T :=
  { γ with
    bits := fun ω k ↦ stageBitsAt ω.1 k
    init := fun _ ↦ 0
    initReg := fun _ ↦ ∅ }

open Classical in
/-- **Composition with small-set-flip memory and teleported gates, under circuit noise**
(Gottesman `1310.2984v3`, Sections 5 to 7; FGL `1808.03821`, §4, Theorem 2 and the proof of
Theorem 1; HNP `2508.08246v2`, Proposition 4.9). The setting of
`CSSCode.hgp_composed_tv_le_of_memory`: a quantum expander code `hgp H₁ H₂` (`IsLTZExpanding`,
rows of `H₁` of weight at most `w₁ ≥ 1`, columns of `H₂` of weight at most `w₂`),
`1 ≤ d ≤ min(m₁, m₂) + 1`, `D = hgpDeg Δ₁ Δ₂ w₁ w₂`, every one of `N` stages running `T` rounds
of the bit-flip extraction circuit of the `X`-checks (schedule `τ` of depth `L`) under local
stochastic circuit faults of rate `p` with adversarial faulty operations, and
`0 ≤ r ≤ memBitRate` with `extK (w₁ + w₂) L · p ≤ r ^ (max(Δ₁, Δ₂) + 1)`. The ancilla errors are
random variables of `(E, ξ)`, where `E` is the bit pattern of the stages and `ξ` has any
conditional law `ν E` given `E`. Every stage starts from the output of the previous one, the
first from a perfect block (`init = 0`, `initReg = ∅`), and every stage in `γ.gate` is followed
by a teleported gate whose readout flips are the readout bits of the stage. If

* every ancilla pair of a gate stage `k` satisfies `AncillaQuality` modulo a subspace `Sp k` that
  matches the correction of its gate (`IsPairStab`), at rate `memResRate D k₀` with failure
  probability `δ k` (the supplied ancilla blocks, link 7), and
* the block is read out transversally after the `N` stages (`ρ`: an ideal final string of zero
  syndrome, readout flips in a random region local stochastic at rate `memResRate D k₀` on the
  joint law, a logical readout vanishing on `C_Z`),

then the law of the logical outcome of the run (`GateChain.outcome`) is within total variation
`∑_{k < N} (T ε + [k ∈ gate] (δ k + ε)) + ε` of the law of the logical readout of the ideal
final string, `ε = n / (e D) · (1/2)^d / (1 - 1/2)`. In contrast with
`hgp_composed_tv_le_of_memory`, the gate stages need no exactness hypothesis for an arbitrary
bad family, the residual is handed from every stage to the next, and no hypothesis relates an
output law to the chain: the outcome is a function of the sample.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks; one sector
per circuit):** see the module docstring. -/
theorem hgp_composed_tv_le_of_gates {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂) {w₁ w₂ : ℕ}
    (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁) {d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d ≤ min m₁ m₂ + 1) {L T N : ℕ} (τ : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin L)
    {w : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) →
      ((Σ _ : Fin N, ExtLoc ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) L T) → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ⌈(d : ℝ) * d * (Real.exp 1 * (hgpDeg Δ₁ Δ₂ w₁ w₂ : ℕ)) ^ d⌉₊
      (max (max Δ₁ Δ₂) (w₁ + w₂)))
    (hKp : (extK (w₁ + w₂) L : ℝ) * p ≤ r ^ (max Δ₁ Δ₂ + 1))
    {ν : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) → Ξ → ℝ}
    (hν0 : ∀ E ξ, 0 ≤ ν E ξ) (hν1 : ∀ E, ∑ ξ, ν E ξ = 1)
    (γ : GateChain (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T)
    (hideal : ∀ k ω, hgpHX H₁ H₂ *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2
      (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂)) → F2)}
    (hSp : ∀ k ∈ γ.gate, IsPairStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ k ∈ γ.gate, AncillaQuality
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2)
      (Sp k) (γ.anc k) (γ.ancReg k)
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) (δ k))
    {K : Type*} [Fintype K] [DecidableEq K]
    (ρ : GateChain.Readout (Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ)
      ((n₁ × n₂) ⊕ (r₁ × r₂)) K)
    (hℓ : ∀ s ∈ (CSSCode.hgp H₁ H₂).C_Z, ρ.logical s = 0)
    (hfin : ∀ ω, hgpHX H₁ H₂ *ᵥ ρ.final ω = 0) (hm : ∀ ω q, ρ.flip ω q ≠ 0 → q ∈ ρ.flipReg ω)
    (hflip : IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ρ.flipReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))) :
    tvDist (fun x ↦ ∑ ω with γ.onStages.outcome (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
          (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)) d ρ N ω = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2)
        (fun x ↦ ∑ ω with ρ.logical (ρ.final ω) = x,
          inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) ≤
      ∑ k ∈ range N, (T * memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)))
          (hgpDeg Δ₁ Δ₂ w₁ w₂) d +
        if k ∈ γ.gate then
          δ k + memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d := by
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  have hrX : (hgpHX H₁ H₂).RowWeightLe (w₁ + w₂) := rowWeightLe_hgpHX hw₁ hw₂
  have hD1 := one_le_hgpDeg (Δ₂ := Δ₂) (w₂ := w₂) hL.pos₁ hw₁0
  have hV := one_le_clusterBound hD1 hd1
  have hV' : 1 ≤ max (max Δ₁ Δ₂) (w₁ + w₂) := le_max_of_le_right (by omega)
  obtain ⟨-, -, -, -, -, -, -, hpb1, -⟩ :=
    memRates_spec (k := 1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) hD1 hV hV'
  have hLS : IsLocalStochastic (inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ)) fun _ => r :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (stageSpread (hgpHX H₁ H₂) τ)
      (stageBits_subset (hgpHX H₁ H₂) τ) (Nat.succ_pos (max Δ₁ Δ₂))
      (card_stageSpread_le hcX τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_stageTouch_le hrX τ b) hp0)
      hr0 (hr.trans hpb1) hKp
  set W : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ → ℝ :=
    fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 with hW
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω ↦ mul_nonneg (hLS.nonneg _) (hν0 _ _)
  have hW1 : ∑ ω, W ω = 1 := by
    rw [hW, Fintype.sum_prod_type]
    simp_rw [← mul_sum, hν1, mul_one]
    exact hLS.sum_eq_one
  have hΦ : ∀ k, IsLocalStochasticSet W (fun ω ↦ γ.onStages.bits ω k) r := fun k ↦
    (isLocalStochasticSet_stageBitsAt hLS hr0 k).kernel hν1
  have hinit : IsLocalStochasticSet W γ.onStages.initReg
      (memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) :=
    isLocalStochasticSet_empty hW1 (memResRate_pos hD1 _).le
  have h := hgp_gateChain_tv_le hL hw₁ hw₂ hw₁0 hd1 hdm hW0 hW1 γ.onStages hΦ hr0 hr hinit
    hideal hSp δ hanc ρ hℓ hfin hm hflip N
  have h0 : ∑ ω with ¬ IsSupportedMod (CSSCode.hgp H₁ H₂).C_Z (γ.onStages.init ω)
      (γ.onStages.initReg ω), W ω = 0 :=
    sum_filter_eq_zero_of_forall fun ω h ↦ h (isSupportedMod_zero _ _)
  rw [h0, zero_add] at h
  exact h

end Circuit

end CSSCode
