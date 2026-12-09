/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAncillaHGP
import FTQCLean.FT.Tower.Steane.UnencodeTower
import FTQCLean.FT.Tower.UnencodeBell

/-!
# The chain of teleported gates with ancillas from the Steane unencoding tower

This file connects the unencoding tower of the Steane gadgets (`FT/Tower/Steane/UnencodeTower.lean`,
link 7 of the chain in `docs/coverage/constant_overhead.md`) to the chain of memory and gate
stages (`FT/ConstantOverheadGateChain.lean`, link 6) and to the composition on quantum expander
codes under circuit noise (`FT/ConstantOverheadGateHGP.lean`, link 8): at every gate stage `k`
the ancilla pair is the output of a logical preparation circuit `X k`, prepared and unencoded at
level `n k` of the Steane tower (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–502 and
Figure `fig:FTprep`; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5). The ancilla
hypothesis `AncillaQuality` of the chain, and its pairing hypothesis `IsPairStab`, are discharged
by `Steane.steane_ancillaQuality_lev` and `CircuitMemory.isPairStab_graphStab` for the graph
subspace `graphStab H S (Lc k)` of the Pauli-frame correction `Lc k` of the gate.

## Main statements

* `CircuitMemory.AncillaQuality.of_eq_of_le`: `AncillaQuality` transported to equal random
  variables and raised to larger rates and failure bounds.
* `CircuitMemory.IsSSFSector.gateChain_fails_le_of_steaneTower`: the chain with ancillas from the
  Steane tower.
* `CSSCode.hgp_composed_tv_le_of_steaneTower`: the run on `hgp H₁ H₂` under circuit noise with
  ancillas from the Steane tower and a final transversal readout, in total variation.

## What remains a hypothesis

The certificates of the tower (fault tolerance of the Steane gadgets, the decoding gadget, the
record certificates) are discharged. The hypotheses left are: those of the chain itself (the
memory stages, `hideal` that the ideal outcomes have zero syndrome, the noise and rate
hypotheses) and of its final readout (`hfin` that the ideal final string has zero syndrome, the
law of the readout flips, a logical readout vanishing on the stabilizers); the circuit
hypotheses on each
preparation `X k` (well formed, every output qubit acted on and never measured) and its
hypothesis `h0` at level `0` (all four discharged for the encoded Bell pair of any CSS code, in
particular of `hgp H₁ H₂`, by the preparation `cssBell` of `FT/Tower/CSSBell.lean`); the
probabilistic hypotheses of the tower (faults admissible on their locations,
records of zero probability excluded, a local stochastic fault set of rate `p` with
`levelRatio 1 p ≤ 1/2` and `40 p ≤ memResRate D k₀`: the fault paths `Φ k`, faults `F k` and
records `s k` are arbitrary functions of the sample, and their law `hΦ` is a hypothesis, not
derived from the circuit noise of the extraction rounds); and three identifications, stated as
equations: the correction `γ.corr k` of the chain is the linear correction `Lc k`, the ancilla
residual `γ.anc k ω` is the `Z` sector of the residual of the tower at the fault path of `ω`, and
the ancilla region `γ.ancReg k ω` is the bad region of the unencoding gadget of the tower.

The statements here are general in the preparations `X k` and the corrections `Lc k`. Their
specialization to the encoded Bell pairs `cssBell (hgp H₁ H₂)`, with the circuit hypotheses,
`h0` and the three identifications discharged, is `CSSCode.hgp_composed_tv_le_of_cssBellTower`
(`FT/Tower/CSSBellTower.lean`).

**Scope restriction (general preparations; one sector; identifications):** for general `X k` the
circuit hypotheses, `h0` and the identifications above are hypotheses
(`docs/paper-gaps/gottesman_unencoding.tex`); the chain treats the `Z` sector only, with the
one-sector restriction recorded in `FT/ConstantOverheadGate.lean`. The preparation faults
of different gate stages are separate random sets `Φ k` on the common probability space, each
local stochastic of rate `p`, with no independence assumed.
-/

open Finset Matrix

namespace CircuitMemory

open SmallSetFlip FTQCLean.Tower FTQCLean.Tower.Steane

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
open Classical in
/-- **`AncillaQuality` for equal random variables, at larger rates and failure bounds.** -/
theorem AncillaQuality.of_eq_of_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {Sp : Submodule F2 (Q ⊕ Q → F2)} {A A' : Ω → Q ⊕ Q → F2} {J J' : Ω → Finset (Q ⊕ Q)}
    {b b' δ δ' : ℝ} (h : AncillaQuality w Sp A J b δ) (hA : ∀ ω, A' ω = A ω)
    (hJ : ∀ ω, J' ω = J ω) (hb : 0 ≤ b) (hbb : b ≤ b') (hδ : δ ≤ δ') :
    AncillaQuality w Sp A' J' b' δ' := by
  obtain rfl : A' = A := funext hA
  obtain rfl : J' = J := funext hJ
  exact ⟨h.region.mono_rate hb hbb, h.fail_le.trans hδ⟩

section Chain

variable {Q C : Type} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}
  {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)}
  {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

omit [DecidableEq C] in
open Classical in
/-- **Every gate stage receives an ancilla pair of `AncillaQuality` from the Steane tower**
(Gottesman `1310.2984v3`, Section 6, lines 441–502; FGL `1808.03821`, Lemma 5): at every gate
stage `k` the ancilla residual is the `Z` sector of the residual of the preparation `X k` at level
`n k` of the Steane tower, its region the bad region of the unencoding gadget, and the
preparation satisfies the hypotheses of `Steane.steane_ancillaQuality_lev` with `h0` for the
graph subspace of the correction `Lc k`; with `40 p ≤ b` the pair satisfies `AncillaQuality` at
rate `b` with failure probability `|X k| · p · levelRatio 1 p ^ (2 ^ n k - 1)`. -/
theorem GateChain.ancillaQuality_of_steaneTower {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (γ : GateChain Ω Q C T) (Lc : ℕ → (Q → F2) →ₗ[F2] (Q → F2))
    {Out : Type} (X : ℕ → OutCirc Out (Q ⊕ Q)) (n : ℕ → ℕ)
    (hX : ∀ k ∈ γ.gate, (X k).circ.frag.WellFormed)
    (hXout : ∀ k ∈ γ.gate, ∀ o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k ∈ γ.gate, ∀ o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (h0 : ∀ k ∈ γ.gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      zSector (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ graphStab H S (Lc k))
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (X k) (n k)).circ.frag.recLaw (s k ω) = 0 → w ω = 0)
    {p b : ℝ} (hp : 0 ≤ p) (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet w (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hb : 40 * p ≤ b)
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = zSector ((steaneUnenc.lev (X k) (n k)).residual
      (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω = (steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω)) :
    ∀ k ∈ γ.gate, AncillaQuality w (graphStab H S (Lc k)) (γ.anc k) (γ.ancReg k) b
      (Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1))) := by
  intro k hk
  have h := steane_ancillaQuality_lev (hX k hk) (hXout k hk) (hmeas k hk) (n k) zSector_local
    (h0 k hk) hw0 (hadm k hk) (hs0 k hk) hp (hΦ k hk) hc
  rw [card_steaneUnenc_loc] at h
  exact h.of_eq_of_le (hanc k hk) (hreg k hk) (by push_cast; linarith) (by push_cast; linarith)
    le_rfl

open Classical in
/-- **The chain of memory and teleported-gate stages with ancillas from the Steane tower**
(Gottesman `1310.2984v3`, Main Theorem 1 condition (iv), Sections 5 to 7, the ancillas of
Section 6, lines 441–502; FGL `1808.03821`, Lemma 5).
`CircuitMemory.IsSSFSector.gateChain_fails_le` with `Sp k = graphStab H S (Lc k)` for linear
corrections `Lc k` preserving `S`, its hypothesis `IsPairStab` discharged by
`isPairStab_graphStab`, and its ancilla hypothesis discharged by the Steane tower
(`GateChain.ancillaQuality_of_steaneTower`), for `40 p ≤ memResRate D k₀`: the probability that
the chain fails within `N` stages is at most the initial failure probability plus
`∑_{k < N} (T ε + [k ∈ gate] (|X k| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε))`.

**Scope restriction (general preparations; one sector; identifications):** see the module
docstring. -/
theorem IsSSFSector.gateChain_fails_le_of_steaneTower (hH : IsSSFSector H 𝓕 S G c W M Δ D V')
    {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {r : ℝ}
    (hΦb : ∀ k, IsLocalStochasticSet w (fun ω ↦ γ.bits ω k) r) (hr0 : 0 ≤ r)
    (hr : r ≤ memBitRate D (1 + M * Δ) ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ V')
    (hinit : IsLocalStochasticSet w γ.initReg (memResRate D (1 + M * Δ)))
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    (Lc : ℕ → (Q → F2) →ₗ[F2] (Q → F2)) (hL : ∀ k ∈ γ.gate, ∀ x ∈ S, Lc k x ∈ S)
    (hcorr : ∀ k ∈ γ.gate, γ.corr k = Lc k)
    {Out : Type} (X : ℕ → OutCirc Out (Q ⊕ Q)) (n : ℕ → ℕ)
    (hX : ∀ k ∈ γ.gate, (X k).circ.frag.WellFormed)
    (hXout : ∀ k ∈ γ.gate, ∀ o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k ∈ γ.gate, ∀ o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (h0 : ∀ k ∈ γ.gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      zSector (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ graphStab H S (Lc k))
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (X k) (n k)).circ.frag.recLaw (s k ω) = 0 → w ω = 0)
    {p : ℝ} (hp : 0 ≤ p) (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet w (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hb : 40 * p ≤ memResRate D (1 + M * Δ))
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = zSector ((steaneUnenc.lev (X k) (n k)).residual
      (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω = (steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω)) (N : ℕ) :
    ∑ ω with γ.Fails H 𝓕 G d S (fun k ↦ graphStab H S (Lc k)) N ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if k ∈ γ.gate then
            Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
              memPeierls (Fintype.card Q) D d
          else 0) ∧
    IsLocalStochasticSet w (γ.state H 𝓕 G d N).2 (memResRate D (1 + M * Δ)) :=
  hH.gateChain_fails_le hd1 hdW hw0 hw1 γ hΦb hr0 hr hinit hideal
    (fun k hk ↦ by rw [hcorr k hk]; exact isPairStab_graphStab (hL k hk)) _
    (γ.ancillaQuality_of_steaneTower hw0 Lc X n hX hXout hmeas h0 Φ F s hadm hs0 hp hΦ hc hb
      hanc hreg) N

end Chain

end CircuitMemory

namespace CSSCode

open CircuitMemory SmallSetFlip ConstantOverheadCircuit ComposableFT FTQCLean.Tower
  FTQCLean.Tower.Steane

variable {r₁ n₁ r₂ n₂ : Type} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- The `X` check matrix of a hypergraph product code vanishes on `C_X^⊥`, the hypothesis of
`OutCirc.h0_bellStab_of_zAt` for `hgp H₁ H₂`. -/
theorem hgpHX_mulVec_eq_zero_of_mem_dual (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ∀ z ∈ (CSSCode.hgp H₁ H₂).C_X.dual, hgpHX H₁ H₂ *ᵥ z = 0 :=
  ofCheck_mulVec_eq_zero _ _ _

variable {Ξ : Type*} [Fintype Ξ]

open Classical in
/-- **Composition with small-set-flip memory and teleported gates under circuit noise, with
ancillas from the Steane tower** (Gottesman `1310.2984v3`, Sections 5 to 7, the ancillas of
Section 6, lines 441–502; FGL `1808.03821`, Lemma 5 and the proof of Theorem 1).
`CSSCode.hgp_composed_tv_le_of_gates` on `hgp H₁ H₂` with `Sp k = graphStab (hgpHX H₁ H₂) C_Z
(Lc k)` for linear corrections `Lc k` preserving `C_Z` (`Lc k = id` for the encoded Bell pair),
its pairing hypothesis discharged by `isPairStab_graphStab`, and its ancilla hypothesis by the
Steane tower (`GateChain.ancillaQuality_of_steaneTower`) on the joint law of the memory faults
and the extra variable, for `40 p ≤ memResRate D k₀`. The law of the logical outcome of the run
from a perfect block, read out transversally after `N` stages, is within total variation
`∑_{k < N} (T ε + [k ∈ gate] (|X k| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε)) + ε` of the law of
the logical readout of the ideal final string.

This is the general statement, for arbitrary preparations `X k` and corrections `Lc k`, from
which `CSSCode.hgp_composed_tv_le_of_cssBellTower` (`FT/Tower/CSSBellTower.lean`) is derived for
the encoded Bell pairs `cssBell (hgp H₁ H₂)`, with the circuit hypotheses, `h0` (through
`OutCirc.h0_bellStab_of_zAt` and `hgpHX_mulVec_eq_zero_of_mem_dual`) and the identifications
discharged.

**Scope restriction (general preparations; one sector; identifications):** see the module
docstring. -/
theorem hgp_composed_tv_le_of_steaneTower {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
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
    (Lc : ℕ → ((n₁ × n₂) ⊕ (r₁ × r₂) → F2) →ₗ[F2] ((n₁ × n₂) ⊕ (r₁ × r₂) → F2))
    (hLc : ∀ k ∈ γ.gate, ∀ x ∈ (CSSCode.hgp H₁ H₂).C_Z, Lc k x ∈ (CSSCode.hgp H₁ H₂).C_Z)
    (hcorr : ∀ k ∈ γ.gate, γ.corr k = Lc k)
    {Out : Type} (X : ℕ → OutCirc Out (((n₁ × n₂) ⊕ (r₁ × r₂)) ⊕ ((n₁ × n₂) ⊕ (r₁ × r₂))))
    (n : ℕ → ℕ) (hX : ∀ k ∈ γ.gate, (X k).circ.frag.WellFormed)
    (hXout : ∀ k ∈ γ.gate, ∀ o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k ∈ γ.gate, ∀ o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (h0 : ∀ k ∈ γ.gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      zSector (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈
        graphStab (hgpHX H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z (Lc k))
    (Φ : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (X k) (n k)).circ.Loc → Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ →
      (steaneUnenc.lev (X k) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.recLaw (s k ω) = 0 →
      inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 = 0)
    (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet
      (fun ω ↦ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2) (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2)
    (hb : 40 * p ≤ memResRate (hgpDeg Δ₁ Δ₂ w₁ w₂) (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂))
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = zSector ((steaneUnenc.lev (X k) (n k)).residual
      (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω = (steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω))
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
          Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
            memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d
        else 0) +
        memPeierls (Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂))) (hgpDeg Δ₁ Δ₂ w₁ w₂) d := by
  have hI0 : ∀ E, 0 ≤ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) E := fun E ↦
    sum_nonneg fun Φ _ ↦ sum_nonneg fun x _ ↦ by
      split_ifs
      · exact mul_nonneg (hw.nonneg _) (hκ0 _ _)
      · exact le_rfl
  have hW0 : ∀ ω : Finset (Σ _ : Fin N, Bit ((n₁ × n₂) ⊕ (r₁ × r₂)) (r₁ × n₂) T) × Ξ,
      0 ≤ inducedWeight w κ (stageBits (hgpHX H₁ H₂) τ) ω.1 * ν ω.1 ω.2 :=
    fun ω ↦ mul_nonneg (hI0 ω.1) (hν0 ω.1 ω.2)
  exact hgp_composed_tv_le_of_gates hL hw₁ hw₂ hw₁0 hd1 hdm τ hw hκ0 hκ1 hp0 hr0 hr hKp hν0
    hν1 γ hideal (fun k hk ↦ by rw [hcorr k hk]; exact isPairStab_graphStab (hLc k hk)) _
    (γ.ancillaQuality_of_steaneTower hW0 Lc X n hX hXout hmeas h0 Φ F s hadm hs0 hp0 hΦ hc hb
      hanc hreg) ρ hℓ hfin hm hflip

end CSSCode
