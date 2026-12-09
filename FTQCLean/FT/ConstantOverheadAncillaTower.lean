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
stages (`FT/ConstantOverheadGateChain.lean`, link 6): at every gate stage `k` the ancilla pair is
the output of a logical preparation circuit `X k`, prepared and unencoded at level `n k` of the
Steane tower (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–502 and Figure `fig:FTprep`;
Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`, Lemma 5). The chain runs on full Pauli errors:
its qubits are the two sectors `Q ⊕ Q` of a block (`X` part, then `Z` part), the ancilla residual
is the residual of the tower on the two output blocks read as a pair of Pauli errors
(`CircuitMemory.pairSymp`), and the correction `Λ k` of the gate is any linear map of Pauli errors,
which may mix the sectors. The ancilla hypothesis `AncillaQuality` of the chain, and its pairing
hypothesis `IsPairStab`, are discharged by `Steane.steane_ancillaQuality_lev` and
`CircuitMemory.isPairStab_graphStab` for the graph subspace `graphStab H S (Λ k)`.

## Main statements

* `CircuitMemory.AncillaQuality.of_eq_of_le`: `AncillaQuality` transported to equal random
  variables and raised to larger rates and failure bounds.
* `CircuitMemory.memResRate_le_one`: the residual rate of the memory is at most one.
* `CircuitMemory.GateChain.ancillaQuality_of_steaneTower`: the ancilla qualities of the stages.
* `CircuitMemory.IsSSFSector.gateChain_fails_le_of_steaneTower`: the chain with ancillas from the
  Steane tower.

## What remains a hypothesis

The certificates of the tower (fault tolerance of the Steane gadgets, the decoding gadget, the
record certificates) are discharged. The hypotheses left are: those of the chain itself (the
memory stages, `hideal` that the ideal outcomes have zero syndrome, the noise and rate
hypotheses); the circuit hypotheses on each preparation `X k` (well formed, every output qubit
acted on and never measured) and its hypothesis `h0` at level `0` (all four discharged for CSS
gates by the preparation `cssGate` of `FT/Tower/CSSGateState.lean`, `cssGate_h0_symp`); the
probabilistic hypotheses of the tower (faults admissible on their locations, records of zero
probability excluded, a local stochastic fault set of rate `p` with `levelRatio 1 p ≤ 1/2` and
`√(40 p) ≤ ρ ≤ memResRate D k₀` for the rate `ρ` of the memory rule: the fault paths `Φ k`, faults `F k` and records `s k` are arbitrary
functions of the sample, and their law `hΦ` is a hypothesis); and three identifications, stated
as equations: the correction `γ.corr k` of the chain is `Λ k`, the ancilla residual `γ.anc k ω`
is the residual of the tower at the fault path of `ω` in pair coordinates, and the ancilla region
`γ.ancReg k ω` is the bad region of the unencoding gadget in both sectors (`pairRegion`). The
rate is `√(40 p)` rather than `40 p` because a region of `m` qubits is a region of `2 m` Pauli
coordinates (`SmallSetFlip.IsLocalStochasticSet.pairRegion`). For the chain `sympGateChain`,
with the identifications by definition and the tower fault laws derived from one noise law, the
run is `CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise`
(`FT/ConstantOverheadJointNoise.lean`).

**Scope restriction (general preparations; identifications):** for general `X k` the circuit
hypotheses, `h0` and the identifications above are hypotheses
(`docs/paper-gaps/gottesman_unencoding.tex`). The preparation faults of different gate stages
are separate random sets `Φ k` on the common probability space, each local stochastic of rate
`p`, with no independence assumed.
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

/-- The residual rate of the memory is at most one. -/
theorem memResRate_le_one {D : ℕ} (hD : 1 ≤ D) (k : ℕ) : memResRate D k ≤ 1 := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq0 : 0 ≤ memQ D := by unfold memQ; positivity
  have hq1 : memQ D ≤ 1 := by
    unfold memQ
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have h1 : memQ D ^ k / 3 ≤ 1 := by
    have := pow_le_one₀ hq0 hq1 (n := k)
    linarith
  unfold memResRate
  exact pow_le_one₀ (by positivity) h1

section Chain

variable {Q C : Type} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}
  {H : Matrix C (Q ⊕ Q) F2} {𝓕 : Finset (Q ⊕ Q → F2)} {S : Submodule F2 (Q ⊕ Q → F2)}
  {G : SimpleGraph (Q ⊕ Q)} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}

omit [Fintype C] [DecidableEq C] in
open Classical in
/-- **Every gate stage receives an ancilla pair of `AncillaQuality` from the Steane tower**
(Gottesman `1310.2984v3`, Section 6, lines 441–502; FGL `1808.03821`, Lemma 5): at every gate
stage `k` of a chain on full Pauli errors, the ancilla residual is the residual of the
preparation `X k` at level `n k` of the Steane tower in pair coordinates, its region the bad
region of the unencoding gadget in both sectors, and the preparation satisfies the hypotheses of
`Steane.steane_ancillaQuality_lev` with `h0` for a subspace `Sp k`; with `√(40 p) ≤ b ≤ 1` the
pair satisfies `AncillaQuality` at rate `b` with failure probability
`|X k| · p · levelRatio 1 p ^ (2 ^ n k - 1)`. -/
theorem GateChain.ancillaQuality_of_steaneTower {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (γ : GateChain Ω (Q ⊕ Q) C T)
    (Sp : ℕ → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2))
    {Out : Type} (X : ℕ → OutCirc Out (Q ⊕ Q)) (n : ℕ → ℕ)
    (hX : ∀ k ∈ γ.gate, (X k).circ.frag.WellFormed)
    (hXout : ∀ k ∈ γ.gate, ∀ o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k ∈ γ.gate, ∀ o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (h0 : ∀ k ∈ γ.gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Sp k)
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (X k) (n k)).circ.frag.recLaw (s k ω) = 0 → w ω = 0)
    {p b : ℝ} (hp : 0 ≤ p) (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet w (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hb : Real.sqrt (40 * p) ≤ b) (hb1 : b ≤ 1)
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = pairSymp ((steaneUnenc.lev (X k) (n k)).residual
      (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω = pairRegion ((steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω))) :
    ∀ k ∈ γ.gate, AncillaQuality w (Sp k) (γ.anc k) (γ.ancReg k) b
      (Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1))) := by
  intro k hk
  have h40 : 40 * p ≤ 1 := by
    have h := (Real.sqrt_le_iff.1 (hb.trans hb1)).2
    linarith
  have e40 : (2 : ℝ) * ((20 : ℕ) : ℝ) * p = 40 * p := by push_cast; ring
  have h := steane_ancillaQuality_lev (hX k hk) (hXout k hk) (hmeas k hk) (n k)
    (h0 k hk) hw0 (hadm k hk) (hs0 k hk) hp (hΦ k hk) hc
    (by rw [card_steaneUnenc_loc, e40]; exact h40)
  rw [card_steaneUnenc_loc, e40] at h
  exact h.of_eq_of_le (hanc k hk) (hreg k hk) (Real.sqrt_nonneg _) hb le_rfl

open Classical in
/-- **The chain of memory and teleported-gate stages with ancillas from the Steane tower**
(Gottesman `1310.2984v3`, Main Theorem 1 condition (iv), Sections 5 to 7, the ancillas of
Section 6, lines 441–502; FGL `1808.03821`, Lemma 5).
`CircuitMemory.IsSSFSector.gateChain_fails_le` (a memory rule `reg` at a rate
`ρ ≤ memResRate D k₀`) for a chain on full Pauli errors with `Sp k = graphStab H S (Λ k)` for
linear corrections `Λ k` of Pauli errors preserving `S`, its hypothesis `IsPairStab` discharged
by `isPairStab_graphStab`, and its ancilla hypothesis discharged by the Steane tower
(`GateChain.ancillaQuality_of_steaneTower`), for `√(40 p) ≤ ρ`: the probability that the chain
fails within `N` stages is at most the initial failure probability plus
`∑_{k < N} (T ε + [k ∈ gate] (|X k| p · levelRatio 1 p ^ (2 ^ n k - 1) + ε))`.

**Scope restriction (general preparations; identifications):** see the module docstring. -/
theorem IsSSFSector.gateChain_fails_le_of_steaneTower (hH : IsSSFSector H 𝓕 S G c W M Δ D V')
    {d : ℕ} (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω (Q ⊕ Q) C T)
    {reg : Finset (Q ⊕ Q) → (Q ⊕ Q → F2) → Finset (ConstantOverheadCircuit.Bit (Q ⊕ Q) C T) →
      Finset (Q ⊕ Q)} {ρ : ℝ}
    (hρ : ρ ≤ memResRate D (1 + M * Δ))
    (hrule : IsMemRule H 𝓕 S reg w γ.bits ρ (memPeierls (Fintype.card (Q ⊕ Q)) D d))
    (hinit : IsLocalStochasticSet w γ.initReg ρ)
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    (Λ : ℕ → Symp Q F2 →ₗ[F2] Symp Q F2) (hΛ : ∀ k ∈ γ.gate, ∀ x ∈ S, Λ k x ∈ S)
    (hcorr : ∀ k ∈ γ.gate, γ.corr k = Λ k)
    {Out : Type} (X : ℕ → OutCirc Out (Q ⊕ Q)) (n : ℕ → ℕ)
    (hX : ∀ k ∈ γ.gate, (X k).circ.frag.WellFormed)
    (hXout : ∀ k ∈ γ.gate, ∀ o, ∃ L, (X k).out o ∈ ((X k).circ.frag.op L).support)
    (hmeas : ∀ k ∈ γ.gate, ∀ o L, (X k).out o ∈ ((X k).circ.frag.op L).support →
      ¬ ((X k).circ.frag.op L).kind.IsMeas)
    (h0 : ∀ k ∈ γ.gate, ∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ graphStab H S (Λ k))
    (Φ : (k : ℕ) → Ω → Finset (steaneUnenc.lev (X k) (n k)).circ.Loc)
    (F : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc →
      Symp (steaneUnenc.lev (X k) (n k)).circ.Q F2)
    (s : (k : ℕ) → Ω → (steaneUnenc.lev (X k) (n k)).circ.Loc → F2)
    (hadm : ∀ k ∈ γ.gate, ∀ ω, (steaneUnenc.lev (X k) (n k)).circ.frag.Adm (Φ k ω) (F k ω))
    (hs0 : ∀ k ∈ γ.gate, ∀ ω,
      (steaneUnenc.lev (X k) (n k)).circ.frag.recLaw (s k ω) = 0 → w ω = 0)
    {p : ℝ} (hp : 0 ≤ p) (hΦ : ∀ k ∈ γ.gate, IsLocalStochasticSet w (Φ k) p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hb : Real.sqrt (40 * p) ≤ ρ)
    (hanc : ∀ k ∈ γ.gate, ∀ ω, γ.anc k ω = pairSymp ((steaneUnenc.lev (X k) (n k)).residual
      (steaneUnenc.frLev (X k) decTrX decTrZ (n k)) (F k ω) (s k ω)))
    (hreg : ∀ k ∈ γ.gate, ∀ ω,
      γ.ancReg k ω = pairRegion ((steaneUnenc.unencodeGadget 1 (X k) (n k)).region (Φ k ω)))
    (N : ℕ) :
    ∑ ω with γ.Fails H 𝓕 reg S (fun k ↦ graphStab H S (Λ k)) N ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card (Q ⊕ Q)) D d +
          if k ∈ γ.gate then
            Fintype.card (X k).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n k - 1)) +
              memPeierls (Fintype.card (Q ⊕ Q)) D d
          else 0) ∧
    IsLocalStochasticSet w (γ.state H 𝓕 reg N).2 ρ :=
  hH.gateChain_fails_le hd1 hdW hw0 hw1 γ ((Real.sqrt_nonneg _).trans hb) hρ hrule hinit hideal
    (fun k hk ↦ by rw [hcorr k hk]; exact isPairStab_graphStab (hΛ k hk)) _
    (γ.ancillaQuality_of_steaneTower hw0 _ X n hX hXout hmeas h0 Φ F s hadm hs0 hp hΦ hc hb
      (hρ.trans (memResRate_le_one hH.one_le_deg _)) hanc hreg) N

end Chain

end CircuitMemory
