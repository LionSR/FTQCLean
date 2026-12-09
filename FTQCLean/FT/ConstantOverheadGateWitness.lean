/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadChainRun
import FTQCLean.FT.ConstantOverheadCircuitBothWitness

/-!
# The chain of memory and gate stages with witnessed regions

The chain of memory stages and teleported gates (`FT/ConstantOverheadGateChain.lean`) hands the
region of the residual from one stage to the next by a region rule (`CircuitMemory.IsMemRule`).
With the cluster neighbourhoods of Fawzi–Grospellier–Leverrier's Theorem 2 the admissible rate
of the spacetime bits depends on the cluster radius `d`. With the witnessed regions of FGL's
Lemma 19 (`lem:technical lemma noisy synd`, arXiv:1808.03821v1, lines 906–926) and the proof of
their Theorem 1 (the region left by a stage has the rate required of the next one), the rate is
`memResRate D k` for the density constant `k` of the witnessed rounds and the admissible bit rate
is `witBitRate`, neither involving `d`. This file packages the witnessed regions as a memory rule
and runs the chain with them (Gottesman, arXiv:1310.2984v3, Main Theorem 1, condition (iv),
Sections 5 to 7).

## Main definitions

* `CircuitMemory.witRule`: the region rule of the witnessed regions: the witnessed region left
  by one memory stage, from the incoming region and residual.

## Main statements

* `CircuitMemory.witBitRate_le_memResRate`: the admissible bit rate is below the region rate.
* `CircuitMemory.IsSSFSector.isMemRule_witnessed`: the witnessed regions form a memory rule at
  the rate `memResRate D k`, with the Peierls bound `n / (e D) · (1/2)^d / (1 - 1/2)` per round.
* `CircuitMemory.IsSSFSector.gateChain_outcome_tv_le_witnessed`: the run of the chain with the
  witnessed regions and a final readout, in total variation, when the density `k` of the
  witnessed rounds is at least the density `1 + M Δ` of the readout.

**Scope restriction (FGL Lemma 19 as a hypothesis; supplied ancilla blocks):** the witness
property `HasWitnessedRounds` is a hypothesis here (proved for quantum expander codes in
`FT/Decoding/SSFWitness*.lean`); the ancilla blocks and the final readout are as in
`FT/ConstantOverheadChainRun.lean`.
-/

open Finset Matrix

namespace CircuitMemory

open SmallSetFlip ConstantOverheadCircuit ComposableFT

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-- **The region rule of the witnessed regions** (FGL, arXiv:1808.03821v1, Lemma 19, lines
906–926, and the proof of Theorem 1): the region left by one memory stage with the bits `Φ`,
started from the region `Y` and the residual `X`, is the witnessed region `memWitStageRegion` of
that stage. It involves no cluster radius. -/
noncomputable def witRule (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (G : SimpleGraph Q) (c : ℕ) : Finset Q → (Q → F2) → Finset (Bit Q C T) → Finset Q :=
  fun Y X Φ ↦ memWitStageRegion Y H 𝓕 S G c (fun _ ↦ Φ) X 1

/-- The admissible bit rate of the witnessed regions is at most their region rate. -/
theorem witBitRate_le_memResRate (D k b c V' : ℕ) : witBitRate D k b c V' ≤ memResRate D k :=
  (min_le_right _ _).trans (min_le_left _ _)

open Classical in
/-- **The witnessed regions form a memory rule** (FGL, arXiv:1808.03821v1, Theorem 6
(`thm:correction`), lines 562–565, with Lemma 19, lines 906–926, and the proof of Theorem 1;
Gottesman `1310.2984v3`, Main Theorem 1, condition (iv)). Let a sector satisfy `IsSSFSector`
(column weights at most `Δ`, degree at most `D`, check and qubit weights at most `V'`) and have
witnessed rounds `HasWitnessedRounds H 𝓕 S G k d c` with `1 ≤ k`, `1 ≤ d`. If the spacetime bits
of every stage are local stochastic of rate `0 ≤ r ≤ witBitRate D k Δ c V'`, the witnessed regions
`witRule H 𝓕 S G c` form a memory rule at the rate `memResRate D k` with the failure bound
`n / (e D) · (1/2)^d / (1 - 1/2)` per round. Neither rate involves `d`. -/
theorem IsSSFSector.isMemRule_witnessed {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)}
    {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj] {c' W M Δ D V' : ℕ}
    (hH : IsSSFSector H 𝓕 S G c' W M Δ D V') {k d c : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (bits : Ω → ℕ → Finset (Bit Q C T)) {r : ℝ}
    (hΦ : ∀ j, IsLocalStochasticSet w (fun ω ↦ bits ω j) r) (hr0 : 0 ≤ r)
    (hr : r ≤ witBitRate D k Δ c V') :
    IsMemRule H 𝓕 S (witRule H 𝓕 S G c) w bits (memResRate D k)
      (memPeierls (Fintype.card Q) D d) where
  step j X Y hY := by
    obtain ⟨h1, h2⟩ := hH.memory_stages_witnessed hwit hk hd1 hw0 hw1 (fun ω _ ↦ bits ω j)
      (fun _ ↦ hΦ j) hr0 hr X Y hY 1
    refine ⟨h1.trans (le_of_eq ?_), h2⟩
    rw [Nat.cast_one, one_mul]
    rfl
  read j := (isLocalStochasticSet_comp (X := readSet) (fun ω ↦ bits ω j)
    (isLocalStochasticSet_readSet ((hΦ j).isLocalStochastic hw0 hw1))).mono_rate hr0
    (hr.trans (witBitRate_le_memResRate D k Δ c V'))

open Classical in
/-- **The run of the chain with witnessed regions, in total variation** (Gottesman
`1310.2984v3`, Main Theorem 1, lines 139–154, Sections 5 to 7, the teleported gates of
Section 6, lines 441–502; FGL `1808.03821`, Lemma 19, Theorem 6 and the proof of Theorem 1).
Let a sector satisfy `IsSSFSector` with `1 ≤ d ≤ W + 1` and have witnessed rounds
`HasWitnessedRounds H 𝓕 S G k d c` with `1 + M Δ ≤ k`, and let

* the spacetime bits of every stage be local stochastic of rate `0 ≤ r ≤ witBitRate D k Δ c V'`;
* the initial region, every ancilla region and the region of the final readout flips be local
  stochastic of rate `memResRate D k`, with ancilla failure probabilities `δ k`;
* the ideal outcomes have zero syndrome and the logical readout vanish on `S`.

Then the law of the logical outcome of the run with the witnessed regions (`witRule`) is within
total variation `P(initial failure) + ∑_{k < N} (T ε + [k ∈ gate] (δ k + ε)) + ε` of the law of
the logical readout of the ideal final string, `ε = n / (e D) · (1/2)^d / (1 - 1/2)`. No rate
involves `d`.

**Scope restriction (FGL Lemma 19 as a hypothesis; supplied ancilla blocks):** see the module
docstring. -/
theorem IsSSFSector.gateChain_outcome_tv_le_witnessed {H : Matrix C Q F2}
    {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {c' W M Δ D V' : ℕ} (hH : IsSSFSector H 𝓕 S G c' W M Δ D V') {k d c : ℕ}
    (hwit : HasWitnessedRounds H 𝓕 S G k d c) (hkM : 1 + M * Δ ≤ k) (hd1 : 1 ≤ d)
    (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {r : ℝ}
    (hΦ : ∀ j, IsLocalStochasticSet w (fun ω ↦ γ.bits ω j) r) (hr0 : 0 ≤ r)
    (hr : r ≤ witBitRate D k Δ c V')
    (hinit : IsLocalStochasticSet w γ.initReg (memResRate D k))
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} (hSp : ∀ k ∈ γ.gate, IsPairStab H S (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ j ∈ γ.gate, AncillaQuality w (Sp j) (γ.anc j) (γ.ancReg j) (memResRate D k) (δ j))
    {K : Type*} [Fintype K] [DecidableEq K] (ro : GateChain.Readout Ω Q K)
    (hℓ : ∀ s ∈ S, ro.logical s = 0) (hfin : ∀ ω, H *ᵥ ro.final ω = 0)
    (hm : ∀ ω q, ro.flip ω q ≠ 0 → q ∈ ro.flipReg ω)
    (hflip : IsLocalStochasticSet w ro.flipReg (memResRate D k)) (N : ℕ) :
    tvDist (fun x ↦ ∑ ω with γ.outcome H 𝓕 (witRule H 𝓕 S G c) ro N ω = x, w ω)
        (fun x ↦ ∑ ω with ro.logical (ro.final ω) = x, w ω) ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ j ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if j ∈ γ.gate then δ j + memPeierls (Fintype.card Q) D d else 0) +
        memPeierls (Fintype.card Q) D d :=
  hH.gateChain_outcome_tv_le hd1 hdW hw0 hw1 γ (memResRate_pos hH.one_le_deg k).le
    (memResRate_anti hH.one_le_deg hkM)
    (hH.isMemRule_witnessed hwit (le_trans (by omega) hkM) hd1 hw0 hw1 γ.bits hΦ hr0 hr) hinit
    hideal hSp δ hanc ro hℓ hfin hm hflip N

end CircuitMemory
