/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadGate

/-!
# A chain of memory stages and teleported gates on one block

Gottesman's constant-overhead protocol alternates, on every logical block, waiting steps (rounds
of syndrome extraction and decoding) and logical gates applied by teleportation with encoded
ancillas; each step starts from the residual error left by the previous one (Gottesman,
`arXiv:1310.2984v3`, Main Theorem 1 (line 150), condition (iv), Sections 5 to 7). This file
composes, in one sector of a code with a small-set-flip decoder, `N` stages of `T` rounds of
extraction and decoding, every stage of a set `gate` followed by a teleported gate
(`FT/ConstantOverheadGate.lean`), every stage starting from the output of the previous one, with
no hypothesis between the stages.

## Main definitions

* `CircuitMemory.readSet`, `CircuitMemory.readFlip`: the readout flips of a spacetime bit
  pattern (the bits `(q, T)`, the transversal readout after the last round).
* `CircuitMemory.AncillaQuality`: the hypothesis on a supplied ancilla block pair, that its
  residual is supported, up to an element of the stabilizer subspace `Sp` of the pair, in a
  random region of the two blocks with a local stochastic law of a given rate, except with a given
  probability.
* `CircuitMemory.GateChain`: the data of the chain; for a rule `reg` assigning to the incoming
  region, the incoming residual and the bits of a stage the region left by its rounds,
  `GateChain.state` the residual and region after `k` stages, `GateChain.StageFails` the failure
  of one stage, and `GateChain.Fails` the failure of one of the first `N` stages.
* `CircuitMemory.IsMemRule`: the hand-off property of a region rule at a rate `ρ`: one memory
  stage keeps a residual supported in an incoming region of rate `ρ` in the assigned region, of
  rate `ρ` again, except with `T` failure bounds.

## Main statements

* `CircuitMemory.IsSSFSector.gateChain_fails_le`: for a memory rule at a rate
  `ρ ≤ memResRate D (1 + M Δ)`, if every supplied ancilla pair satisfies `AncillaQuality` modulo
  a subspace `Sp k` matching the correction of its gate (`IsPairStab`) at rate `ρ` with failure
  probability `δ k`, the probability that one of the first `N` stages fails is at most the
  initial failure probability plus, for every stage, `T` Peierls bounds, and for every gate
  stage, `δ k` plus one more Peierls bound; every region of the chain is local stochastic at rate
  `ρ`.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks):** as in
`FT/ConstantOverheadGate.lean`: the readouts are decoded with a noiseless syndrome and their
Peierls bound depends on the cluster radius `d`; the memory stages enter through a region rule
(`IsMemRule`), whose rate is independent of `d` for the witnessed regions
(`FT/ConstantOverheadGateWitness.lean`); every ancilla block pair is assumed to satisfy
`AncillaQuality` at the rate `ρ` of the rule (its residual supported, up to an element of
the stabilizer subspace `Sp k` of the pair, in a random region of the two blocks, local
stochastic jointly with all other errors, except with probability `δ k`), and its preparation
(Gottesman Section 6, lines 449–502; FGL `1808.03821`, Lemma 5, link 7) is in
`FT/Tower/Unencode*.lean` and `FT/ConstantOverheadAncillaTower.lean`. The
readout flips of a gate stage are the readout bits of that stage's bit pattern, and the logical
action of the gates enters only through `IsPairStab`, with the one-sector restriction recorded
in `FT/ConstantOverheadGate.lean`.
-/

open Finset Matrix

namespace CircuitMemory

open SmallSetFlip ConstantOverheadCircuit

variable {Q C : Type*} [Fintype Q] [Fintype C] [DecidableEq Q] [DecidableEq C] {T : ℕ}

/-! ## Readout flips of a bit pattern -/

/-- The qubits whose readout after the last round is flipped by the bit pattern `Φ`. -/
def readSet (Φ : Finset (Bit Q C T)) : Finset Q :=
  univ.filter fun q ↦ (Sum.inl (q, Fin.last T) : Bit Q C T) ∈ Φ

/-- The readout flips of the bit pattern `Φ`. -/
def readFlip (Φ : Finset (Bit Q C T)) : Q → F2 := F2.indicator (readSet Φ)

omit [Fintype C] in
theorem mem_readSet_of_readFlip_ne_zero {Φ : Finset (Bit Q C T)} {q : Q}
    (h : readFlip Φ q ≠ 0) : q ∈ readSet Φ := by
  by_contra hq
  exact h (by simp [readFlip, hq])

/-- **The readout flips of a local stochastic bit pattern are local stochastic** with the rate of
the bits. -/
theorem isLocalStochasticSet_readSet {W : Finset (Bit Q C T) → ℝ} {p : ℝ}
    (hW : IsLocalStochastic W fun _ => p) : IsLocalStochasticSet W readSet p :=
  isLocalStochasticSet_of_embedding hW _
    ⟨fun q ↦ Sum.inl (q, Fin.last T), fun a b h ↦ by simpa using h⟩
    fun _ _ hq ↦ (mem_filter.1 hq).2

/-! ## Supplied ancilla blocks -/

open Classical in
/-- **The quality of a supplied ancilla block pair** (the output of link 7 of the chain in
`docs/coverage/constant_overhead.md`; Gottesman `1310.2984v3`, Section 6, lines 441–502): the
region `J` of the disjoint union of the two blocks has a local stochastic law of rate `b` (on the
probability space of all errors, no independence assumed), and the residual `A` of the pair fails
to be supported in `J`, up to an element of the stabilizer subspace `Sp` of the pair, with
probability at most `δ`. The subspace `Sp` is that of the ideal ancilla state, which may contain
logical operators of each block, such as `Z̄ ⊗ Z̄` for the encoded Bell pair (`graphStab`). -/
structure AncillaQuality {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (Sp : Submodule F2 (Q ⊕ Q → F2))
    (A : Ω → Q ⊕ Q → F2) (J : Ω → Finset (Q ⊕ Q)) (b δ : ℝ) : Prop where
  /-- The region of the pair has a local stochastic law of rate `b`. -/
  region : IsLocalStochasticSet w J b
  /-- The residual fails to be supported in its region modulo `Sp` with probability at most
  `δ`. -/
  fail_le : ∑ ω with ¬ IsSupportedMod Sp (A ω) (J ω), w ω ≤ δ

/-! ## The chain -/

/-- The data of **a chain of memory and gate stages on one block, in one sector**: the
spacetime bit pattern `bits ω k` of the `T` extraction rounds and the readout of stage `k`, the
set `gate` of the stages followed by a teleported gate, the residual `anc k` of the ancilla pair
(on the disjoint union of its two blocks) and its region `ancReg k`, the ideal outcome string
`ideal k` and the correction `corr k` of the gate of stage `k`, and the initial residual `init`
with its region `initReg`. -/
structure GateChain (Ω Q C : Type*) (T : ℕ) where
  /-- The spacetime bits of each stage. -/
  bits : Ω → ℕ → Finset (Bit Q C T)
  /-- The stages followed by a teleported gate. -/
  gate : Finset ℕ
  /-- The residual of the ancilla pair of each gate: the first block is measured, the second
  becomes the output. -/
  anc : ℕ → Ω → Q ⊕ Q → F2
  /-- The region of the ancilla pair of each gate. -/
  ancReg : ℕ → Ω → Finset (Q ⊕ Q)
  /-- The ideal outcome string of each gate. -/
  ideal : ℕ → Ω → Q → F2
  /-- The correction applied after each gate, as a function of the decoded outcomes. -/
  corr : ℕ → (Q → F2) → Q → F2
  /-- The initial residual. -/
  init : Ω → Q → F2
  /-- The initial region. -/
  initReg : Ω → Finset Q

namespace GateChain

variable {Ω : Type*} (c : GateChain Ω Q C T) (H : Matrix C Q F2) (𝓕 : Finset (Q → F2))
  (reg : Finset Q → (Q → F2) → Finset (Bit Q C T) → Finset Q)

/-- The teleported gate of stage `k` fed with the residual `X` and the region `Y`: its data
block is the result of the `T` rounds of the stage, supported in the region
`reg (Y ω) (X ω) (bits ω k)` that the rule `reg` assigns to the `T` rounds from the incoming
region, the incoming residual and the bits of the stage. -/
noncomputable def stageGate (k : ℕ) (X : Ω → Q → F2) (Y : Ω → Finset Q) : GateStage Ω Q where
  data ω := memStageResidual H 𝓕 (fun _ ↦ c.bits ω k) (X ω) 1
  dataReg ω := reg (Y ω) (X ω) (c.bits ω k)
  anc := c.anc k
  ancReg := c.ancReg k
  readFlip ω := readFlip (c.bits ω k)
  readReg ω := readSet (c.bits ω k)
  ideal := c.ideal k

/-- Stage `k` maps a residual and region to the output residual and region: the output of the
gate (and the output ancilla region) for a gate stage, the residual after the `T` rounds and the
region the rule `reg` assigns to them otherwise. -/
noncomputable def step (k : ℕ) (s : (Ω → Q → F2) × (Ω → Finset Q)) :
    (Ω → Q → F2) × (Ω → Finset Q) :=
  if k ∈ c.gate then
    (fun ω ↦ (c.stageGate H 𝓕 reg k s.1 s.2).output H 𝓕 (c.corr k) ω,
      fun ω ↦ inrPart (c.ancReg k ω))
  else
    (fun ω ↦ memStageResidual H 𝓕 (fun _ ↦ c.bits ω k) (s.1 ω) 1,
      fun ω ↦ reg (s.2 ω) (s.1 ω) (c.bits ω k))

/-- The residual and region after `k` stages. -/
noncomputable def state : ℕ → (Ω → Q → F2) × (Ω → Finset Q)
  | 0 => (c.init, c.initReg)
  | k + 1 => c.step H 𝓕 reg k (state k)

/-- **Stage `k` fails** when fed with `X`, `Y`: for a gate stage, the gate fails
(`GateStage.Fails`, with the stabilizer subspace `Sp k` of its ancilla pair); otherwise the
residual after the `T` rounds is not supported (up to `S`) in the region the rule assigns. -/
def StageFails (S : Submodule F2 (Q → F2)) (Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)) (k : ℕ)
    (X : Ω → Q → F2) (Y : Ω → Finset Q) (ω : Ω) : Prop :=
  if k ∈ c.gate then (c.stageGate H 𝓕 reg k X Y).Fails H 𝓕 S (Sp k) (c.corr k) ω
  else ¬ IsSupportedMod S (memStageResidual H 𝓕 (fun _ ↦ c.bits ω k) (X ω) 1)
    (reg (Y ω) (X ω) (c.bits ω k))

/-- **The chain fails within `N` stages**: the initial residual is not supported in the initial
region, or one of the first `N` stages fails when fed with the output of the previous ones. -/
def Fails (S : Submodule F2 (Q → F2)) (Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)) (N : ℕ) (ω : Ω) :
    Prop :=
  ¬ IsSupportedMod S (c.init ω) (c.initReg ω) ∨
    ∃ k < N, c.StageFails H 𝓕 reg S Sp k (c.state H 𝓕 reg k).1 (c.state H 𝓕 reg k).2 ω

variable {c H 𝓕 reg}

/-- Whether a stage fails at `ω` depends on its input residual only through its value at `ω`. -/
theorem stageFails_congr {S : Submodule F2 (Q → F2)} {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)}
    {k : ℕ} {X X' : Ω → Q → F2} {Y : Ω → Finset Q} {ω : Ω} (h : X ω = X' ω) :
    c.StageFails H 𝓕 reg S Sp k X Y ω ↔ c.StageFails H 𝓕 reg S Sp k X' Y ω := by
  unfold StageFails
  split_ifs
  · simp only [GateStage.Fails, GateStage.output, GateStage.decoded, GateStage.measured,
      GateStage.anc₁, GateStage.anc₂, GateStage.ancReg₂, stageGate, h]
  · rw [h]

/-- If stage `k` does not fail, its output residual is supported in its output region. -/
theorem supported_step {S : Submodule F2 (Q → F2)} {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} {k : ℕ}
    {s : (Ω → Q → F2) × (Ω → Finset Q)} {ω : Ω}
    (h : ¬ c.StageFails H 𝓕 reg S Sp k s.1 s.2 ω) :
    IsSupportedMod S ((c.step H 𝓕 reg k s).1 ω) ((c.step H 𝓕 reg k s).2 ω) := by
  unfold StageFails at h
  unfold step
  split_ifs at h ⊢
  · simp only [GateStage.Fails, not_or, not_not] at h
    exact h.2
  · exact not_not.1 h

/-- A chain that fails within `N` stages fails within `N + 1` stages. -/
theorem fails_mono {S : Submodule F2 (Q → F2)} {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} {N : ℕ}
    {ω : Ω} (h : c.Fails H 𝓕 reg S Sp N ω) : c.Fails H 𝓕 reg S Sp (N + 1) ω := by
  rcases h with h | ⟨k, hk, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, by omega, h⟩

/-- If the chain has not failed within `N` stages, the residual after `N` stages is supported in
the region after `N` stages. -/
theorem supported_state {S : Submodule F2 (Q → F2)} {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)}
    {N : ℕ} {ω : Ω}
    (h : ¬ c.Fails H 𝓕 reg S Sp N ω) :
    IsSupportedMod S ((c.state H 𝓕 reg N).1 ω) ((c.state H 𝓕 reg N).2 ω) := by
  induction N with
  | zero =>
    simp only [Fails, not_or, not_not] at h
    exact h.1
  | succ N _ =>
    refine supported_step fun hs ↦ h (Or.inr ⟨N, by omega, hs⟩)

end GateChain

/-! ## Rules for the region of the memory stages -/

open Classical in
/-- **A region rule for the memory stages at a rate `ρ`, with failure bound `ε` per round**
(FGL `1808.03821`, the proof of Theorem 1: the region left by a stage has the rate required of
the initial region of the next one). The rule `reg` assigns to the incoming region `Y`, the
incoming residual `X` and the bits `bits ω k` of stage `k` the region left by the `T` rounds of
the stage. It is a memory rule when, for every stage and every incoming residual and region
whose law is local stochastic of rate `ρ`, the residual after the `T` rounds fails to be
supported (up to `S`) in the assigned region with probability at most the probability that the
incoming residual is not supported in the incoming region plus `T ε`, the assigned region is
again local stochastic of rate `ρ`, and the readout bits of every stage are local stochastic of
rate `ρ`. Examples: the cluster neighbourhoods of `memStageRegion` (FGL, Theorem 2 with a
radius-dependent rate) and the witnessed regions of `memWitStageRegion` (FGL, Lemma 19, with a
rate independent of the radius; `CircuitMemory.IsSSFSector.isMemRule_witnessed`). -/
structure IsMemRule (H : Matrix C Q F2) (𝓕 : Finset (Q → F2)) (S : Submodule F2 (Q → F2))
    (reg : Finset Q → (Q → F2) → Finset (Bit Q C T) → Finset Q) {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (bits : Ω → ℕ → Finset (Bit Q C T)) (ρ ε : ℝ) : Prop where
  /-- One memory stage keeps the residual in the assigned region, at the same rate. -/
  step : ∀ (k : ℕ) (X : Ω → Q → F2) (Y : Ω → Finset Q), IsLocalStochasticSet w Y ρ →
    ∑ ω with ¬ IsSupportedMod S (memStageResidual H 𝓕 (fun _ ↦ bits ω k) (X ω) 1)
        (reg (Y ω) (X ω) (bits ω k)), w ω ≤
      ∑ ω with ¬ IsSupportedMod S (X ω) (Y ω), w ω + T * ε ∧
    IsLocalStochasticSet w (fun ω ↦ reg (Y ω) (X ω) (bits ω k)) ρ
  /-- The readout bits of every stage are local stochastic of rate `ρ`. -/
  read : ∀ k, IsLocalStochasticSet w (fun ω ↦ readSet (bits ω k)) ρ

/-! ## The probability that the chain fails -/

section Bounds

variable {H : Matrix C Q F2} {𝓕 : Finset (Q → F2)} {S : Submodule F2 (Q → F2)}
  {G : SimpleGraph Q} [DecidableRel G.Adj] {c W M Δ D V' : ℕ}
  {reg : Finset Q → (Q → F2) → Finset (Bit Q C T) → Finset Q}

/-- Every region of the chain is local stochastic at the rate `ρ` of a memory rule, when the
initial region and the ancilla regions are. -/
theorem IsMemRule.isLocalStochasticSet_state {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (γ : GateChain Ω Q C T) {ρ ε : ℝ}
    (hrule : IsMemRule H 𝓕 S reg w γ.bits ρ ε)
    (hinit : IsLocalStochasticSet w γ.initReg ρ)
    (hanc : ∀ k ∈ γ.gate, IsLocalStochasticSet w (γ.ancReg k) ρ) (N : ℕ) :
    IsLocalStochasticSet w (γ.state H 𝓕 reg N).2 ρ := by
  induction N with
  | zero => exact hinit
  | succ N ih =>
    simp only [GateChain.state, GateChain.step]
    split_ifs with hk
    · exact (hanc N hk).comap hw0 Function.Embedding.inr
    · exact (hrule.step N (γ.state H 𝓕 reg N).1 (γ.state H 𝓕 reg N).2 ih).2

open Classical in
/-- **One stage of the chain, fed with a supported residual**: if the residual `X` is supported
(up to `S`) in the region `Y` at every `ω` and `Y` is local stochastic at the rate
`ρ ≤ memResRate D (1 + M Δ)` of a memory rule with failure bound `ε` per round, the Peierls bound
of the readout, stage `k` fails with probability at most `T ε`, plus `δ k` and one more `ε` if
it is a gate stage. -/
theorem IsSSFSector.stageFails_le (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ memResRate D (1 + M * Δ))
    (hrule : IsMemRule H 𝓕 S reg w γ.bits ρ (memPeierls (Fintype.card Q) D d))
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} (hSp : ∀ k ∈ γ.gate, IsPairStab H S (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ k ∈ γ.gate, AncillaQuality w (Sp k) (γ.anc k) (γ.ancReg k) ρ (δ k))
    (k : ℕ) {X : Ω → Q → F2} {Y : Ω → Finset Q} (hX : ∀ ω, IsSupportedMod S (X ω) (Y ω))
    (hY : IsLocalStochasticSet w Y ρ) :
    ∑ ω with γ.StageFails H 𝓕 reg S Sp k X Y ω, w ω ≤
      T * memPeierls (Fintype.card Q) D d +
        if k ∈ γ.gate then δ k + memPeierls (Fintype.card Q) D d else 0 := by
  obtain ⟨m1, m2⟩ := hrule.step k X Y hY
  have h0 : ∑ ω with ¬ IsSupportedMod S (X ω) (Y ω), w ω = 0 :=
    sum_filter_eq_zero_of_forall fun ω h ↦ h (hX ω)
  rw [h0, zero_add] at m1
  unfold GateChain.StageFails
  split_ifs with hk
  · set g := γ.stageGate H 𝓕 reg k X Y with hg
    obtain ⟨g1, -⟩ := hH.gate_stage_memRates hd1 hdW hw0 hw1 g (hSp k hk)
      (fun ω q h ↦ mem_readSet_of_readFlip_ne_zero h) (hideal k) hρ0 hρ m2
      (hanc k hk).region (hrule.read k)
    have hA : ∑ ω with g.AncFails (Sp k) ω, w ω ≤ δ k := by
      refine le_trans (le_of_eq ?_) (hanc k hk).fail_le
      exact sum_congr (filter_congr fun _ _ ↦ Iff.rfl) fun _ _ ↦ rfl
    have hdata : ∑ ω with ¬ IsSupportedMod S (g.data ω) (g.dataReg ω), w ω =
        ∑ ω with ¬ IsSupportedMod S (memStageResidual H 𝓕 (fun _ ↦ γ.bits ω k) (X ω) 1)
          (reg (Y ω) (X ω) (γ.bits ω k)), w ω := rfl
    linarith
  · linarith

open Classical in
/-- **A chain of memory and teleported-gate stages** (Gottesman `1310.2984v3`, Main Theorem 1
condition (iv), Sections 5 to 7; FGL `1808.03821`, §4, Theorem 2 and the proof of Theorem 1).
Let a sector satisfy `IsSSFSector` with `1 ≤ d ≤ W + 1`, `k₀ = 1 + M Δ`, and let

* the memory stages hand off their regions by a memory rule `reg` at a rate
  `0 ≤ ρ ≤ memResRate D k₀` with failure bound `ε = n / (e D) · (1/2)^d / (1 - 1/2)` per round
  (`IsMemRule`; for the witnessed regions, a rate independent of `d`);
* the initial region be local stochastic at rate `ρ`;
* the ideal outcomes of every gate have zero syndrome;
* every ancilla pair of a gate stage `k` satisfy `AncillaQuality` modulo a subspace `Sp k` at
  rate `ρ` with failure probability `δ k`, where `Sp k` matches the correction of the gate
  (`IsPairStab`; Gottesman `1310.2984v3`, Section 6, lines 441–449).

Then, with every stage started from the output of the previous one and no hypothesis between
the stages, the probability that the chain fails within `N` stages is at most the initial failure
probability plus `∑_{k < N} (T ε + [k ∈ gate] (δ k + ε))`, and the region after `N` stages is
local stochastic at rate `ρ`.

**Scope restriction (FGL single-shot, constants and radius; supplied ancilla blocks):** see the
module docstring. -/
theorem IsSSFSector.gateChain_fails_le (hH : IsSSFSector H 𝓕 S G c W M Δ D V') {d : ℕ}
    (hd1 : 1 ≤ d) (hdW : d ≤ W + 1) {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (γ : GateChain Ω Q C T) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ memResRate D (1 + M * Δ))
    (hrule : IsMemRule H 𝓕 S reg w γ.bits ρ (memPeierls (Fintype.card Q) D d))
    (hinit : IsLocalStochasticSet w γ.initReg ρ)
    (hideal : ∀ k ω, H *ᵥ γ.ideal k ω = 0)
    {Sp : ℕ → Submodule F2 (Q ⊕ Q → F2)} (hSp : ∀ k ∈ γ.gate, IsPairStab H S (Sp k) (γ.corr k))
    (δ : ℕ → ℝ)
    (hanc : ∀ k ∈ γ.gate, AncillaQuality w (Sp k) (γ.anc k) (γ.ancReg k) ρ (δ k)) (N : ℕ) :
    ∑ ω with γ.Fails H 𝓕 reg S Sp N ω, w ω ≤
      ∑ ω with ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω), w ω +
        ∑ k ∈ range N, (T * memPeierls (Fintype.card Q) D d +
          if k ∈ γ.gate then δ k + memPeierls (Fintype.card Q) D d else 0) ∧
    IsLocalStochasticSet w (γ.state H 𝓕 reg N).2 ρ := by
  have hreg := hrule.isLocalStochasticSet_state hw0 γ hinit fun k hk ↦ (hanc k hk).region
  refine ⟨?_, hreg N⟩
  induction N with
  | zero =>
    have h := sum_filter_le_of_imp hw0 (A := fun ω ↦ γ.Fails H 𝓕 reg S Sp 0 ω)
      (B := fun ω ↦ ¬ IsSupportedMod S (γ.init ω) (γ.initReg ω)) (C := fun _ ↦ False)
      fun ω h ↦ by
        rcases h with h | ⟨k, hk, -⟩
        · exact Or.inl h
        · omega
    simp only [filter_false, sum_empty, add_zero] at h
    simpa using h
  | succ N ih =>
    set X' : Ω → Q → F2 := fun ω ↦
      if γ.Fails H 𝓕 reg S Sp N ω then 0 else (γ.state H 𝓕 reg N).1 ω with hX'
    have hX'ω : ∀ ω, IsSupportedMod S (X' ω) ((γ.state H 𝓕 reg N).2 ω) := fun ω ↦ by
      by_cases hf : γ.Fails H 𝓕 reg S Sp N ω
      · rw [hX']
        simp only [hf, ite_true]
        exact isSupportedMod_zero S _
      · rw [hX']
        simp only [hf, ite_false]
        exact GateChain.supported_state hf
    have hst := hH.stageFails_le hd1 hdW hw0 hw1 γ hρ0 hρ hrule hideal hSp δ hanc N hX'ω
      (hreg N)
    have h := sum_filter_le_of_imp hw0 (A := fun ω ↦ γ.Fails H 𝓕 reg S Sp (N + 1) ω)
      (B := fun ω ↦ γ.Fails H 𝓕 reg S Sp N ω)
      (C := fun ω ↦ γ.StageFails H 𝓕 reg S Sp N X' (γ.state H 𝓕 reg N).2 ω) fun ω h ↦ by
        by_cases hf : γ.Fails H 𝓕 reg S Sp N ω
        · exact Or.inl hf
        · refine Or.inr ?_
          rcases h with h | ⟨k, hk, hs⟩
          · exact absurd (Or.inl h) hf
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
            · exact absurd (Or.inr ⟨k, hk, hs⟩) hf
            · refine (GateChain.stageFails_congr ?_).1 hs
              rw [hX']
              simp only [hf, ite_false]
    rw [sum_range_succ]
    linarith

end Bounds

end CircuitMemory
