/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DecoderMovement

/-!
# Terminal decoding after a native noisy successor

The outgoing native recoveries change the support budget. The clean
terminal decoders must fit that new budget, not the incoming budget.
The two raw recovery labels and the native SUM outcome label the
unnormalized output branches. The inner workspaces remain coherent.
-/

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder MatrixOrder
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport QuantumCircuit
open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p
noncomputable local instance successorEnv : Fintype Env := inferInstance
noncomputable local instance successorEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

section Instrument

variable {R X F S T : Type} [Fintype F] [Fintype S] [Fintype T]

/-- Keep each selected branch at its actual trace after running both
fresh rectangular recovery maps and both physical terminal decoders. -/
def successorTerminalBranch (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v : (R × F) × W → ℂ) : Matrix X X ℂ :=
  terminalReduced i c d (appendPairRecovery M N v)

theorem successorTerminalBranch_posSemidef (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (v : (R × F) × W → ℂ) :
    (successorTerminalBranch i c d M N v).PosSemidef :=
  terminalReduced_posSemidef _ _ _ _

/-- The factor on a selected successor branch is computed after both
fresh noisy maps. Arbitrary reference data passes through unaltered. -/
theorem successorTerminalBranch_factor (i : X ≃ R × W) (c d : TerminalBlock I p)
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    {Q : Type} [Fintype Q] {C : Q → U → ℂ} {E : Finset I}
    (hc : c.Fits E C) (hd : d.Fits E C) (ψ : R × (Q × Q) → ℂ)
    {v : (R × F) × W → ℂ}
    (hv : RecordedPairSpan E (joinKets C C ψ) (appendPairRecovery M N v)) :
    ∃ z : ℂ, successorTerminalBranch i c d M N v = z • idealOutput (joinKets C C ψ ∘ i) :=
  terminalReduced_factor i c d hc hd ψ hv

variable {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

/-- Complete families of outgoing maps preserve the incoming record
weight. The proof sums all native and recovery outcomes without ever
requiring trace preservation at a selected raw report. -/
theorem successorTerminal_sum_trace [Fintype R] [Fintype X]
    {J L : Type} [Fintype J] [Fintype L]
    (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1)
    (hN : ∀ a, ∑ l, (N a l)ᴴ * N a l = 1)
    (v : (R × F) × W → ℂ) :
    (∑ a, ∑ j, ∑ l,
      (successorTerminalBranch i c d (M a j) (N a l) (onPair (P.operator a) v)).trace) =
      jointPair v v := by
  simp only [successorTerminalBranch, terminalReduced_trace]
  exact appendPairRecovery_afterSUM_complete P M N hM hN v v

/-- All fresh outcomes are kept at their original weights. This
conclusion holds with outcome-dependent residual sets. -/
theorem successorTerminal_sum_eq [Fintype R] [Finite X]
    {J L : Type} [Fintype J] [Fintype L]
    (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1)
    (hN : ∀ a, ∑ l, (N a l)ᴴ * N a l = 1)
    {Q : Type} [Fintype Q] {C : Q → U → ℂ}
    (ψ : R × (Q × Q) → ℂ) (hψ : jointPair (joinKets C C ψ) (joinKets C C ψ) = 1)
    (E : P.Outcome → J → L → Finset I)
    (hc : ∀ a j l, c.Fits (E a j l) C) (hd : ∀ a j l, d.Fits (E a j l) C)
    (v : (R × F) × W → ℂ)
    (hv : ∀ a j l, RecordedPairSpan (E a j l) (joinKets C C ψ)
      (appendPairRecovery (M a j) (N a l) (onPair (P.operator a) v))) :
    (∑ a, ∑ j, ∑ l, successorTerminalBranch i c d (M a j) (N a l)
      (onPair (P.operator a) v)) = jointPair v v • idealOutput (joinKets C C ψ ∘ i) := by
  let : Fintype X := Fintype.ofFinite X
  let ρ := idealOutput (joinKets C C ψ ∘ i)
  have ht : ρ.trace = 1 := by
    dsimp only [ρ]
    rw [idealOutput_trace, hψ]
  have hf (a : P.Outcome) (j : J) (l : L) :
      successorTerminalBranch i c d (M a j) (N a l) (onPair (P.operator a) v) =
        (successorTerminalBranch i c d (M a j) (N a l)
          (onPair (P.operator a) v)).trace • ρ :=
    eq_trace_smul_of_factor ht
      (successorTerminalBranch_factor i c d (M a j) (N a l) (hc a j l) (hd a j l) ψ
        (hv a j l))
  calc
    _ = ∑ a, ∑ j, ∑ l, (successorTerminalBranch i c d (M a j) (N a l)
        (onPair (P.operator a) v)).trace • ρ :=
      sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => hf a j l
    _ = _ := by
      simp only [← sum_smul]
      rw [successorTerminal_sum_trace i c d P M N hM hN]

end Instrument

section Stochastic

variable {A Ω R F S T J L : Type}
  [DecidableEq A] [Fintype A] [Fintype Ω] [Fintype R] [Fintype F]
  [Fintype S] [Fintype T] [Fintype J] [Fintype L]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Draw" => Finset A × Ω

omit [DecidableEq A] [Fintype A] [Fintype Ω] [Fintype R] in
/-- A complete successor run at one draw, including all Kraus
outcomes but without averaging over the shared occurrence law. -/
def successorDrawOutput {X : Type}
    (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (v : (R × F) × W → ℂ) : Matrix X X ℂ :=
  ∑ a, ∑ j, ∑ l, successorTerminalBranch i c d (M a j) (N a l) (onPair (P.operator a) v)

/-- Failure of a support test does not remove a draw from the physical
experiment. The bound charges the actual joint event once, not a
product of probabilities assigned to the two outgoing blocks. -/
theorem successorStochastic_traceNorm_le_event {n : ℕ}
    (law : FTQCLean.FaultRecordLaw A Ω) (i : Fin n ≃ R × W)
    (c d : TerminalBlock I p)
    (P : Draw → NativeKrausPattern (addressedSUM (p := p) order) K)
    (M : (x : Draw) → (P x).Outcome → J → Matrix (S × U) U ℂ)
    (N : (x : Draw) → (P x).Outcome → L → Matrix (T × U) U ℂ)
    (hM : ∀ x a, ∑ j, (M x a j)ᴴ * M x a j = 1)
    (hN : ∀ x a, ∑ l, (N x a l)ᴴ * N x a l = 1)
    (v : (R × F) × W → ℂ) (hv : jointPair v v = 1)
    (ψ : R × W → ℂ) (hψ : jointPair ψ ψ = 1)
    (good : Finset A → Ω → Prop)
    (hgood : ∀ x : Draw, good x.1 x.2 →
      successorDrawOutput i c d (P x) (M x) (N x) v = idealOutput (ψ ∘ i)) :
    traceNorm ((∑ x : Draw, (law.pairWeight x : ℂ) •
      successorDrawOutput i c d (P x) (M x) (N x) v) - idealOutput (ψ ∘ i)) ≤
      2 * law.jointEventMass (fun f o => ¬ good f o) := by
  classical
  let pass := (univ : Finset Draw).filter fun x => good x.1 x.2
  let G (x : Draw) := (law.pairWeight x : ℂ) • successorDrawOutput i c d (P x) (M x) (N x) v
  have ht (x : Draw) : (successorDrawOutput i c d (P x) (M x) (N x) v).trace = 1 := by
    simpa only [successorDrawOutput, trace_sum, hv] using
      successorTerminal_sum_trace i c d (P x) (M x) (N x) (hM x) (hN x) v
  change traceNorm ((∑ x, G x) - idealOutput (ψ ∘ i)) ≤ _
  rw [← law.one_sub_pairWeight good]
  refine recoveryTraceNorm_of_goodEvent univ pass (filter_subset _ _) G ?_
    (idealOutput (ψ ∘ i)) (posSemidef_vecMulVec_self_star (ψ ∘ i))
    ((idealOutput_trace i ψ).trans hψ) ?_ _ ?_
  · intro x _
    have hp : (successorDrawOutput i c d (P x) (M x) (N x) v).PosSemidef :=
      posSemidef_sum _ fun _ _ => posSemidef_sum _ fun _ _ =>
        posSemidef_sum _ fun _ _ => successorTerminalBranch_posSemidef _ _ _ _ _ _
    exact hp.smul (α := ℝ) (law.pairWeight_nonneg x)
  · simp only [G, trace_sum, trace_smul, ht, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, law.sum_pairWeight, Complex.ofReal_one]
  · rw [Complex.ofReal_sum, sum_smul]
    apply sum_congr rfl
    intro x hx
    exact congrArg ((law.pairWeight x : ℂ) • ·) (hgood x (mem_filter.mp hx).2)

end Stochastic

section Physical

variable {A Ω H T₀ J V R F X : Type}
  [DecidableEq A] [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Fintype R] [Fintype F] [Finite X]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order post : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

/-- The fresh terminal footprint depends on the draw; the earlier
input support has already been consumed by the outgoing recoveries. -/
def successorColumns (clock : PairedClock s post ↪ A) (f : Finset A) : Finset I :=
  (incomingMasks clock false f).terminal ∪ (incomingMasks clock true f).terminal

set_option maxHeartbeats 1400000 in
-- Elaborates both shared clock embeddings and dependent native report alphabets.
/-- On a good outgoing draw, run the real marked SUM and both real
noisy recoveries before performing the two clean terminal decoders.
The weight of the previous record is unchanged even though all four
later recovery workspaces and the native Kraus outcomes are summed. -/
theorem ownedSuccessorTerminal_sum_eq
    (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (degree : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα degree y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα degree a.1 a.2) y ≠ 0 →
      y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα degree ψ) (encodedPair α hα degree ψ) = 1)
    {v : (R × F) × W → ℂ} {x : Finset A × Ω}
    (hv : RecordedPairSpan (successorColumns (pipePre clock) x.1) (encodedPair α hα degree ψ) v)
    (hP : ∀ j, P.marked j = true ↔ sumEmbedding (pipePre clock) j ∈ x.1)
    (hx : ¬ PipeBad clock x.1)
    (hc : c.Nominal (polynomialLabelKet α hα degree))
    (hd : d.Nominal (polynomialLabelKet α hα degree))
    (hterminal : (successorColumns (pipePost clock) x.1).card ≤ terminalBudget c d) :
    let f j : Label → Matrix ((Env × Env) × U) U ℂ :=
      ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    (∑ a : P.Outcome, ∑ j : Label, ∑ l : Label,
      successorTerminalBranch i c d (f false j) (f true l) (onPair (P.operator a) v)) =
      jointPair v v • idealOutput (onPair (eval (addressedSUM order))
        (encodedPair α hα degree ψ) ∘ i) := by
  intro f
  let ψ' : R × (ZMod p × ZMod p) → ℂ := fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1))
  have hs : onPair (eval (addressedSUM order)) (encodedPair α hα degree ψ) =
      encodedPair α hα degree ψ' := sum_encodedPair order hn hall α hα degree ψ
  have ht : jointPair (encodedPair α hα degree ψ') (encodedPair α hα degree ψ') = 1 := by
    rw [← hs, idealSUM_jointPair, hψ]
  rw [hs]
  obtain ⟨hc', hd'⟩ := both_fit c d hc hd hterminal
  exact successorTerminal_sum_eq i c d P (fun _ => f false) (fun _ => f true)
    (fun _ => ownedSelectedFamily_complete (M false) (weights false) 0 0 (bX false) (bZ false) x)
    (fun _ => ownedSelectedFamily_complete (M true) (weights true) 0 0 (bX true) (bZ true) x)
    ψ' ht (fun _ _ _ => successorColumns (pipePost clock) x.1)
    (fun _ _ _ => hc') (fun _ _ _ => hd') v
    (fun a j l => pipeGood_encodedHandoff clock M hM weights bX bZ
      α hα degree hdX hdZ hC hFourier hn hall ψ hx hv P hP a j l)

end Physical

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
