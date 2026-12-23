/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SharedPairedHandoff

/-!
# Moving a clean decoder past a native noisy SUM

The incoming record can contain a bad prefix, but only its certified
correctable boundary sector is covered. The outgoing SUM's new outcome
must be summed, not identified with an outcome of the early decoder.
Every earlier classical record can be tested separately, at its original
weight. Unmeasured registers in one outcome remain coherent.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open Matrix Finset RepeatedExtraction RecoveryFaultSets JointExtractionFault
open JointPhaseExtractionFault AddressedFaultSupport

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Env" => OtherPorts I p
local notation "Cket" => polynomialLabelKet

noncomputable local instance movementEnv : Fintype Env := inferInstance
noncomputable local instance movementEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

/-- Bring a proportional decomposition to an exact statement at the
original trace. No division by the input branch weight is used. -/
theorem eq_trace_smul_of_factor {X : Type} [Fintype X]
    {M ρ : Matrix X X ℂ} (hρ : ρ.trace = 1)
    (h : ∃ z : ℂ, M = z • ρ) :
    M = M.trace • ρ := by
  obtain ⟨z, rfl⟩ := h
  rw [trace_smul, hρ, smul_eq_mul, mul_one]

/-- A complete instrument need not preserve each branch trace. If all its
branches have a common output direction, however, the total depends only
on their total trace. -/
theorem sum_eq_trace_smul_of_factors {X K : Type} [Fintype X] [Fintype K]
    (M : K → Matrix X X ℂ) (ρ : Matrix X X ℂ) (hρ : ρ.trace = 1)
    (h : ∀ k, ∃ z : ℂ, M k = z • ρ) :
    (∑ k, M k) = (∑ k, (M k).trace) • ρ := by
  rw [sum_smul]
  exact sum_congr rfl fun k _ => eq_trace_smul_of_factor hρ (h k)

section Forward

variable {R X F : Type} [Fintype F]

local notation "E₄" => ((Env × Env) × (Env × Env))

/-- Execute both clean native recoveries before a following system map,
still retaining the old record and both recovery workspaces. -/
def terminalForwardReduced (i : X ≃ R × W) (c d : TerminalBlock I p)
    (G : Matrix W W ℂ) (v : (R × F) × W → ℂ) : Matrix X X ℂ :=
  recoveryReduced fun x (e : F × E₄) =>
    onPair G (applyLocalPair c.matrix d.matrix v) ((((i x).1, e.1), e.2), (i x).2)

/-- Factoring the actual early recovery once gives the identical old
branch coefficient before and after a later system operation. In
particular, it does not dephase a retained workspace slice before applying
that operation. -/
theorem terminalForward_sharedFactor (i : X ≃ R × W) (c d : TerminalBlock I p)
    (G : Matrix W W ℂ) {Q : Type} [Fintype Q] {C : Q → U → ℂ} {D : Finset I}
    (hc : c.Fits D C) (hd : d.Fits D C) (ψ : R × (Q × Q) → ℂ)
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan D (joinKets C C ψ) v) :
    ∃ z : ℂ,
      terminalReduced i c d v = z • idealOutput (joinKets C C ψ ∘ i) ∧
      terminalForwardReduced i c d G v = z • idealOutput (onPair G (joinKets C C ψ) ∘ i) := by
  obtain ⟨η, hη⟩ := localTerminals_correctRecordedSpan
    (c.certificate hc) (d.certificate hd) Subset.rfl Subset.rfl ψ hv
  let e (w : F × E₄) := η w.1 w.2
  refine ⟨∑ w, e w * star (e w), ?_, ?_⟩
  · have he (x : X) (w : F × E₄) :
        applyLocalPair c.matrix d.matrix v ((((i x).1, w.1), w.2), (i x).2) =
          joinKets C C ψ (i x) * e w := hη (i x).1 w.1 w.2.1 w.2.2 (i x).2
    simp only [terminalReduced, he]
    exact recoveryReduced_factor _ e
  · have hG (x : X) (w : F × E₄) :
        onPair G (applyLocalPair c.matrix d.matrix v) ((((i x).1, w.1), w.2), (i x).2) =
          onPair G (joinKets C C ψ) (i x) * e w := by
      change (∑ u, G (i x).2 u *
        applyLocalPair c.matrix d.matrix v ((((i x).1, w.1), w.2), u)) =
        (∑ u, G (i x).2 u * joinKets C C ψ ((i x).1, u)) * e w
      simp only [hη, sum_mul, mul_assoc, e]
    simp only [terminalForwardReduced, hG]
    exact recoveryReduced_factor _ e

theorem terminalForward_eq_ideal_of_record [Fintype R] [Finite X]
    (i : X ≃ R × W) (c d : TerminalBlock I p) (G : Matrix W W ℂ)
    {Q : Type} [Fintype Q] {C : Q → U → ℂ} {D : Finset I}
    (hc : c.Fits D C) (hd : d.Fits D C) (ψ : R × (Q × Q) → ℂ)
    (hψ : jointPair (joinKets C C ψ) (joinKets C C ψ) = 1)
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan D (joinKets C C ψ) v) :
    terminalForwardReduced i c d G v =
      jointPair v v • idealOutput (onPair G (joinKets C C ψ) ∘ i) := by
  obtain ⟨z, h₀, h₁⟩ := terminalForward_sharedFactor i c d G hc hd ψ hv
  let : Fintype X := Fintype.ofFinite X
  have h := congrArg Matrix.trace h₀
  rw [terminalReduced_trace, trace_smul, idealOutput_trace, hψ, smul_eq_mul, mul_one] at h
  rwa [← h] at h₁

end Forward

section Native

variable {R X F : Type} [Fintype R] [Fintype F]
  {order : List I} {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]

/-- One selected noisy native SUM, followed by the actual terminal
recovery on both blocks. The old workspace is not removed before SUM. -/
def nativeTerminalBranch (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (v : (R × F) × W → ℂ) (k : P.Outcome) : Matrix X X ℂ :=
  terminalReduced i c d (onPair (P.operator k) v)

omit [Fintype R] in
theorem nativeTerminalBranch_posSemidef (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (v : (R × F) × W → ℂ) (k : P.Outcome) :
    (nativeTerminalBranch i c d P v k).PosSemidef :=
  terminalReduced_posSemidef _ _ _ _

/-- The whole native noisy gate, not a selected outcome, preserves the
weight of this old recovery record. -/
theorem nativeTerminalBranch_sum_trace [Fintype X] (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (v : (R × F) × W → ℂ) :
    (∑ k, (nativeTerminalBranch i c d P v k).trace) = jointPair v v := by
  simp only [nativeTerminalBranch, terminalReduced_trace]
  exact nativeSUM_jointPair P v v

set_option maxHeartbeats 1400000 in
-- Elaborating the dependent native Outcome and the code labels.
omit [Fintype R] in
/-- For a certified incoming branch the actual late decoder removes
noise from a selected SUM outcome. The scalar can depend on the outcome
and on coherent interference in the incoming record. -/
theorem nativeTerminalBranch_factor [Finite R] (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (α : U) (hα : ∀ x, α x ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (ha : ∀ x, x ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ) (D : Finset I)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan D (encodedPair α hα degree ψ) v)
    (k : P.Outcome) :
    ∃ z : ℂ, nativeTerminalBranch i c d P v k = z • idealOutput
      (encodedPair α hα degree (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))) ∘ i) := by
  let ψ' : R × (ZMod p × ZMod p) → ℂ := fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))
  let out : (R × F) × W → ℂ := onPair (P.operator k) v
  have hs : RecordedPairSpan (D ∪ nativeSUMColumns P) (encodedPair α hα degree ψ') out := by
    have h := nativeSUM_recordedSpan P D (encodedPair α hα degree ψ) hv k
    rw [sum_encodedPair order hn ha α hα degree ψ] at h
    exact h
  change ∃ z : ℂ, terminalReduced i c d out = z • idealOutput (encodedPair α hα degree ψ' ∘ i)
  exact terminalReduced_factor i c d hc hd ψ' hs

/-- The late decoder implemented after a complete native noisy SUM
gives the same referenced density as an ideal logical SUM, times the
weight of the already selected old physical record. This neither
postselects on the new outcome nor assumes the two records independent. -/
theorem nativeTerminal_sum_eq_ideal_of_record [Finite X] (i : X ≃ R × W) (c d : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (α : U) (hα : ∀ x, α x ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (ha : ∀ x, x ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα degree ψ) (encodedPair α hα degree ψ) = 1)
    (D : Finset I)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan D (encodedPair α hα degree ψ) v) :
    (∑ k, nativeTerminalBranch i c d P v k) = jointPair v v •
      idealOutput (onPair (eval (addressedSUM order)) (encodedPair α hα degree ψ) ∘ i) := by
  let : Fintype X := Fintype.ofFinite X
  let ρ := idealOutput
    (onPair (eval (addressedSUM order)) (encodedPair α hα degree ψ) ∘ i)
  have ht : ρ.trace = 1 := by
    dsimp only [ρ]
    rw [idealOutput_trace, idealSUM_jointPair, hψ]
  rw [← nativeTerminalBranch_sum_trace i c d P]
  apply sum_eq_trace_smul_of_factors _ ρ ht
  intro k
  dsimp only [ρ]
  rw [sum_encodedPair order hn ha α hα degree ψ]
  exact nativeTerminalBranch_factor i c d P α hα degree hn ha ψ D hc hd hv k

/-- Exact replacement at a certified boundary: decoding both blocks
early and applying the ideal gate equals allowing the actual noisy gate
to run and decoding late. The comparison includes the reference and the
unconditional weight of the old record. It makes no claim for a boundary
whose remaining support cannot be corrected by the replacement decoder. -/
theorem moveTerminal_past_nativeSUM [Finite X] (i : X ≃ R × W)
    (c₀ d₀ c₁ d₁ : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (α : U) (hα : ∀ x, α x ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (ha : ∀ x, x ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα degree ψ) (encodedPair α hα degree ψ) = 1)
    (D : Finset I)
    (hc₀ : c₀.Fits D (Cket α hα degree)) (hd₀ : d₀.Fits D (Cket α hα degree))
    (hc₁ : c₁.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    (hd₁ : d₁.Fits (D ∪ nativeSUMColumns P) (Cket α hα degree))
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan D (encodedPair α hα degree ψ) v) :
    (∑ k, nativeTerminalBranch i c₁ d₁ P v k) =
      terminalForwardReduced i c₀ d₀ (eval (addressedSUM order)) v := by
  rw [nativeTerminal_sum_eq_ideal_of_record i c₁ d₁ P α hα degree hn ha ψ hψ D hc₁ hd₁ hv]
  exact (terminalForward_eq_ideal_of_record i c₀ d₀ _ hc₀ hd₀ ψ hψ hv).symm

section SharedClock

variable {a b c : Bool → OwnedRecovery.NativeSchedule I p} {l n : List I}
  {A : Type} [DecidableEq A]

local notation "Clock" => PairedClock a l ⊕ (PairedClock b order ⊕ PairedClock c n)

/-- The exact residual columns retained at the actual incoming-to-SUM
interface of the shared stage. No earlier correction is run a second time. -/
def sharedTerminalColumns (clock : Clock ↪ A) (f : Finset A) : Finset I :=
  (incomingMasks (pipePost (firstWindow clock)) false f).terminal ∪
    (incomingMasks (pipePost (firstWindow clock)) true f).terminal

theorem sharedTerminalColumns_eq_later (clock : Clock ↪ A) (f : Finset A) :
    sharedTerminalColumns clock f =
      (incomingMasks (pipePre (secondWindow clock)) false f).terminal ∪
        (incomingMasks (pipePre (secondWindow clock)) true f).terminal := by
  simp only [sharedTerminalColumns, sharedMasks_eq]

/-- Replacement with the physically shared clock, using the original
draw to count new SUM faults. The two window views cannot choose
different copies of these faults. An earlier bad-rectangle rule must
still provide the incoming recorded-span witness; a count on the
truncated first window alone does not supply it. -/
theorem moveTerminal_at_sharedStage [Finite X] (i : X ≃ R × W) (clock : Clock ↪ A) (f : Finset A)
    (c₀ d₀ c₁ d₁ : TerminalBlock I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hP : ∀ j, P.marked j = true ↔ sumEmbedding (pipePre (secondWindow clock)) j ∈ f)
    (α : U) (hα : ∀ x, α x ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (ha : ∀ x, x ∈ order)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hψ : jointPair (encodedPair α hα degree ψ) (encodedPair α hα degree ψ) = 1)
    (hc₀ : c₀.Fits (sharedTerminalColumns clock f) (Cket α hα degree))
    (hd₀ : d₀.Fits (sharedTerminalColumns clock f) (Cket α hα degree))
    (hc₁ : c₁.Fits (sharedTerminalColumns clock f ∪
      sumDrawColumns (pipePre (secondWindow clock)) f) (Cket α hα degree))
    (hd₁ : d₁.Fits (sharedTerminalColumns clock f ∪
      sumDrawColumns (pipePre (secondWindow clock)) f) (Cket α hα degree))
    {v : (R × F) × W → ℂ} (hv : RecordedPairSpan (sharedTerminalColumns clock f)
      (encodedPair α hα degree ψ) v) :
    (∑ k, nativeTerminalBranch i c₁ d₁ P v k) =
      terminalForwardReduced i c₀ d₀ (eval (addressedSUM order)) v := by
  have h := native_columns_from_pairedClock (pipePre (secondWindow clock)) f P hP
  exact moveTerminal_past_nativeSUM i c₀ d₀ c₁ d₁ P α hα degree hn ha ψ hψ _
    hc₀ hd₀ (by rwa [h]) (by rwa [h]) hv

end SharedClock

/-- The record replacement also holds after a later classical decision
based on an old draw/record. Both the incoming ket and the new native
replacement pattern can depend on that record. The continuation cannot
depend on a discarded new SUM outcome: that outcome is summed first. -/
theorem moveTerminal_after_oldRecord [Finite X] {L Y : Type}
    (i : X ≃ R × W) (c₀ d₀ c₁ d₁ : TerminalBlock I p)
    (records : Finset L) (P : L → NativeKrausPattern (addressedSUM (p := p) order) K)
    (v : L → (R × F) × W → ℂ) (weight : L → ℂ)
    (continueWith : L → (Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ))
    (α : U) (hα : ∀ x, α x ≠ 0) (degree : ℕ)
    (hn : order.Nodup) (ha : ∀ x, x ∈ order)
    (ψ : L → R × (ZMod p × ZMod p) → ℂ) (D : L → Finset I)
    (hψ : ∀ j ∈ records, jointPair (encodedPair α hα degree (ψ j))
      (encodedPair α hα degree (ψ j)) = 1)
    (hc₀ : ∀ j ∈ records, c₀.Fits (D j) (Cket α hα degree))
    (hd₀ : ∀ j ∈ records, d₀.Fits (D j) (Cket α hα degree))
    (hc₁ : ∀ j ∈ records, c₁.Fits (D j ∪ nativeSUMColumns (P j)) (Cket α hα degree))
    (hd₁ : ∀ j ∈ records, d₁.Fits (D j ∪ nativeSUMColumns (P j)) (Cket α hα degree))
    (hv : ∀ j ∈ records, RecordedPairSpan (D j) (encodedPair α hα degree (ψ j)) (v j)) :
    (∑ j ∈ records, weight j • continueWith j
      (∑ k, nativeTerminalBranch i c₁ d₁ (P j) (v j) k)) =
      ∑ j ∈ records, weight j • continueWith j
        (terminalForwardReduced i c₀ d₀ (eval (addressedSUM order)) (v j)) := by
  apply sum_congr rfl
  intro j hj
  rw [moveTerminal_past_nativeSUM i c₀ d₀ c₁ d₁ (P j) α hα degree hn ha (ψ j) (hψ j hj)
    (D j) (hc₀ j hj) (hd₀ j hj) (hc₁ j hj) (hd₁ j hj) (hv j hj)]

end Native

section Guard

/-- An unaccounted control shift changes the target; a decoder replacement
that silently discards that late residual cannot use a footprint excluding
its column. Here the source-level word has no target shift at that column. -/
theorem controlShift_forces_target_column (order : List I) (hn : order.Nodup)
    (ha : ∀ j, j ∈ order) (P : QuditPauli p (Wire I)) (i : I)
    (ht : P.x (some (), i) = 0) (hc : P.x (none, i) ≠ 0)
    (D : Finset I) (hs : (propagate order P).support ⊆ region D) : i ∈ D := by
  have hx := (complete_components order hn ha P i).1
  rw [ht, zero_add] at hx
  apply (mem_region D (some (), i)).mp
  apply hs
  exact GenPauli.mem_support.mpr (Or.inl (by rwa [hx]))

end Guard

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
