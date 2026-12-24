/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.TerminalReadout
import FTQCLean.FT.Location.KrausRecordDeviation
import FTQCLean.FT.Location.TerminalReportNorm

/-!
# Trace norm of a live recovery

The next noisy SUM on a shared recovery output, trace-norm deviations on reference states, and the
readout after two rounds.
-/

open Matrix Finset

/-!
## Two owned recovery rounds with native terminal readout

The first pair of recovery reports may control the scheduled native SUM
instrument. Every completion retains both rounds' work indices.
-/

section

open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

/-- Composition of complete instruments with record-dependent later
outcome alphabets. The initial operation is not normalized by its
selected record weight. -/
theorem recordedOperator_complete {X Y Z S : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [Fintype S] [DecidableEq X]
    {T : S → Type} [∀ s, Fintype (T s)]
    (A : S → Matrix Y X ℂ) (B : ∀ s, T s → Matrix Z Y ℂ)
    (hA : ∑ s, (A s)ᴴ * A s = 1) (hB : ∀ s, ∑ t, (B s t)ᴴ * B s t = 1) :
    (∑ e : Sigma T, (B e.1 e.2 * A e.1)ᴴ * (B e.1 e.2 * A e.1)) = 1 := by
  rw [Fintype.sum_sigma, ← hA]
  apply sum_congr rfl
  intro s _
  calc
    _ = (A s)ᴴ * (∑ t, (B s t)ᴴ * B s t) * A s := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro t _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one]

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

variable {A Ω H T₀ J V R : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I} {K : SUMClock I p pre → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)
local notation "Rec" => (Label × Label × (Env × Env) × (Env × Env))
local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable local instance chainEnv : Fintype Env := inferInstance

noncomputable local instance chainEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance chainLabel : Fintype Label := inferInstance

noncomputable local instance chainWork : Fintype ((Env × Env) × (Env × Env)) := inferInstance

noncomputable local instance chainRight : Fintype (Label × (Env × Env) × (Env × Env)) :=
  inferInstance

noncomputable local instance chainRec : Fintype Rec := inferInstance

/-- The second round carries the actual outcome alphabet of the SUM
selected by the two incoming labels. -/
abbrev chainLaterRecords
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (a : Rec) : Type :=
  (P a.1 a.2.1).Outcome × Rec

noncomputable local instance chainLaterFintype
    (P : Label → Label → NativeKrausPattern (addressedSUM (p := p) pre) K)
    (a : Rec) : Fintype (chainLaterRecords P a) := by
  unfold chainLaterRecords
  infer_instance

omit [DecidableEq I] [Fintype I] in
/-- Contract the logical reference of a coefficient probe against an
arbitrary referenced input, without conjugating or measuring any data. -/
def contractLiveProbe (ψ : R × Q → ℂ) : (Q × W → ℂ) →ₗ[ℂ] (R × W → ℂ) where
  toFun f y := ∑ q : Q, ψ (y.1, q) * f (q, y.2)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext y
    change (∑ q : Q, ψ (y.1, q) * (c * f (q, y.2))) =
      c * ∑ q : Q, ψ (y.1, q) * f (q, y.2)
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Next noisy SUM on a shared live recovery output

The new native SUM is selected by the actual retained prefix record.
The prefix operator is used once. Only fresh recovery histories enter the
suffix; its input support is the physical residual already present at the cut.
-/

section

open scoped BigOperators Matrix

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

variable {A Ω H T₀ J V R F : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance nextEnv : Fintype Env := inferInstance

noncomputable local instance nextEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance nextLabel : Fintype Label := inferInstance

/-- All earlier records stay in the index; their output is not redecoded,
resampled, or applied a second time. -/
def continuedLiveOperator
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (a : F) (t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)) :
    Matrix W W ℂ :=
  successorOperator (P a) (fun _ => N false) (fun _ => N true) t * C a

theorem continuedLiveOperator_complete [Fintype F]
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hC : ∑ a, (C a)ᴴ * C a = 1) (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1) :
    (∑ e : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      (continuedLiveOperator C P N e.1 e.2)ᴴ * continuedLiveOperator C P N e.1 e.2) = 1 :=
  recordedOperator_complete C
    (fun a => successorOperator (P a) (fun _ => N false) (fun _ => N true)) hC
    (fun a => successorOperator_complete (P a) _ _ (fun _ => hN false) (fun _ => hN true))

set_option maxHeartbeats 2400000 in
-- Both recovery schedules and the dependent native outcome family are elaborated here.
/-- On one original draw, charge the preceding residual and the new SUM columns
by union, then use them as the input support of the next two physical recoveries.
The result is another live Pauli span, not a destructive readout. -/
theorem continuedLiveOperator_span [Finite R] {post : List I}
    (clock : (PairedClock b order ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (hdX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hdZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : order.Nodup) (hall : ∀ i, i ∈ order)
    (C : F → Matrix W W ℂ) (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (x : Finset A × Ω)
    (hP : ∀ a i, (P a).marked i = true ↔ sumEmbedding (pipePre clock) i ∈ x.1)
    {D : Finset I}
    (hx : ∀ j, (incomingMasks (pipePost clock) j x.1).InputFits
      (D ∪ sumDrawColumns (pipePre clock) x.1) (s j).ditRadius (s j).phaseRadius)
    (v : R × W → ℂ) (ψ : R × Q → ℂ)
    (hprior : ∀ a, onPair (C a) v ∈
      pairSpan D (encodedPair α hα d ψ))
    (a : F) (t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env)) :
    let N j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    onPair (continuedLiveOperator C P N a t) v ∈
      pairSpan (successorColumns (pipePost clock) x.1)
        (encodedPair α hα d (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) := by
  intro N
  let w : (R × F) × W → ℂ := fun y => onPair (C y.1.2) v (y.1.1, y.2)
  have hw : RecordedPairSpan D (encodedPair α hα d ψ) w := hprior
  have hs := nativeSUM_recordedSpan (P a) D (encodedPair α hα d ψ) hw t.1
  rw [native_columns_from_pairedClock (pipePre clock) x.1 (P a) (hP a),
    sum_encodedPair order hn hall α hα d ψ] at hs
  have hr := appendOwnedRecovery_recordedSpan_of_inputFits (pipePost clock) M hM weights bX bZ
    α hα d hdX hdZ hC hFourier _ hs x t.2.1 t.2.2.1 hx
  have he :
      (fun y : R × W => appendPairRecovery (N false t.2.1) (N true t.2.2.1)
        (onPair ((P a).operator t.1) w) ((y.1, (a, t.2.2.2.1, t.2.2.2.2)), y.2)) =
      onPair (continuedLiveOperator C P N a t) v := by
    funext y
    rw [appendPairRecovery_slice (N false t.2.1) (N true t.2.2.1) _
      a t.2.2.2.1 t.2.2.2.2 y, onPair_recordSlice, continuedLiveOperator, onPair_mul,
      successorOperator_apply]
  rw [← he]
  exact hr (a, t.2.2.2.1, t.2.2.2.2)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Native live recovery on signed reference states

At each retained prefix history the actual outcome-dependent physical SUM
and both noisy recoveries are one complete recorded instrument. Its new
records are kept when computing the reference-extended trace norm, and its
input is the already available live block, not a second run of the prefix.
-/

section

open scoped BigOperators Matrix Kronecker

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveTraceEnv : Fintype Env := inferInstance

noncomputable local instance liveTraceEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance liveTraceLabel : Fintype Label := inferInstance

/-- The matrix used in the trace-norm estimate is the same operation as
the native reference-sliced ket evolution, merely reindexed. -/
theorem referenced_mulVec_eq_onPair {n : ℕ} (e : Fin n ≃ R × W) (M : Matrix W W ℂ)
    (ψ : R × W → ℂ) :
    (referenced e e M) *ᵥ (ψ ∘ e) = (onPair M ψ) ∘ e := by
  let _ : Fintype R := Fintype.ofFinite R
  have hc : (ψ ∘ e) ∘ e.symm = ψ := by
    funext x
    simp
  rw [referenced, Matrix.submatrix_mulVec_equiv, hc, onPair_eq_tensor]

variable [Fintype F]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Comparing native recovery continuations on a retained record

Actual and comparison recoveries share a physical SUM and aligned raw
outcome labels. The amplitude Gram estimate has to be proved from the
chosen noise model; this module exposes it as a condition, not a conclusion.
-/

section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveDeviationEnv : Fintype Env := inferInstance

noncomputable local instance liveDeviationEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance liveDeviationLabel : Fintype Label := inferInstance

variable [Fintype F]

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Signed trace-norm error of the native classical reader

This compares two readers on the same true word and reference input.
Changing the quantum state *before* destructive measurement is a separate
physical deviation. The ideal reader decodes the observed true word with no
classical corruption, even when that word is outside the correction radius.
-/

section

open scoped BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open TerminalReportNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- The noiseless classical report kernel at the same native reader. -/
def cleanPairReport : PairReportKernel (p := p) (∅ : Finset I) where
  weight raw report := if raw = report then 1 else 0
  nonneg raw report := by split <;> norm_num
  complete raw := by
    classical
    rw [sum_eq_single raw]
    · simp
    · intro report _ h
      simp [Ne.symm h]
    · simp
  support raw report h j := by
    classical
    have he : raw = report := by
      by_contra hn
      simp [hn] at h
    subst report
    intro i hi
    simp [RecoveryFaultSets.wordSupport] at hi

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end
