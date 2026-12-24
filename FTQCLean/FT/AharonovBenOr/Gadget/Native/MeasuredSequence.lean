/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.ScheduleEvaluation
import FTQCLean.Quantum.Channel.Operations
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.QuantumOutput

/-!
# Measured sequences of native rectangles

The rectangle with leading correction, its measurement ports, and the accuracy of an adaptive
sequence of such rectangles.
-/

open Matrix Finset

/-!
## From a physical occurrence table to complete native recovery histories

The replacement data have no flags. Each of the four gate lists reads
its marks from one physical set. Clean gates have singleton outcomes,
so both the label alphabets and all Kraus matrices may depend on the draw.
The internal record contains four concrete histories, with no free
assertion about the logical action of a recovery.
-/

namespace FTQCLean.AharonovBenOr

open ManyBody AddressedFaultSupport

noncomputable section

section Replacements

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Physical operations available at marked occurrences, with exactly
the ports of their scheduled locations. -/
structure Replacements (gs : List (AddressedFaultSupport.Gate X)) where
  label : Fin gs.length → Type
  [finite : ∀ i, Fintype (label i)]
  op : (i : Fin gs.length) → label i → Matrix (Config X) (Config X) ℂ
  supported : ∀ i a, op i a ∈ ManyBody.supportedOperators X gs[i].ports
  complete : ∀ i, ∑ a, (op i a)ᴴ * op i a = 1

attribute [instance] Replacements.finite

variable {gs : List (AddressedFaultSupport.Gate X)} {A : Type} [DecidableEq A]

def Replacements.realize (d : Replacements gs) (tag : Fin gs.length → A) (F : Finset A) :
    NativeKrausPattern gs d.label :=
  NativeKrausPattern.fromDraw tag F d.op d.supported (fun i _ => d.complete i)

@[simp] theorem Replacements.marked (d : Replacements gs) (tag : Fin gs.length → A)
    (F : Finset A) (i : Fin gs.length) :
    (d.realize tag F).marked i = true ↔ tag i ∈ F :=
  NativeKrausPattern.fromDraw_marked _ _ _ _ _ _

/-- A legal test fault at every location is to skip that location. -/
def Replacements.omitAll (gs : List (AddressedFaultSupport.Gate X)) : Replacements gs where
  label _ := Unit
  op _ _ := 1
  supported _ _ := one_mem _
  complete _ := by simp

end Replacements

namespace TwoBlockSumBoundary

open RepeatedExtraction RecoveryFaultSets RecoveryLaneFault JointExtractionFault
open JointPhaseExtractionFault RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "Env" => OtherPorts I p
local notation "RawPair" => (Raw I p × Raw I p)

noncomputable local instance envDraw : Fintype Env := inferInstance

noncomputable local instance pairEnvDraw : Fintype (Env × Env) := inferInstance

/-- Native copy interactions and per-site tails (including the listed
waits) for both the dit and weighted-Fourier syndrome. -/
structure FrontDevices (v : OwnedRecovery.NativeSchedule I p) where
  dx : Replacements (addressedExtraction (p := p) v.ditSchedule.visits)
  tx : Replacements (tailWithWaits v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits)
  dz : Replacements (addressedExtraction (p := p) v.phaseSchedule.visits)
  tz : Replacements (tailWithWaits v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits)

def FrontDevices.skip (v : OwnedRecovery.NativeSchedule I p) : FrontDevices v :=
  ⟨.omitAll _, .omitAll _, .omitAll _, .omitAll _⟩

/-- Internal representation for a *fixed* physical draw. The alphabets
are local to that draw, with no requirement to pad clean histories to
the cardinality of a noisy instrument. -/
structure DrawFront (v : OwnedRecovery.NativeSchedule I p) (masks : RecoveryMasks I) where
  X : Type
  T : Type
  Z : Type
  V : Type
  [finX : Fintype X]
  [finT : Fintype T]
  [finZ : Fintype Z]
  [finV : Fintype V]
  physical : OwnedRecoveryInstrument v Unit Unit X T Z V
  exactMasks : ∀ (a : X × T) (b : Z × V),
    historyMasks (physical.ditExtract (∅, ()) a.1) (physical.ditTail (∅, ()) a.2)
      (physical.phaseExtract (∅, ()) a b.1) (physical.phaseTail (∅, ()) a b.2) = masks

attribute [instance] DrawFront.finX DrawFront.finT DrawFront.finZ DrawFront.finV

variable {A : Type} [DecidableEq A] {s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I}

set_option maxHeartbeats 1000000 in
-- All four dependent lists are specialized at their original schedule.
/-- Build the four native histories from scratch and discharge their
ledger equality with the actual clock. No matching-draw premise. -/
def realizeFront (clock : PairedClock s order ↪ A) (j : Bool)
    (d : FrontDevices (s j)) (F : Finset A) :
    DrawFront (s j) (incomingMasks clock j F) := by
  let tag := (pairedIncoming clock).tag j
  let DX := d.dx.realize (fun i => tag (.inl i)) F
  let TX := d.tx.realize (fun i => tag (.inr (.inl i))) F
  let DZ := d.dz.realize (fun i => tag (.inr (.inr (.inl i)))) F
  let TZ := d.tz.realize (fun i => tag (.inr (.inr (.inr i)))) F
  let M : OwnedRecoveryInstrument (s j) Unit Unit DX.Outcome TX.Outcome DZ.Outcome TZ.Outcome :=
    { ditExtract := fun _ => NativeKrausPattern.extractionHistory DX
      ditTail := fun _ => NativeKrausPattern.tailHistory TX
      phaseExtract := fun _ _ => NativeKrausPattern.extractionHistory DZ
      phaseTail := fun _ _ => NativeKrausPattern.tailHistory TZ
      ditExtract_complete := fun _ => DX.operator_complete
      ditTail_complete := fun _ => TX.operator_complete
      phaseExtract_complete := fun _ _ => DZ.operator_complete
      phaseTail_complete := fun _ _ => TZ.operator_complete }
  refine ⟨DX.Outcome, TX.Outcome, DZ.Outcome, TZ.Outcome, M, ?_⟩
  intro a b
  exact nativeMasks_of_ownedMarks s (incomingEmbedding clock) j F DX TX DZ TZ
    (d.dx.marked _ _) (d.tx.marked _ _) (d.dz.marked _ _) (d.tz.marked _ _) a.1 a.2 b.1 b.2

namespace DrawFront

variable {v : OwnedRecovery.NativeSchedule I p} {masks : RecoveryMasks I}
  (d : DrawFront v masks)

abbrev Label := (d.X × d.T) × (d.Z × d.V) × RawPair

/-- All raw dit and phase records are kept in the Kraus label. -/
def op (weights : I → (ZMod p)ˣ) (e z : U) (l : d.Label) : Matrix ((Env × Env) × U) U ℂ :=
  ownedSelectedFamily d.physical weights e z 0 0 (∅, ()) l

theorem complete (weights : I → (ZMod p)ˣ) :
    ∑ l, (d.op weights 0 0 l)ᴴ * d.op weights 0 0 l = 1 :=
  ownedSelectedFamily_complete d.physical weights 0 0 0 0 (∅, ())

theorem mul_weyl (weights : I → (ZMod p)ˣ) (e z : U) (l : d.Label) :
    d.op weights 0 0 l * QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I) =
      d.op weights e z l :=
  selectedRecoveryMatrix_mul_weyl (d.physical.ditExtract (∅, ()) l.1.1)
    (d.physical.ditTail (∅, ()) l.1.2) (d.physical.phaseExtract (∅, ()) l.1 l.2.1.1)
    (d.physical.phaseTail (∅, ()) l.1 l.2.1.2) weights e z 0 0 l.2.2.1 l.2.2.2

/-- Actual selected histories correct a supported Pauli input up to
the terminal fault columns. Phase and dit radii need only cover the
incoming support together with the relevant earlier fresh faults. -/
theorem response {Q : Type} (weights : I → (ZMod p)ˣ) (e z : U) {D : Finset I}
    (he : wordSupport e ⊆ D) (hz : wordSupport z ⊆ D)
    (hdX : ((2 * v.ditRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (v.ditCode : Set U))
    (hdZ : ((2 * v.phaseRadius + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (v.phaseCode : Set U))
    (C : Q → U → ℂ) (hC : ∀ y : Q × U, C y.1 y.2 ≠ 0 → y.2 ∈ v.ditCode)
    (hFourier : ∀ y : Q × U,
      wordAction (weightedFourierCircuit p weights).op (fun x => C x.1 x.2) y ≠ 0 →
        y.2 ∈ v.phaseCode)
    (hf : masks.InputFits D v.ditRadius v.phaseRadius) (l : d.Label) :
    Nonempty (LocalResponse Q (Env × Env) (SupportedLabels (p := p) masks.terminal)
      masks.terminal C (d.op weights e z l)) := by
  have hh := d.exactMasks l.1 l.2.1
  rw [← hh] at hf
  rw [← congrArg RecoveryMasks.terminal hh]
  exact selectedRecovery_localResponse (d.physical.ditExtract (∅, ()) l.1.1)
    (d.physical.ditTail (∅, ()) l.1.2) (d.physical.phaseExtract (∅, ()) l.1 l.2.1.1)
    (d.physical.phaseTail (∅, ()) l.1 l.2.1.2) weights e z 0 0 l.2.2.1 l.2.2.2
    (hf.ditBudget he) hdX (hf.phaseBudget_le hz) hdZ C hC hFourier

end DrawFront

end TwoBlockSumBoundary

end

end FTQCLean.AharonovBenOr

/-!
## Concrete frame for the native polynomial rectangle

The two syndrome spaces are the degree d and degree 2d polynomial
evaluation codes at 3d+1 distinct nonzero coordinates. Distances,
weighted-Fourier support and the required incoming headroom are derived
from these data. Every copy and private lane is visited exactly once.
-/

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction RecoveryFaultSets RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault

noncomputable section

/-- All repeated syndrome targets and all private correction lanes. -/
def fullSchedule (I : Type) [Fintype I] : Schedule I where
  visits := (univ : Finset (I × I)).toList
  visits_nodup := nodup_toList _
  all_visits _ := mem_toList.mpr (mem_univ _)
  order := (univ : Finset I).toList
  order_nodup := nodup_toList _
  all_lanes _ := mem_toList.mpr (mem_univ _)

/-- Parameters for two live polynomial blocks, with an explicit one-round
fault budget. There are no logical-correctness or noise fields. -/
structure PolynomialFrame (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] where
  points : I → ZMod p
  inj : Function.Injective points
  nz : ∀ i, points i ≠ 0
  degree : ℕ
  length : Fintype.card I = 3 * degree + 1
  budget : ℕ
  room : 4 * budget ≤ degree

namespace PolynomialFrame

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "U" => RepeatedExtraction.Word I p

def weights [DecidableEq I] : I → (ZMod p)ˣ := polynomialFourierWeights p f.points f.inj f.nz

theorem dit_dist :
    ((2 * (2 * f.budget) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon f.points (f.degree + 1) : Set U) := by
  rw [(NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances
    f.points f.inj f.degree f.length).1]
  exact_mod_cast show 2 * (2 * f.budget) + 1 ≤ 2 * f.degree + 1 by
    have := f.room
    omega

theorem phase_dist :
    ((2 * (2 * f.budget) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon f.points (2 * f.degree + 1) : Set U) := by
  rw [(NativeFlaggedSUM.FeedbackPlan.polynomial_twoSUM_distances
    f.points f.inj f.degree f.length).2]
  exact_mod_cast show 2 * (2 * f.budget) + 1 ≤ f.degree + 1 by
    have := f.room
    omega

theorem dit_support (y : ZMod p × U)
    (hy : polynomialLabelKet f.points f.nz f.degree y.1 y.2 ≠ 0) :
    y.2 ∈ reedSolomon f.points (f.degree + 1) := by
  let ψ : ZMod p × ZMod p → ℂ := fun z => if z.1 = z.2 then 1 else 0
  apply polynomialJointKet_support f.points f.nz f.degree ψ y
  simpa [polynomialJointKet, ψ] using hy

variable [DecidableEq I]

theorem phase_support (y : ZMod p × U)
    (hy : wordAction (weightedFourierCircuit p f.weights).op
      (fun a => polynomialLabelKet f.points f.nz f.degree a.1 a.2) y ≠ 0) :
    y.2 ∈ reedSolomon f.points (2 * f.degree + 1) := by
  classical
  by_contra hn
  apply hy
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  have hlen : Fintype.card I - f.degree = 2 * f.degree + 1 := by rw [f.length]; omega
  change (weightedFourierCircuit p (polynomialFourierWeights p f.points f.inj f.nz)).op.mulVec
    (polynomialLabelKet f.points f.nz f.degree y.1) y.2 = 0
  rw [polynomialFourier_labelKet_apply f.points f.inj f.nz hd, hlen, ite_eq_right hn]

/-- Wait ports, if present, are declared separately for each block and
each frame. They occupy physical locations on the same ledger. -/
abbrev Waits (I : Type) [Fintype I] (p : ℕ) [NeZero p] :=
  Bool → Bool → List (PrivateReports.Site I p)

def schedule (w : Waits I p) (j : Bool) : OwnedRecovery.NativeSchedule I p where
  ditCode := reedSolomon f.points (f.degree + 1)
  phaseCode := reedSolomon f.points (2 * f.degree + 1)
  ditRadius := 2 * f.budget
  phaseRadius := 2 * f.budget
  ditSchedule := fullSchedule I
  phaseSchedule := fullSchedule I
  ditWaits := w j false
  phaseWaits := w j true
  ditInput := ∅
  phaseInput := ∅

abbrev Clock (w : Waits I p) := PairedClock (f.schedule w) (fullSchedule I).order

/-- Only headroom and the two local cardinalities are required.
The nominal input fields of the schedule are not used in this test. -/
theorem fits {A : Type} [DecidableEq A] (w : Waits I p) (clock : f.Clock w ↪ A)
    (F : Finset A) {D : Finset I} (hd : D.card ≤ f.budget)
    (hf : (localDraw clock F).card ≤ f.budget) (j : Bool) :
    (incomingMasks clock j F).InputFits D (2 * f.budget) (2 * f.budget) :=
  inputFits_of_draw clock F hd hf (fun _ => le_rfl) (fun _ => le_rfl) j

end PolynomialFrame

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Leading recovery followed by transversal SUM

This is a live two-block rectangle with the order used in SIAM §7.3.
Fresh syndrome targets and the Fourier changes of frame are still ideal
here. Every addressed extraction, private-tail operation, listed wait
and SUM occurrence has its own arbitrary complete replacement family.
The calculation acts on the entire incoming Pauli span with an untouched
reference, and gives a new span determined by the fresh occurrences alone.
-/

section

open RepeatedExtraction RecoveryFaultSets RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "Env" => OtherPorts I p
local notation "Work" => (Env × Env)

noncomputable local instance leadEnv : Fintype Env := inferInstance

noncomputable local instance leadWork : Fintype Work := inferInstance

noncomputable local instance leadBoth : Fintype (Work × Work) := inferInstance

abbrev Pair {m : Bool → RecoveryMasks I} (d : ∀ j, DrawFront (f.schedule w j) (m j)) :=
  (d false).Label × (d true).Label × Work × Work

variable {m : Bool → RecoveryMasks I}

local instance leadLabel {v : OwnedRecovery.NativeSchedule I p}
    {M : RecoveryMasks I} (d : DrawFront v M) : Fintype d.Label :=
  inferInstanceAs (Fintype ((d.X × d.T) × (d.Z × d.V) × (Raw I p × Raw I p)))

def pair (d : ∀ j, DrawFront (f.schedule w j) (m j)) : KrausFamily W W :=
  ⟨f.Pair d, fun a => pairRecoveryOperator ((d false).op f.weights 0 0 a.1)
    ((d true).op f.weights 0 0 a.2.1) a.2.2.1 a.2.2.2⟩

theorem pair_tp (d : ∀ j, DrawFront (f.schedule w j) (m j)) :
    (f.pair d).IsTP :=
  pairRecoveryOperator_complete _ _ ((d false).complete f.weights) ((d true).complete f.weights)

abbrev code (ψ : R × Q → ℂ) := encodedPair f.points f.nz f.degree ψ

set_option maxHeartbeats 1200000 in
-- Instantiate both coherent local responses at the concrete polynomial code.
/-- The two incoming recoveries on an arbitrary live reference. -/
theorem pair_span (d : ∀ j, DrawFront (f.schedule w j) (m j)) (a : (f.pair d).Index)
    {D : Finset I} (hfit : ∀ j, (m j).InputFits D (2 * f.budget) (2 * f.budget))
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair ((f.pair d).op a) u ∈
      pairSpan ((m false).terminal ∪ (m true).terminal) (f.code ψ) := by
  let L := (d false).op f.weights 0 0 a.1
  let N := (d true).op f.weights 0 0 a.2.1
  let v : (R × Unit) × W → ℂ := fun y => u (y.1.1, y.2)
  have hv : RecordedPairSpan D (f.code ψ) v := fun _ => hu
  have hre : RecordedPairSpan ((m false).terminal ∪ (m true).terminal) (f.code ψ)
      (appendPairRecovery L N v) := by
    apply appendPairRecovery_recordedSpan _ _ hv
    apply applyLocalPair_spanGenerator
    intro x z y t hx hz hy ht
    dsimp only [L, N]
    rw [DrawFront.mul_weyl, DrawFront.mul_weyl]
    have hl := (d false).response f.weights x z hx hz f.dit_dist f.phase_dist
      (polynomialLabelKet f.points f.nz f.degree) f.dit_support f.phase_support (hfit false) a.1
    have hr := (d true).response f.weights y t hy ht f.dit_dist f.phase_dist
      (polynomialLabelKet f.points f.nz f.degree) f.dit_support f.phase_support (hfit true) a.2.1
    exact pairedSpan_of_ownedResponses f.points f.nz f.degree hl hr ψ
  have he : onPair ((f.pair d).op a) u =
      fun y => appendPairRecovery L N v ((y.1, ((), a.2.2)), y.2) := by
    funext y
    exact pairRecoveryOperator_onPair L N a.2.2.1 a.2.2.2 u y.1 y.2
  rw [he]
  exact hre ((), a.2.2)

/-- The only choices made by the noise at one rectangle. All alphabets
are allowed to vary with the global draw and with the preceding record. -/
structure Devices (w : Waits I p) where
  front : ∀ j, FrontDevices (f.schedule w j)
  gate : Replacements (addressedSUM (p := p) (fullSchedule I).order)

def skip (w : Waits I p) : f.Devices w :=
  ⟨fun _ => .skip _, .omitAll _⟩

variable (clock : f.Clock w ↪ A) (F : Finset A) (d : f.Devices w)

def front (j : Bool) : DrawFront (f.schedule w j) (incomingMasks clock j F) :=
  realizeFront clock j (d.front j) F

def transversal := d.gate.realize (sumEmbedding clock) F

/-- All recovery records, work slices and actual gate outcomes are
retained as separate Kraus labels. -/
def rectangle : KrausFamily W W :=
  let P := f.transversal clock F d
  (KrausFamily.mk P.Outcome P.operator).comp
    (f.pair (m := fun j => incomingMasks clock j F) (f.front clock F d))

theorem rectangle_tp : (f.rectangle clock F d).IsTP := by
  unfold rectangle
  exact KrausFamily.IsTP.comp (f.transversal clock F d).operator_complete
    (f.pair_tp (m := fun j => incomingMasks clock j F) (f.front clock F d))

/-- Good-path propagation with an arbitrary incoming error span. This
is a statement of the live quantum action, before any measurement. -/
theorem rectangle_span [Finite R] (a : (f.rectangle clock F d).Index)
    {D : Finset I} (hd : D.card ≤ f.budget) (hf : (localDraw clock F).card ≤ f.budget)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair ((f.rectangle clock F d).op a) u ∈
      pairSpan (pairedResidual clock F) (f.code (sumLabels ψ)) := by
  let P := f.transversal clock F d
  have hc : nativeSUMColumns P = sumDrawColumns clock F :=
    native_columns_from_pairedClock clock F P (d.gate.marked _ _)
  have hv := f.pair_span (m := fun j => incomingMasks clock j F) (f.front clock F d) a.2
    (f.fits w clock F hd hf) ψ hu
  have hs := nativeSUM_encoded_mem P (fullSchedule I).order_nodup (fullSchedule I).all_lanes
    f.points f.nz f.degree _ ψ hv a.1
  rw [hc] at hs
  change onPair (P.operator a.1 * (f.pair (m := fun j => incomingMasks clock j F)
    (f.front clock F d)).op a.2) u ∈ _
  rw [onPair_mul]
  exact hs

end

end

/-!
## An adaptive sequence of native leading-correction rectangles

Only one physical draw is made. Later replacements may depend on all
earlier Kraus and work labels. The location sets are fixed by the clock,
so neither their cardinality nor the output support can depend on the
particular coherent decomposition of an incoming error. No intermediate
re-encoding or destructive decoding is inserted.
-/

noncomputable section

/-- Serial execution with a dependent outcome alphabet. -/
def follow {X : Type} [Fintype X] (K : KrausFamily X X)
    (L : K.Index → KrausFamily X X) : KrausFamily X X :=
  ⟨Σ a, (L a).Index, fun i => (L i.1).op i.2 * K.op i.1⟩

theorem follow_tp {X : Type} [Fintype X] [DecidableEq X] (K : KrausFamily X X)
    (L : K.Index → KrausFamily X X) (hK : K.IsTP) (hL : ∀ a, (L a).IsTP) :
    (follow K L).IsTP :=
  recordedOperator_complete K.op (fun a => (L a).op) hK hL

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

/-- The controller picks one collection of physical replacements,
then branches on the actual records of the executed rectangle. -/
def Controller : (t : ℕ) → (Fin t → f.Clock w ↪ A) → Finset A → Type 1
  | 0, _, _ => PUnit
  | t + 1, c, F => Σ d : f.Devices w, (f.rectangle (c 0) F d).Index →
      Controller t (fun i => c i.succ) F

def fixed : {t : ℕ} → (c : Fin t → f.Clock w ↪ A) → (F : Finset A) →
    (Fin t → f.Devices w) → f.Controller t c F
  | 0, _, _, _ => PUnit.unit
  | _ + 1, c, F, d =>
    ⟨d 0, fun _ => fixed (fun i => c i.succ) F (fun i => d i.succ)⟩

def sequence : {t : ℕ} → (c : Fin t → f.Clock w ↪ A) → (F : Finset A) →
    f.Controller t c F → KrausFamily W W
  | 0, _, _, _ => KrausFamily.single 1
  | _ + 1, c, F, d => follow (f.rectangle (c 0) F d.1)
      (fun a => sequence (fun i => c i.succ) F (d.2 a))

variable (c : Fin t → f.Clock w ↪ A) (F : Finset A) (d : f.Controller t c F)

theorem sequence_tp : (f.sequence c F d).IsTP := by
  induction t with
  | zero =>
    rw [sequence, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    simp
  | succ t ih =>
    rw [sequence]
    exact follow_tp _ _ (f.rectangle_tp _ _ _) (fun _ => ih _ _)

/-- The output columns of the current prefix. At each successful
correction the old support is consumed, not simply carried forward. -/
def outgoing : {t : ℕ} → (Fin t → f.Clock w ↪ A) → Finset A → Finset I → Finset I
  | 0, _, _, D => D
  | _ + 1, c, F, _ => outgoing (fun i => c i.succ) F (pairedResidual (c 0) F)

def Good : Prop := ∀ i, (localDraw (c i) F).card ≤ f.budget

theorem outgoing_card {D : Finset I} (hd : D.card ≤ f.budget) (h : f.Good c F) :
    (f.outgoing c F D).card ≤ f.budget := by
  induction t generalizing D with
  | zero => exact hd
  | succ t ih =>
    rw [outgoing]
    exact ih _ ((pairedResidual_le_draw (c 0) F).trans (h 0)) fun i => h i.succ

/-- Live output of an arbitrary adaptive sequence. The conclusion
holds *before* taking norms, on a coherent sum in the incoming span. -/
theorem sequence_span [Finite R] (a : (f.sequence c F d).Index)
    {D : Finset I} (hd : D.card ≤ f.budget) (h : f.Good c F)
    (ψ : R × Q → ℂ) {u : R × W → ℂ} (hu : u ∈ pairSpan D (f.code ψ)) :
    onPair ((f.sequence c F d).op a) u ∈
      pairSpan (f.outgoing c F D) (f.code (sumLabels^[t] ψ)) := by
  induction t generalizing D ψ u with
  | zero =>
    have he : onPair ((f.sequence c F d).op a) u = u := by
      funext y
      change ((1 : Matrix W W ℂ).mulVec (fun x => u (y.1, x))) y.2 = _
      rw [one_mulVec]
    rw [he]
    exact hu
  | succ t ih =>
    let K := f.rectangle (c 0) F d.1
    let L := fun a : K.Index => f.sequence (fun i => c i.succ) F (d.2 a)
    change onPair ((L a.1).op a.2 * K.op a.1) u ∈ _
    rw [onPair_mul, outgoing, Function.iterate_succ_apply]
    exact ih (fun i => c i.succ) (d.2 a.1) a.2
      ((pairedResidual_le_draw _ _).trans (h 0)) (fun i => h i.succ) _
      (f.rectangle_span (c 0) F d.1 a.1 hd (h 0) ψ hu)

end

/-!
## Physical measurement and reporting locations for a polynomial pair

Every physical qudit passes through its own terminal location before
destructive measurement. An arbitrary supported CPTP replacement there
can change the quantum state *before* measurement. The separate classical
transfer noise acts on actual paired reports, one column per location.
These are different ports of the same ledger.
-/

section

open AddressedFaultSupport RecoveryFaultSets

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => WordPair I p
local notation "X" => (fun _ : Wire I => ZMod p)

/-- The input port of one ideal computational-basis detector. -/
def sense (i : Wire I) : Gate X where
  ports := {i}
  op := 1
  unitary := one_mem _
  supported := one_mem _

def sensors (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :
    List (Gate (fun _ : Wire I => ZMod p)) :=
  (univ : Finset (Wire I)).toList.map sense

theorem sensor_clean (g : Gate X) (h : g ∈ sensors I p) :
    ReadoutCopyOutside ∅ g.op := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact readoutCopyOutside_one

theorem sensor_column (g : Gate X) (h : g ∈ sensors I p) :
    ∃ i, g.ports ⊆ region ({i} : Finset I) := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact ⟨i.2, singleton_subset_iff.mpr ((mem_region _ _).mpr (mem_singleton_self _))⟩

abbrev Sensor (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :=
  Fin (sensors I p).length

theorem sensor_count : Fintype.card (Sensor I p) = 2 * Fintype.card I := by
  simp [Sensor, sensors, Wire]

variable {A : Type} [DecidableEq A]

/-- Measurement ports on the same ledger as earlier gates. The two
embeddings retain exact original times, allowing shared flag sources. -/
structure ReadClock (I : Type) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]
    (A : Type) where
  quantum : Sensor I p ↪ A
  classical : I ↪ A

def hits {L : Type} [Fintype L] (e : L ↪ A) (F : Finset A) : Finset L :=
  univ.filter fun i => e i ∈ F

variable (s : ReadClock I p A) (F : Finset A)

/-- A readout plant at a fixed draw. The classical kernel need not
factorize over the measured columns. -/
structure ReadDevices where
  measurement : Replacements (sensors I p)
  transfer : PairReportKernel (p := p) (hits s.classical F)

def faithfulTransfer (E : Finset I) : PairReportKernel (p := p) E where
  weight x y := if x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  complete x := by simp
  support x y h j := by
    have he : x = y := by simpa using h
    subst y
    simp [wordSupport]

def readSkip : ReadDevices s F := ⟨.omitAll _, faithfulTransfer _⟩

variable (l : ReadDevices s F)

def terminal := l.measurement.realize s.quantum F

theorem terminal_faults (u : (terminal s F l).Outcome) :
    faultPorts ((terminal s F l).steps u) ⊆ region (terminalMarkedColumns (terminal s F l)) := by
  intro t ht
  obtain ⟨i, hi, hp⟩ := ((terminal s F l).steps_faultPorts u t).mp ht
  exact nativeTerminal_marked_ports _ i hi hp

theorem terminal_count :
    (terminalMarkedColumns (terminal s F l)).card ≤ (hits s.quantum F).card := by
  apply (terminalMarkedColumns_card_le _ sensor_column).trans
  exact card_le_card fun i hi => mem_filter.mpr
    ⟨mem_univ _, (l.measurement.marked _ _ i).mp (mem_filter.mp hi).2⟩

/-- Incoming support from the last rectangle and two distinct readout
budgets. Overlapping columns are unioned before applying the decoder. -/
theorem read_distance (f : PolynomialFrame I p) {D : Finset I} (hd : D.card ≤ f.budget)
    (hq : (hits s.quantum F).card ≤ f.budget) (hc : (hits s.classical F).card ≤ f.budget) :
    2 * ((terminalMarkedColumns (terminal s F l) ∪ D) ∪ hits s.classical F).card ≤
      Fintype.card I - (f.degree + 1) := by
  have ha := (terminal_count s F l).trans hq
  have hb := card_union_le (terminalMarkedColumns (terminal s F l)) D
  have he := card_union_le (terminalMarkedColumns (terminal s F l) ∪ D) (hits s.classical F)
  have := f.room
  rw [f.length]
  omega

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Measured reference instrument of the adaptive polynomial sequence

There is a single initial polynomial encoding. The physical response is
defined directly from that input and the executed Kraus operators.
Relabeling its columns by the intended logical output is proved valid by
a change of summation variables and used only in the proof.
-/

section

open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

/-- Label of the input column which ideally yields q after t SUMs. -/
def origin (p : ℕ) (t : ℕ) : Equiv.Perm (ZMod p × ZMod p) :=
  (⟨fun q => (q.1, q.2 - q.1), fun q => (q.1, q.2 + q.1),
    fun _ => Prod.ext rfl (sub_add_cancel _ _), fun _ => Prod.ext rfl (add_sub_cancel_right _ _)⟩ :
    Equiv.Perm (ZMod p × ZMod p)) ^ t

theorem logical_apply (t : ℕ) (ψ : R × Q → ℂ) (r : R) (q : Q) :
    (sumLabels^[t] ψ) (r, q) = ψ (r, origin p t q) := by
  induction t generalizing q with
  | zero => simp [origin]
  | succ t ih =>
    rw [Function.iterate_succ_apply', sumLabels, ih]
    unfold origin
    rw [pow_succ]
    rfl

theorem logical_probe (t : ℕ) :
    sumLabels^[t] (fun y : Q × Q => identityProbe p (origin p t y.1, y.2)) =
      identityProbe p := by
  funext ⟨r, q⟩
  rw [logical_apply]
  simp [identityProbe, (origin p t).injective.eq_iff]

theorem logical_mass [Fintype R] (ψ : R × Q → ℂ) :
    (∑ r, ∑ q, (sumLabels^[t] ψ) (r, q) * star ((sumLabels^[t] ψ) (r, q))) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) := by
  apply sum_congr rfl
  intro r _
  simp only [logical_apply]
  exact Equiv.sum_comp (origin p t) (fun q => ψ (r, q) * star (ψ (r, q)))

omit [DecidableEq I] in
theorem degree_lt : f.degree < Fintype.card I := by rw [f.length]; omega

variable (c : Fin t → f.Clock w ↪ A) (F : Finset A) (d : f.Controller t c F)

/-- Encode first, then execute the whole adaptive sequence. -/
def encoded (a : (f.sequence c F d).Index) : Matrix W Q ℂ :=
  (f.sequence c F d).op a * readoutCode f.points f.nz f.degree

theorem encoded_complete :
    ∑ a, (f.encoded c F d a)ᴴ * f.encoded c F d a = 1 := by
  let V := readoutCode f.points f.nz f.degree
  let K := f.sequence c F d
  have ht : ∑ a, (K.op a)ᴴ * K.op a = 1 := f.sequence_tp c F d
  calc
    _ = Vᴴ * (∑ a, (K.op a)ᴴ * K.op a) * V := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun a _ => ?_
      simp only [encoded, K, V, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [ht, Matrix.mul_one]; exact readoutCode_isometry _ f.inj _ f.degree_lt

def reindexed (a : (f.sequence c F d).Index) : Matrix W Q ℂ :=
  (f.encoded c F d a).submatrix id (origin p t)

theorem reindexed_complete :
    ∑ a, (f.reindexed c F d a)ᴴ * f.reindexed c F d a = 1 := by
  ext i j
  have h := congrArg (fun M : Matrix Q Q ℂ => M (origin p t i) (origin p t j))
    (f.encoded_complete c F d)
  simpa only [reindexed, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply, (origin p t).injective.eq_iff] using h

/-- A simultaneous probe of all input columns. This rules out
different unobserved scalar choices for different logical inputs. -/
theorem reindexed_span (h : f.Good c F) :
    RecordedPairSpan (f.outgoing c F ∅) (f.code (identityProbe p))
      (applyReadoutResponse (fun a => f.reindexed c F d a) (identityProbe p)) := by
  intro a
  let ψ := fun y : Q × Q => identityProbe p (origin p t y.1, y.2)
  have he : (fun y : Q × W =>
      applyReadoutResponse (fun a => f.reindexed c F d a) (identityProbe p) ((y.1, a), y.2)) =
      onPair ((f.sequence c F d).op a) (f.code ψ) := by
    funext ⟨j, x⟩
    refine (applyReadoutResponse_probe (fun b y q => f.reindexed c F d b y q) j a x).trans ?_
    change (f.encoded c F d a) x (origin p t j) =
      ((f.sequence c F d).op a).mulVec (fun y => f.code ψ (j, y)) x
    have hc (y : W) : f.code ψ (j, y) =
        readoutCode f.points f.nz f.degree y (origin p t j) :=
      encodedPair_probe_eq_readoutCode f.points f.nz f.degree (origin p t j) y
    simp only [hc, encoded, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hs := f.sequence_span c F d a (D := ∅) (by simp) h ψ (ideal_mem ∅ (f.code ψ))
  have hl : sumLabels^[t] ψ = identityProbe p := logical_probe t
  rw [hl] at hs
  rw [he]
  exact hs

variable (s : ReadClock I p A) (l : ReadDevices s F)

/-- Actual response including the final quantum measurement ports. -/
def measured (a : (f.sequence c F d).Index × (terminal s F l).Outcome) : Matrix W Q ℂ :=
  (terminal s F l).operator a.2 * f.encoded c F d a.1

theorem measured_complete :
    ∑ a, (f.measured c F d s l a)ᴴ * f.measured c F d s l a = 1 :=
  kraus_conditional_gram (f.encoded c F d) (fun _ => (terminal s F l).operator)
    (f.encoded_complete c F d) (fun _ => (terminal s F l).operator_complete)

theorem reindex_evaluation (ψ : R × Q → ℂ) :
    applyReadoutResponse (fun a => f.measured c F d s l a) ψ =
      applyReadoutResponse (fun a : (f.sequence c F d).Index × (terminal s F l).Outcome =>
        (terminal s F l).operator a.2 * f.reindexed c F d a.1) (sumLabels^[t] ψ) := by
  funext y
  unfold applyReadoutResponse
  rw [← Equiv.sum_comp (origin p t)]
  apply sum_congr rfl
  intro q _
  rw [logical_apply]
  rfl

/-- One measured subnormalized reference block per reported label.
Neither the recovery records nor failed draws are filtered out. -/
def blocks (ψ : R × Q → ℂ) : Q → Matrix R R ℂ :=
  decodedReferenceBlock f.points f.degree l.transfer
    (applyReadoutResponse (fun a => f.measured c F d s l a) ψ)

theorem blocks_positive (ψ : R × Q → ℂ) (q : Q) :
    (f.blocks c F d s l ψ q).PosSemidef :=
  decodedReferenceBlock_posSemidef _ _ _ _ _

theorem blocks_trace [Fintype R] (ψ : R × Q → ℂ) :
    (∑ q, (f.blocks c F d s l ψ q).trace) =
      ∑ r, ∑ q, ψ (r, q) * star (ψ (r, q)) :=
  decodedReferenceBlock_totalTrace f.points f.degree l.transfer (f.measured c F d s l)
    (f.measured_complete c F d s l) ψ

/-- Exact, unnormalized logical/reference readout on every good
physical draw. This includes all possible intermediate Kraus records. -/
theorem blocks_good (h : f.Good c F) (hq : (hits s.quantum F).card ≤ f.budget)
    (hc : (hits s.classical F).card ≤ f.budget) (ψ : R × Q → ℂ) (q : Q) :
    f.blocks c F d s l ψ q = idealOutput (fun r => (sumLabels^[t] ψ) (r, q)) := by
  rw [blocks, f.reindex_evaluation]
  exact nativeSuffix_of_recordedResponse (terminal s F l) f.points f.inj f.nz f.degree_lt
    l.transfer sensor_clean (terminal_faults s F l)
    (read_distance s F l f (f.outgoing_card c F (D := ∅) (by simp) h) hq hc)
    (f.reindexed c F d) (f.reindexed_complete c F d) (f.reindexed_span c F d h) _ q

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

/-!
## Unconditional accuracy of the measured polynomial SUM sequence

The estimate charges the binomial tail on the small clock of each
rectangle and each output stage, with a linear dependence on time.
It allows arbitrary correlations of the physical marks and arbitrary
record-dependent replacement families. The estimate is for a single
coding level, with ideal initial encoding, syndrome targets and changes
of Fourier frame. It is not a concatenated quantum threshold.
-/

section

open scoped ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {A : Type} [DecidableEq A] {R : Type}
  {t : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- A concrete disjoint ledger. General embeddings below can also
describe common sources of flags in several clock windows. -/
abbrev Ledger (w : Waits I p) (t : ℕ) := (Fin t × f.Clock w) ⊕ Sensor I p ⊕ I

def bodyClock (w : Waits I p) (t : ℕ) (i : Fin t) : f.Clock w ↪ f.Ledger w t :=
  ⟨fun a => .inl (i, a), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

def outputClock (w : Waits I p) (t : ℕ) : ReadClock I p (f.Ledger w t) where
  quantum := ⟨fun a => .inr (.inl a), fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
  classical := ⟨fun a => .inr (.inr a), fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩

theorem ledger_card (w : Waits I p) (t : ℕ) :
    Fintype.card (f.Ledger w t) =
      t * Fintype.card (f.Clock w) + 3 * Fintype.card I := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card (Sensor I p ⊕ I) = Fintype.card (Sensor I p) + Fintype.card I from
      Fintype.card_sum, sensor_count]
  omega

variable (c : Fin t → f.Clock w ↪ A) (s : ReadClock I p A)

/-- A good draw includes both types of measurement location. -/
def Safe (F : Finset A) : Prop :=
  f.Good c F ∧ (hits s.quantum F).card ≤ f.budget ∧ (hits s.classical F).card ≤ f.budget

def window : Fin t ⊕ Bool → Finset A
  | .inl i => univ.map (c i)
  | .inr false => univ.map s.quantum
  | .inr true => univ.map s.classical

theorem hits_card {L : Type} [Fintype L] (e : L ↪ A) (F : Finset A) :
    (hits e F).card = (F ∩ univ.map e).card := by
  rw [← card_map e]
  congr 1
  ext a
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp h
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  · intro h
    obtain ⟨ha, he⟩ := mem_inter.mp h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp he
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨hi, ha⟩, rfl⟩

theorem safe_of_windows (F : Finset A)
    (h : ∀ i, (F ∩ f.window c s i).card ≤ f.budget) : f.Safe c s F := by
  refine ⟨fun i => (hits_card (c i) F).le.trans (h (.inl i)), ?_, ?_⟩
  · exact (hits_card s.quantum F).le.trans (h (.inr false))
  · exact (hits_card s.classical F).le.trans (h (.inr true))

/-- The three binomial terms, with t copies of the body count. -/
def failure (w : Waits I p) (t : ℕ) (η : ℝ) : ℝ :=
  (t * ((Fintype.card (f.Clock w)).choose (f.budget + 1) : ℝ) +
    (((Fintype.card I).choose (f.budget + 1) : ℝ) +
      ((2 * Fintype.card I).choose (f.budget + 1) : ℝ))) * η ^ (f.budget + 1)

variable {Ω : Type} [Fintype A] [Fintype Ω]

/-- The same event is evaluated on the original joint fault law.
There is no multiplication of marginal success probabilities. -/
theorem unsafe_mass (law : FaultRecordLaw A Ω) (η : ℝ) (hr : ∀ a, law.rates a ≤ η) :
    law.jointEventMass (fun F _ => ¬ f.Safe c s F) ≤ f.failure w t η := by
  classical
  let P (i : Fin t ⊕ Bool) (F : Finset A) := f.budget < (F ∩ f.window c s i).card
  let v (F : Finset A) := ∑ o, law.joint F o
  have he : ∀ F, ¬ f.Safe c s F → ∃ i, P i F := by
    intro F h
    by_contra hn
    exact h (f.safe_of_windows c s F fun i => le_of_not_gt (fun hi => hn ⟨i, hi⟩))
  apply (law.jointEventMass_le_marginal _ (fun F => ∃ i, P i F)
    (fun F _ _ h => he F h)).trans
  apply (sum_filter_exists_le (M := ℝ) univ P v law.stochastic.nonneg).trans
  calc
    _ ≤ ∑ i, ((f.window c s i).card.choose (f.budget + 1) : ℝ) * η ^ (f.budget + 1) :=
      sum_le_sum fun i _ =>
        law.stochastic.sum_card_inter_le (f.window c s i) f.budget (fun a _ => hr a)
    _ = _ := by
      rw [← sum_mul, Fintype.sum_sum_type, Fintype.sum_bool]
      simp only [window, card_map, card_univ, sensor_count, sum_const, Fintype.card_fin t,
        nsmul_eq_mul, failure]

/-- Concrete inputs of a noisy run, including a controller selected by
the side record and the actual measured-output channel. -/
structure Trial (F : Finset A) where
  control : f.Controller t c F
  read : ReadDevices s F

variable [Fintype R] {n : ℕ}

omit [Fintype A] [Fintype R] in
/-- Accuracy before averaging over the ledger. -/
theorem good_cq (i : Fin n ≃ R × Q) (F : Finset A) (l : f.Trial c s F)
    (h : f.Safe c s F) (ψ : R × Q → ℂ) :
    readoutCQ i (f.blocks c F l.control s l.read ψ) =
      readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q))) := by
  exact congrArg (readoutCQ i) (funext fun q =>
    f.blocks_good c F l.control s l.read h.1 h.2.1 h.2.2 ψ q)

/-- Strong output estimate with an arbitrary untouched external reference.
The only analytic input is normalization of the initial state. All
operators, support tests and good-history equalities are derived. -/
theorem accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η) (d : ∀ x : Finset A × Ω, f.Trial c s x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.blocks c x.1 (d x).control s (d x).read ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.failure w t η := by
  intro actual ideal
  have ht (x : Finset A × Ω) : (actual x).trace = 1 := by
    dsimp only [actual]
    rw [readoutCQ_trace, blocks_trace, hψ]
  have hp (x : Finset A × Ω) : (actual x).PosSemidef :=
    readoutCQ_posSemidef i _ (f.blocks_positive c x.1 (d x).control s (d x).read ψ)
  have hi : ideal.PosSemidef := readoutCQ_posSemidef _ _ fun _ =>
    posSemidef_vecMulVec_self_star _
  have hi' : ideal.trace = 1 := by
    dsimp only [ideal]
    rw [idealReadoutCQ_trace, logical_mass, hψ]
  exact (readoutCQ_traceNorm_le_event law actual ideal hp ht hi hi' (fun F _ => f.Safe c s F)
    (fun x hx => f.good_cq c s i x.1 (d x) hx ψ)).trans
      (mul_le_mul_of_nonneg_left (f.unsafe_mass c s law η hr) (by norm_num))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end
