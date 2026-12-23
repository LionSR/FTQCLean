/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.PolynomialFrame
import FTQCLean.Quantum.Channel.Operations

/-!
# Leading recovery followed by transversal SUM

This is a live two-block rectangle with the order used in SIAM §7.3.
Fresh syndrome targets and the Fourier changes of frame are still ideal
here. Every addressed extraction, private-tail operation, listed wait
and SUM occurrence has its own arbitrary complete replacement family.
The calculation acts on the entire incoming Pauli span with an untouched
reference, and gives a new span determined by the fresh occurrences alone.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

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

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
