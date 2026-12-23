/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.RectangleBudget

/-!
# From a physical occurrence table to complete native recovery histories

The replacement data have no flags. Each of the four gate lists reads
its marks from one physical set. Clean gates have singleton outcomes,
so both the label alphabets and all Kraus matrices may depend on the draw.
The internal record contains four concrete histories, with no free
assertion about the logical action of a recovery.
-/

open Matrix Finset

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
