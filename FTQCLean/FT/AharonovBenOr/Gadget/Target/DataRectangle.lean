/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataBoundary
import FTQCLean.FT.AharonovBenOr.Gadget.Target.FactoryAccuracy

/-!
# Native rectangles with physically marked data Fourier gates

Compile rotations at the two sets of terminal data slots. All earlier
waits are still present. Both work slices are retained and the original
clock tags and Kraus indices are unchanged.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

open AddressedFaultSupport RecoveryFaultLocations JointExtractionFault JointPhaseExtractionFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (d : FourierDirection) (c : I → (ZMod p)ˣ)
  {C : LinearCode (ZMod p) I} {q : ℕ} {order : List I} {w : List (PrivateReports.Site I p)}

local notation "W" => JointExtractionFault.Word I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Steps" => List (Step (fun _ : PrivateReports.Site I p => ZMod p))

variable (H : TailHistory C q order (positions w))

def physical : Steps :=
  (interpret d c H).choose ++ (interpret d c H).choose_spec.choose_spec.choose

theorem physical_schedule : (physical d c H).map Step.gate = turned d c C q order w :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.1

theorem physical_ports : faultPorts (physical d c H) = faultPorts H.steps :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.2.1

theorem physical_slice (k : Env) (M : Matrix Out W ℂ) :
    slice k (evalHistory (physical d c H) * M) =
      fourierLayer d c * slice k (evalHistory H.steps * M) :=
  (interpret d c H).choose_spec.choose_spec.choose_spec.2.2.2.2 k M

local notation "In" => JointExtractionFault.Input I p

theorem couple {D : LinearCode (ZMod p) I} {a : ℕ} {u : List I}
    {v : List (PrivateReports.Site I p)} (V : TailHistory D a u (positions v))
    (l k : Env) (P Q : Matrix Out In ℂ) (A B : Matrix In W ℂ) :
    slice l (evalHistory (physical .inverse c V) * (Q * B)) *
      slice k (evalHistory (physical .forward c H) * (P * A)) =
    (weightedFourierCircuit p c).adjoint.op * slice l (evalHistory V.steps * Q * B) *
      (weightedFourierCircuit p c).op * slice k (evalHistory H.steps * P * A) := by
  rw [physical_slice, physical_slice, fourierLayer_inverse, fourierLayer_forward,
    Matrix.mul_assoc (evalHistory V.steps), Matrix.mul_assoc (evalHistory H.steps),
    Matrix.mul_assoc _ (weightedFourierCircuit p c).op]

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets.PhysicalFrame

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open AddressedFaultSupport RecoveryFaultSets RecoveryFaultLocations JointExtractionFault
open PhysicalFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) {w : Waits I p} {j : Bool} {M : RecoveryMasks I}

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => WordPair I p

def withTurns (w : Waits I p) : Waits I p := fun j b => positions (w j b)

variable (d : DrawFront (f.schedule (withTurns w) j) M) (x z : I → Source I p)
  (rx rz : Source I p)

def realFront : KrausFamily W W :=
  ⟨(d.supplied x z rx rz f.weights).Index, fun a =>
    let i := d.stage x rx a.1
    let H := d.physical.ditExtract (∅, ()) i.1
    let T := d.physical.ditTail (∅, ()) i.2
    let J := d.physical.phaseExtract (∅, ()) i a.2.1.1.1
    let V := d.physical.phaseTail (∅, ()) i a.2.1.2.1
    let A := evalHistory H.steps * (prepare x).op a.1.1.1.2
    let B := evalHistory J.steps * (prepare z).op a.2.1.1.2
    slice a.2.2 (evalHistory (physical .inverse f.weights V) *
      ((attach rz).op a.2.1.2.2 * B)) *
    slice a.1.2 (evalHistory (physical .forward f.weights T) *
      ((attach rx).op a.1.1.2.2 * A))⟩

set_option maxHeartbeats 800000 in
-- Instantiate both data suffixes at the supplied source and native Kraus labels.
theorem realFront_op (a : (d.supplied x z rx rz f.weights).Index) :
    (f.realFront d x z rx rz).op a = (d.supplied x z rx rz f.weights).op a := by
  let i := d.stage x rx a.1
  let H := d.physical.ditExtract (∅, ()) i.1
  let T := d.physical.ditTail (∅, ()) i.2
  let J := d.physical.phaseExtract (∅, ()) i a.2.1.1.1
  let V := d.physical.phaseTail (∅, ()) i a.2.1.2.1
  let A := evalHistory H.steps * (prepare x).op a.1.1.1.2
  let B := evalHistory J.steps * (prepare z).op a.2.1.1.2
  exact couple f.weights T V a.2.2 a.1.2 ((attach rx).op a.1.1.2.2)
    ((attach rz).op a.2.1.2.2) A B

theorem realFront_eq : f.realFront d x z rx rz = d.supplied x z rx rz f.weights := by
  let L := d.supplied x z rx rz f.weights
  exact congrArg (fun op => @KrausFamily.mk W W L.Index L.fintype op)
    (funext (f.realFront_op d x z rx rz))

variable {A : Type} [DecidableEq A] {G : Bool → Type} [∀ b, Fintype (G b)]
  (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A) (a : f.Workshop (withTurns w) G)

def realGate : KrausFamily Q Q :=
  let P := f.transversal (bodyPart c) F a.rest
  let B := fun j => f.realFront (f.front (bodyPart c) F a.rest j)
    (f.ready c F a j false) (f.ready c F a j true) (a.reserves j false) (a.reserves j true)
  (KrausFamily.mk P.Outcome P.operator).comp (together (B false) (B true))

theorem realGate_eq : f.realGate c F a = f.issued c F a := by
  simp only [realGate, realFront_eq, issued, preparedFront]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
