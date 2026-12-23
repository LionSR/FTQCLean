/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Reserve
import FTQCLean.FT.AharonovBenOr.Gadget.Target.OccurrenceBudget

/-!
# Discharging both prepared banks into the original four histories

A source record can be a coherent sum over different physical positions.
Each term gives the very same scheduled recovery with a bounded number
of affected columns. The span is over matrices acting on all inputs, so
the expansion cannot depend on the unknown encoded state.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RecoveryFaultSets RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {v : OwnedRecovery.NativeSchedule I p}

local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Op" => Matrix W W ℂ

noncomputable local instance recoverEnv : Fintype Env := inferInstance

/-- A generator retains the schedule and the two final work records.
No bound on its action is postulated. -/
structure Piece (v : OwnedRecovery.NativeSchedule I p) where
  dx : ExtractionHistory v.ditSchedule p
  tx : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits
  dz : ExtractionHistory v.phaseSchedule p
  tz : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits
  x : OtherPorts I p
  z : OtherPorts I p
  ditReserve : I → ZMod p
  phaseReserve : I → ZMod p

def Piece.masks (m : Piece v) := historyMasks m.dx m.tx m.dz m.tz

def Piece.full (m : Piece v) (c : I → (ZMod p)ˣ) (e t : W) :=
  selectedRecoveryMatrix m.dx m.tx m.dz m.tz c e t m.ditReserve m.phaseReserve
    (earlierRaw m.x) (earlierRaw m.z)

def Piece.op (m : Piece v) (c : I → (ZMod p)ˣ) : Op :=
  (m.full c 0 0).submatrix (fun u => ((m.x, m.z), u)) id

theorem Piece.mul (m : Piece v) (c : I → (ZMod p)ˣ) (e z : W) :
    m.full c 0 0 * QuditPauli.toMatrix (⟨e, z, 0⟩ : QuditPauli p I) = m.full c e z :=
  selectedRecoveryMatrix_mul_weyl _ _ _ _ _ _ _ _ _ _ _

def blockSpace (v : OwnedRecovery.NativeSchedule I p) (c : I → (ZMod p)ˣ) (n : ℕ) :
    Submodule ℂ Op :=
  Submodule.span ℂ {M | ∃ g : Piece v, g.masks.charge ≤ n ∧ M = g.op c}

/-- Both target banks can be disturbed, with no agreement of the sites
across terms or frames. -/
theorem stitch_delivery (c : I → (ZMod p)ˣ)
    (TX : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits)
    (TZ : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits)
    (k l : Env) (bX bZ : W) {X Z : Matrix In W ℂ} {n a b : ℕ}
    (hX : X ∈ deliverySpace v.ditSchedule v.ditCode a)
    (hZ : Z ∈ deliverySpace v.phaseSchedule v.phaseCode b)
    (h : a + TX.coordinates.card + b + TZ.coordinates.card ≤ n) :
    stitched c (cut bX (evalHistory TX.steps) k X) (cut bZ (evalHistory TZ.steps) l Z) ∈
      blockSpace v c n := by
  obtain ⟨A, hA, rfl⟩ := hX
  obtain ⟨B, hB, rfl⟩ := hZ
  let L := (cut bX (evalHistory TX.steps) k).comp (pre (install (stock v.ditCode)))
  let R := (cut bZ (evalHistory TZ.steps) l).comp (pre (install (stock v.phaseCode)))
  let U := weightedFourierCircuit p c
  change A ∈ (blockSpace v c n).comap ((post (U.adjoint.op * R B * U.op)).comp L)
  refine (Submodule.span_le.mpr ?_) hA
  rintro _ ⟨H, hH, rfl⟩
  let K := L (evalHistory H.steps)
  change B ∈ (blockSpace v c n).comap
    ((pre K).comp ((pre U.op).comp ((post U.adjoint.op).comp R)))
  refine (Submodule.span_le.mpr ?_) hB
  rintro _ ⟨J, hJ, rfl⟩
  refine Submodule.subset_span ⟨⟨H, TX, J, TZ, k, l, bX, bZ⟩, ?_, ?_⟩
  · change H.coordinates.card + TX.coordinates.card + J.coordinates.card +
      TZ.coordinates.card ≤ n
    omega
  · exact stitched_eq H TX J TZ c k l bX bZ

/-- Sum over both reserve *amplitudes* inside each Kraus operator.
Even a completely compromised reserve cannot escape the faulty lanes
on correctable input. There is no assumption on a reserve's support. -/
theorem stitch_reserves (c : I → (ZMod p)ˣ)
    (TX : TailHistory v.ditCode v.ditRadius v.ditSchedule.order v.ditWaits)
    (TZ : TailHistory v.phaseCode v.phaseRadius v.phaseSchedule.order v.phaseWaits)
    (k l : Env) (rx rz : Source I p) (j : rx.Label) (i : rz.Label)
    {X Z : Matrix In W ℂ} {n a b : ℕ}
    (hX : X ∈ deliverySpace v.ditSchedule v.ditCode a)
    (hZ : Z ∈ deliverySpace v.phaseSchedule v.phaseCode b)
    (h : a + TX.coordinates.card + b + TZ.coordinates.card ≤ n) :
    stitched c (slice k (evalHistory TX.steps * (attach rx).op j * X))
      (slice l (evalHistory TZ.steps * (attach rz).op i * Z)) ∈ blockSpace v c n := by
  rw [attached_slice, attached_slice]
  simp only [stitched, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ ?_
  exact stitch_delivery (v := v) c TX TZ k l _ _ hX hZ h

namespace DrawFront

variable {m : RecoveryMasks I} (d : DrawFront v m) (x z : I → Source I p)
  (rx rz : Source I p)

def suppliedDit : KrausFamily W W :=
  reserveHalf rx x ⟨d.X, fun i => evalHistory (d.physical.ditExtract (∅, ()) i).steps⟩
    ⟨d.T, fun i => evalHistory (d.physical.ditTail (∅, ()) i).steps⟩

def suppliedPhase (j : d.X × d.T) : KrausFamily W W :=
  reserveHalf rz z ⟨d.Z, fun i => evalHistory (d.physical.phaseExtract (∅, ()) j i).steps⟩
    ⟨d.V, fun i => evalHistory (d.physical.phaseTail (∅, ()) j i).steps⟩

abbrev SupplyLabel (A B : Type) (x : I → Source I p) (r : Source I p) :=
  ((A × (prepare x).Index) × (B × r.Label)) × Env

def stage (a : SupplyLabel d.X d.T x rx) : d.X × d.T := (a.1.1.1, a.1.2.1)

variable (c : I → (ZMod p)ˣ)

def supplied : KrausFamily W W :=
  ⟨(d.suppliedDit x rx).Index × SupplyLabel d.Z d.V z rz, fun a =>
    (rotated c (d.suppliedPhase z rz (d.stage x rx a.1))).op a.2 *
      (d.suppliedDit x rx).op a.1⟩

theorem supplied_tp : (d.supplied x z rx rz c).IsTP := by
  have hx : (d.suppliedDit x rx).IsTP :=
    reserveHalf_tp rx x (d.physical.ditExtract_complete (∅, ()))
    (d.physical.ditTail_complete (∅, ()))
  have hz (a : (d.suppliedDit x rx).Index) :
      (rotated c (d.suppliedPhase z rz (d.stage x rx a))).IsTP :=
    rotated_tp c (reserveHalf_tp rz z
      (d.physical.phaseExtract_complete (∅, ()) (d.stage x rx a))
      (d.physical.phaseTail_complete (∅, ()) (d.stage x rx a)))
  exact kraus_conditional_gram (K := SupplyLabel d.Z d.V z rz) (d.suppliedDit x rx).op
    (fun a => (rotated c (d.suppliedPhase z rz (d.stage x rx a))).op) hx hz

set_option maxHeartbeats 800000 in
-- Instantiate both source records and the dependent phase history.
/-- Every real Kraus label lies in the charged matrix span. -/
theorem supplied_mem {D E : Finset I} (hx : Quality x v.ditCode D)
    (hz : Quality z v.phaseCode E) (a : (d.supplied x z rx rz c).Index) :
    (d.supplied x z rx rz c).op a ∈ blockSpace v c (m.charge + D.card + E.card) := by
  let i := d.stage x rx a.1
  let j : d.Z × d.V := (a.2.1.1.1, a.2.1.2.1)
  let H := d.physical.ditExtract (∅, ()) i.1
  let T := d.physical.ditTail (∅, ()) i.2
  let J := d.physical.phaseExtract (∅, ()) i j.1
  let V := d.physical.phaseTail (∅, ()) i j.2
  refine stitch_reserves (v := v) c T V a.1.2 a.2.2 rx rz a.1.1.2.2 a.2.1.2.2
    (prepare_delivery x hx a.1.1.1.2 H) (prepare_delivery z hz a.2.1.1.2 J) ?_
  have h : H.coordinates.card + T.coordinates.card + J.coordinates.card +
      V.coordinates.card = m.charge := congrArg RecoveryMasks.charge (d.exactMasks i j)
  omega

end DrawFront

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
