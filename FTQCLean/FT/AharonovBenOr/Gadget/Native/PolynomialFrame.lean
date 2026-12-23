/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.DrawInstrument
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMWitness

/-!
# Concrete frame for the native polynomial rectangle

The two syndrome spaces are the degree d and degree 2d polynomial
evaluation codes at 3d+1 distinct nonzero coordinates. Distances,
weighted-Fourier support and the required incoming headroom are derived
from these data. Every copy and private lane is visited exactly once.
-/

open Matrix Finset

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
