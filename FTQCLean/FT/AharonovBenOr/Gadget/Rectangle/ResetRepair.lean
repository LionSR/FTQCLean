/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetBranch
import FTQCLean.FT.AharonovBenOr.Gadget.Target.NativeStation

/-!
# Clean reset from the native occurrence ledger

A silent physical window forces both syndrome banks, both reserve
sources, all four histories and the two onsite changes of data frame
to be clean. There is no assumption about measured flags. The
factorization includes every Kraus and private-work record.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeReset JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultSets RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "M" => Matrix W W ℂ
local notation "C" => reedSolomon f.points (f.degree + 1)
local notation "D" => reedSolomon f.points (2 * f.degree + 1)
local notation "B" => zeroLabelCode f.points f.nz (2 * f.degree)
local notation "U" => weightedFourierCircuit p f.weights

variable {A : Type} [DecidableEq A] {w : Waits I p} {G : Bool → Type} [∀ b, Fintype (G b)]

theorem quiet_hits {L : Type} [Fintype L] (c : L ↪ A) (F : Finset A) :
    (hits c F).card = 0 ↔ ∀ i, c i ∉ F := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  simp [hits]

theorem target_quiet (c : f.SuppliedClock w G ↪ A) (F : Finset A)
    (d : f.Workshop w G) (h : ∀ i, c i ∉ F) (j b : Bool) :
    Quality (f.ready c F d j b) (f.targetCode b) ∅ := by
  refine ⟨?_, fun i hi => (notMem_empty i hi).elim⟩
  intro i _
  have hx := (quiet_hits (sourcePart c j b i) F).mpr fun u => h (.inl (j, ⟨b, i, u⟩))
  rw [ready, SourceTable.select_clean _ (by omega)]
  exact (d.sources j b i).ideal

theorem prepared_reset (c : f.SuppliedClock w G ↪ A) (F : Finset A)
    (d : f.Workshop w G) (h : ∀ i, c i ∉ F) (j : Bool)
    (hx : Spare (d.reserves j false) (zeroLabelCode f.points f.nz f.degree))
    (hz : Spare (d.reserves j true) B) (a : (f.preparedFront c F d j).Index) :
    f.Resets ((f.preparedFront c F d j).op a) := by
  let t := f.front (bodyPart c) F d.rest j
  have ht : t.Clean :=
    clean_front (bodyPart c) j (d.rest.front j) F (fun i => h (.inr (.inl ⟨j, i⟩)))
  exact f.reset_supplied t _ _ _ _ ht (f.target_quiet c F d h j false)
    (f.target_quiet c F d h j true) hx hz a

/-- Physical recovery before the transversal operation. -/
def correction (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A)
    (d : f.Workshop (withTurns w) G) (j : Bool) : KrausFamily W W :=
  f.realFront (f.front (bodyPart c) F d.rest j) (f.ready c F d j false)
    (f.ready c F d j true) (d.reserves j false) (d.reserves j true)

theorem correction_eq (c : f.SuppliedClock (withTurns w) G ↪ A) (F : Finset A)
    (d : f.Workshop (withTurns w) G) (j : Bool) :
    f.correction c F d j = f.preparedFront c F d j :=
  f.realFront_eq _ _ _ _ _

theorem selected_clean {L : LinearCode (ZMod p) I} {S : Type}
    (d : SourceTable L S) (u : Finset S) (h : u.card = 0) : Spare (d.select u) L := by
  rw [SourceTable.select_clean _ (by omega)]
  exact d.ideal

variable [Nonempty I] (hp : 0 < f.degree)

theorem reserve_quiet (c : f.NativeClock w ↪ A) (F : Finset A) (d : f.NativeStation w)
    (h : ∀ i, c i ∉ F) (j b : Bool) :
    Spare ((f.runStation hp c F d).reserves j b)
      (zeroLabelCode f.points f.nz (f.sourceDegree (!b))) := by
  dsimp only [runStation]
  exact selected_clean _ _ ((quiet_hits (f.reserveClock c j b) F).mpr
    fun v => h (.inr (j, ⟨b, v⟩)))

variable (c : f.NativeClock (withTurns w) ↪ A) (F : Finset A) (d : f.NativeStation (withTurns w))

def liveRepair (j : Bool) :=
  f.correction (f.testedClock c) F (f.runStation hp c F d) j

theorem liveRepair_tp (j : Bool) : (f.liveRepair hp c F d j).IsTP := by
  rw [liveRepair, correction_eq]
  exact f.preparedFront_tp _ _ _ _

/-- Arbitrary-input range of the actual, noiselessly executed recovery. -/
theorem liveRepair_reset (h : (hits c F).card = 0) (j : Bool) :
    ∀ a, f.Resets ((f.liveRepair hp c F d j).op a) := by
  rw [liveRepair, correction_eq]
  have hc := (quiet_hits c F).mp h
  exact f.prepared_reset (f.testedClock c) F (f.runStation hp c F d) (fun i => hc (.inl i)) j
    (f.reserve_quiet hp c F d hc j false) (f.reserve_quiet hp c F d hc j true)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
