/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetGuard
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetRepair

/-!
# Noisy leading correction with arbitrary incoming blocks

The strengthened rectangle uses two independent sets of physical
locations, under one joint fault draw. The input to the first pass
can be entangled with the rest of the machine and arbitrarily damaged.
The final support is bounded by the second pass alone.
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

variable {A : Type} [DecidableEq A] {w : Waits I p}
  (c : f.NativeClock w ↪ A) (F : Finset A)

def repairCharge (j : Bool) := paid (f.testedClock c) F j

def gateCharge := (sumDrawColumns (bodyPart (f.testedClock c)) F).card

theorem tested_le : (hits (f.testedClock c) F).card ≤ (hits c F).card := by
  rw [hits, card_filter, hits, card_filter]
  conv_rhs => rw [Fintype.sum_sum_type]
  exact Nat.le_add_right _ _

theorem total_charge : f.repairCharge c F false + f.repairCharge c F true +
    f.gateCharge c F ≤ (hits c F).card :=
  (paid_le (f.testedClock c) F).trans (f.tested_le c F)

theorem repair_le (j : Bool) : f.repairCharge c F j ≤ (hits c F).card := by
  have h := f.total_charge c F
  cases j <;> omega

theorem no_double (h : (hits c F).card ≤ 1) : f.NoDouble (f.testedClock c) F := by
  intro j b i
  exact (source_le (f.testedClock c) F j b i).trans ((f.tested_le c F).trans h)

variable [Nonempty I] (hp : 0 < f.degree)
  (a b : f.NativeClock (withTurns w) ↪ A) (d e : f.NativeStation (withTurns w)) (j : Bool)

theorem liveRepair_space (h : (hits a F).card ≤ 1) :
    ∀ l, (f.liveRepair hp a F d j).op l ∈
      blockSpace (f.schedule (withTurns w) j) f.weights (f.repairCharge a F j) := by
  rw [liveRepair, correction_eq]
  exact f.preparedFront_mem _ _ _ (f.no_double a F h) j

theorem liveRepair_confines (h : (hits a F).card ≤ 1) (hk : 0 < f.budget)
    (l : (f.liveRepair hp a F d j).Index) :
    f.Confining (f.repairCharge a F j) ((f.liveRepair hp a F d j).op l) :=
  fun _ hx => f.recovery_sector (f.liveRepair_space F hp a d j h l)
    ((f.repair_le a F j).trans (h.trans hk)) hx

def doubleRepair :=
  (f.liveRepair hp b F e j).comp (f.liveRepair hp a F d j)

theorem doubleRepair_tp : (f.doubleRepair F hp a b d e j).IsTP :=
  (f.liveRepair_tp hp b F e j).comp (f.liveRepair_tp hp a F d j)

/-- Every physical history factors on the *entire* incoming block.
When the input is correctable, the decoder factor acts by a scalar
on the logical qudit, even if a site or a reserve was faulty. -/
theorem doubleRepair_handoff (hk : 0 < f.budget)
    (h : (hits a F).card + (hits b F).card ≤ 1)
    (l : (f.doubleRepair F hp a b d e j).Index) :
    f.Handoff (f.repairCharge b F j) ((f.doubleRepair F hp a b d e j).op l) := by
  have ha : (hits a F).card ≤ 1 := by omega
  have hb : (hits b F).card ≤ 1 := by omega
  refine f.handoff_both ((f.repair_le a F j).trans (ha.trans hk))
    (f.liveRepair_confines F hp a d j ha hk l.2) (f.liveRepair_confines F hp b e j hb hk l.1) ?_
  by_cases hz : (hits a F).card = 0
  · exact Or.inl ⟨Nat.eq_zero_of_le_zero ((f.repair_le a F j).trans hz.le),
      f.liveRepair_reset hp a F d hz j l.2⟩
  have hz' : (hits b F).card = 0 := by omega
  exact Or.inr ⟨Nat.eq_zero_of_le_zero ((f.repair_le b F j).trans hz'.le),
    f.liveRepair_reset hp b F e hz' j l.1⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
