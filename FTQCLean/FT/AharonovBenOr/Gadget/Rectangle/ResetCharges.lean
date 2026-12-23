/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.OccurrenceBudget
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.DitOccurrenceBudget

/-!
# Counting actual marked events before projecting their ports

This identifies the number of replacements on a branch with the
number of marked times. An idle and a gate on the same site are
charged separately. A replacement with the same operator as the
scheduled gate still counts.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr

open AddressedFaultSupport RecoveryFaultSets

section

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

private def stepCost : Step X → ℕ
  | .ideal _ => 0
  | .replaced _ _ _ => 1

private theorem cost_eq (l : List (Step X)) : replacementCount l = (l.map stepCost).sum := by
  induction l with
  | nil => rfl
  | cons g l h => cases g <;> simp [replacementCount, stepCost, h, add_comm]

private theorem marked_cost {K : Type} (b : Bool) (g : AddressedFaultSupport.Gate X)
    (F : K → Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ)
    (h : ∀ k, F k ∈ ManyBody.supportedOperators X g.ports) (a : PatternLabel b K) :
    stepCost (nativePatternStep b g F h a) = if b then 1 else 0 := by
  cases b <;> rfl

variable {gs : List (AddressedFaultSupport.Gate X)} {A : Type} [DecidableEq A]

theorem Replacements.count (d : Replacements gs) (tag : Fin gs.length → A) (F : Finset A)
    (u : (d.realize tag F).Outcome) :
    replacementCount ((d.realize tag F).steps u) =
      (univ.filter fun i => tag i ∈ F).card := by
  rw [cost_eq, NativeKrausPattern.steps, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, NativeKrausPattern.step, marked_cost, marked,
    Finset.sum_boole, Nat.cast_id]

theorem Replacements.zero (d : Replacements gs) (tag : Fin gs.length → A) (F : Finset A)
    (u : (d.realize tag F).Outcome) (h : ∀ i, tag i ∉ F) :
    replacementCount ((d.realize tag F).steps u) = 0 := by
  rw [count]
  simp [h]

end

namespace TwoBlockSumBoundary

open JointExtractionFault RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {A : Type} [DecidableEq A] {s : Bool → OwnedRecovery.NativeSchedule I p}
  {order : List I} {m : RecoveryMasks I} {v : OwnedRecovery.NativeSchedule I p}

def DrawFront.Clean (d : DrawFront v m) : Prop :=
  ∀ (a : d.X × d.T) (b : d.Z × d.V),
    appendCharge (d.physical.ditExtract (∅, ()) a.1) (d.physical.ditTail (∅, ()) a.2) = 0 ∧
    appendCharge (d.physical.phaseExtract (∅, ()) a b.1)
      (d.physical.phaseTail (∅, ()) a b.2) = 0

set_option maxHeartbeats 1000000 in
-- Identify all four dependent gate alphabets with their original clocks.
theorem clean_front (clock : PairedClock s order ↪ A) (j : Bool)
    (d : FrontDevices (s j)) (F : Finset A)
    (h : ∀ i : (s j).Clock, clock (.inl ⟨j, i⟩) ∉ F) :
    (realizeFront clock j d F).Clean := by
  let tag := (pairedIncoming clock).tag j
  intro a b
  constructor
  · exact Nat.add_eq_zero_iff.mpr ⟨d.dx.zero (fun i => tag (.inl i)) F a.1
      (fun i => h (.inl i)), d.tx.zero (fun i => tag (.inr (.inl i))) F a.2
        (fun i => h (.inr (.inl i)))⟩
  · exact Nat.add_eq_zero_iff.mpr ⟨d.dz.zero (fun i => tag (.inr (.inr (.inl i)))) F b.1
      (fun i => h (.inr (.inr (.inl i)))),
      d.tz.zero (fun i => tag (.inr (.inr (.inr i)))) F b.2
        (fun i => h (.inr (.inr (.inr i))))⟩

end TwoBlockSumBoundary

end FTQCLean.AharonovBenOr
