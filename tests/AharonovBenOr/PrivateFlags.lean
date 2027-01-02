/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateFlags
/-!
# A raw-copy fault versus a shared decision fault

The physical copy at lane zero, coordinate zero has a dit shift of one
on both outputs. Both private words can be wrong at that coordinate, but
neither predicate rejects. A shared rejecting flag can instead be flipped
before fanout, enabling both downstream SUMs.
-/

open Matrix QuantumCircuit
open FTQCLean.AharonovBenOr
open PrivateRejectionFlags

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev J := Fin 2
private abbrev W := DitWord J 3

private def C : Set W := {0}
private def nearWord : W := ![1, 0]
private def farWord : W := ![1, 1]
private def post : List (J × J) := [(1, 0), (0, 1), (1, 1)]

private theorem schedule_nodup : ((0, 0) :: post).Nodup := by decide
private theorem schedule_complete : ∀ v, v ∈ (0, 0) :: post := by decide

private theorem reject_zero : reject 3 C 0 = 0 :=
  reject_of_near 3 C 0 0 (by simp [C]) (by decide)

private theorem reject_near : reject 3 C nearWord = 0 :=
  reject_of_near 3 C nearWord 0 (by simp [C]) (by decide)

private theorem reject_far : reject 3 C farWord = 1 := by
  apply reject_of_far
  intro x hx
  have h : x = 0 := by simpa [C] using hx
  subst x
  decide

-- Physical source and target output shifts pollute both copied raw words.
example :
    faultCopies 3 [] post 0 0 1 1 (0 : W) 0 = nearWord ∧
      faultCopies 3 [] post 0 0 1 1 (0 : W) 1 = nearWord := by
  decide

-- Each of the actual table circuits independently tolerates that single
-- changed raw coordinate. No initially correct flag values are supplied.
example : flags 3 (fun j => FeedbackGate.schedulePerm (laneSchedule 3 C)
    (cleanLane 3 (faultCopies 3 [] post 0 0 1 1 (0 : W) j))) = 0 :=
  copy_fault_accepts 3 C 0 (by simp [C]) [] post 0 0 1 1 schedule_nodup schedule_complete

-- The live-reference matrix entry between two different accepted source
-- words survives the exact unnormalized flag branch.
example (ρ : Matrix (Input Bool J 3) (Input Bool J 3) ℂ) :
    (KrausFamily.single (controlBranch 3 Bool C 0)).map ρ
      (prepared 3 C (false, 0)) (prepared 3 C (true, nearWord)) =
      ρ (false, 0) (true, nearWord) := by
  rw [controlBranch_map_on_image, reject_zero, reject_near]
  rfl

example :
    (controlledPrepared 3 C 1 ((((false, (1 : W)), 0), farWord) :
      ControlInput Bool J 3)).1.1.2 = 0 := by
  rw [controlledPrepared_target, reject_far]
  funext j
  simp [FlaggedCoupling.offset, FlaggedCoupling.increment]

example :
    (controlledPrepared 3 C 1 ((((false, (1 : W)), 0), nearWord) :
      ControlInput Bool J 3)).1.1.2 = 1 := by
  rw [controlledPrepared_target, reject_near]
  funext j
  simp [FlaggedCoupling.offset, FlaggedCoupling.increment]

-- A single fault on a shared rejection flag can turn both control inputs
-- to zero. Both originally disabled coordinate additions now fire.
example :
    FlaggedCoupling.offset 3 (1 : W) (sharedFlagCopies 3 J (reject 3 C farWord) (-1)) 1 = 1 ∧
    FlaggedCoupling.offset 3 (1 : W) (sharedFlagCopies 3 J (reject 3 C farWord) 0) 1 = 0 := by
  rw [reject_far, sharedFlagCopies_eq, sharedFlagCopies_eq]
  constructor <;> funext j <;> simp [FlaggedCoupling.offset, FlaggedCoupling.increment]
