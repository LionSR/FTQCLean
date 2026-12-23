/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.SharedPairedHandoff

/-! # Intersections of actual shared native clocks -/

open Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {a b c : Bool → OwnedRecovery.NativeSchedule I p}
  {l m n : List I} {A : Type} [DecidableEq A]

local notation "L" => PairedClock a l
local notation "M" => PairedClock b m
local notation "N" => PairedClock c n
local notation "Time" => L ⊕ (M ⊕ N)

/-- The marked shared SUM is seen by both untruncated views, with the
identical location, and is charged only to the later region. -/
example (clock : Time ↪ A) (j : SUMClock I p m) :
    let x := clock (.inr (.inl (.inr j)))
    sumDraw (pipePost (firstWindow clock)) {x} = {j} ∧
      sumDraw (pipePre (secondWindow clock)) {x} = {j} ∧
      ({x} ∩ firstOnly clock) = ∅ ∧ ({x} ∩ secondRegion clock) = {x} := by
  intro x
  have hx : x ∈ secondRegion clock := (mem_secondRegion clock).mpr ⟨.inl (.inr j), rfl⟩
  have hn : x ∉ firstOnly clock := fun h =>
    Finset.disjoint_left.mp (disjoint_firstOnly_secondRegion clock) h hx
  refine ⟨sumDraw_singleton_gate (pipePost (firstWindow clock)) j,
    sumDraw_singleton_gate (pipePre (secondWindow clock)) j, ?_, ?_⟩
  · exact singleton_inter_of_notMem hn
  · exact singleton_inter_of_mem hx

/-- Distinct early and shared marks survive in distinct regions. -/
example (clock : Time ↪ A)
    (i : SUMClock I p l) (j : SUMClock I p m) :
    let x := clock (.inl (.inr i))
    let y := clock (.inr (.inl (.inr j)))
    ({x, y} ∩ firstOnly clock) = {x} ∧ ({x, y} ∩ secondRegion clock) = {y} := by
  intro x y
  have hx : x ∈ firstOnly clock := (mem_firstOnly clock).mpr ⟨.inr i, rfl⟩
  have hy : y ∈ secondRegion clock := (mem_secondRegion clock).mpr ⟨.inl (.inr j), rfl⟩
  have hdis := Finset.disjoint_left.mp (disjoint_firstOnly_secondRegion clock)
  have nx : x ∉ secondRegion clock := hdis hx
  have ny : y ∉ firstOnly clock := fun h => hdis h hy
  constructor
  · rw [insert_inter_of_mem hx, singleton_inter_of_notMem ny, insert_empty_eq]
  · rw [insert_inter_of_notMem nx, singleton_inter_of_mem hy]

/-- The actual raw-report fault history is identical on the two
views of a shared recovery occurrence. -/
example (clock : Time ↪ A) (j : Bool) (x : (b j).Clock) :
    ((pairedIncoming (pipePost (firstWindow clock))).tag j x =
      (pairedIncoming (pipePre (secondWindow clock))).tag j x) :=
  sharedRecoveryTag_eq clock j x
