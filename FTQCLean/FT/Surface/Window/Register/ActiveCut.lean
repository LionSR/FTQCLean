/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Residual
import FTQCLean.FT.Surface.Window.Register.During

/-!
# Lost-carry regression in the deployed preparation decoder

A single noisy read at the second Z scan leaves its other detector
at the next cut. Clearing the state spuriously changes that residual
on every branch of positive mass. All branches together have mass one.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem
open Detector (band changes rows slice)

namespace Patch.Spike

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z)
    (h : 2 ≤ Fintype.card P) (c : Z) (b : ℕ)

/-- The state reached by the finite controller just before testing the
first candidate at the cut. Erase only the carry and restart that solve. -/
def CounterCut (r : Tape P X Z) : Prop :=
  let z := fun i => (r i).1
  let A := B.x
  let D := band A.H true (Fintype.card P)
  let j : D.Rows 2 b :=
    ⟨(⟨2, by omega⟩, c), by change 2 ≤ 2 ∧ 2 < 2 + b + 1; omega⟩
  let u := A.drive true b z 2
  let a := A.beginAt true b 2 u
  let reset := A.beginAt true b 2 (u.1, u.2.1, 0, u.2.2.2)
  (A.step true b z)^[A.elapsed true b 2] (A.idle true b) =
      .inr (.inl ⟨⟨2, by omega⟩, a⟩) ∧
    A.During true b z (.inr (.inl ⟨⟨2, by omega⟩, a⟩)) ∧
    a.2.2.1.val = 0 ∧ a.2.1 j = 0 ∧ reset.2.1 j = 1

def Handoff (r : Tape P X Z) : Prop :=
  let z := fun i => (r i).1
  let y := changes true z
  let s := B.x.drive true b z 2
  (z 0 c, z (second h) c, z ⟨2, by omega⟩ c) = (0, 1, 0) ∧
  (y (⟨1, by omega⟩, c), y (⟨2, by omega⟩, c)) = (1, 1) ∧
  s.2.2.1 ⟨(⟨2, by omega⟩, c), rfl⟩ = 1 ∧
  nextRow B h c b s.1 s.2.2.1 = 0 ∧ nextRow B h c b s.1 0 = 1 ∧ CounterCut B h c b r

theorem every_tape (hb : 4 ≤ b) (r : Tape P X Z)
    (pos : 0 < mass (B.vector false b (fault B (second h) c) r)) : Handoff B h c b r := by
  let z := fun i => (r i).1
  let y := changes true z
  let D := band B.x.H true (Fintype.card P)
  let i : Fin (Fintype.card P + 2) := ⟨1, by omega⟩
  let j : D.Edge 2 := ⟨(⟨2, by omega⟩, c), rfl⟩
  obtain ⟨hx, hy⟩ := endpoints B h c b r pos
  have a : y (i, c) = 1 := (Prod.mk.inj hy).1
  have u : y j.val = 1 := (Prod.mk.inj hy).2
  have e : D.state b y 2 j = 1 :=
    (D.early hb (support_bound B (second h) c) (detector_eq B (second h) c b r pos)
      (j := (i, c)) (by change 1 < 2; omega) (a.trans_ne one_ne_zero) j).trans u
  let s := B.x.drive true b z 2
  have t : s.2.2.1 j = 1 ∧ nextRow B h c b s.1 s.2.2.1 = 0 ∧
      nextRow B h c b s.1 0 = 1 := by
    unfold s
    rw [Checks.drive_eq, Band.sweep_eq]
    dsimp only
    rw [next_eq, next_eq]
    change D.state b y 2 j = 1 ∧ y j.val + D.state b y 2 j = 0 ∧ y j.val + 0 = 1
    rw [e, u, CharTwo.add_self_eq_zero, add_zero]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨hx, hy, t.1, t.2.1, t.2.2, ?_, ?_, rfl, t.2.1, t.2.2⟩
  · rw [Checks.reaches _ _ _ _ _ (by omega), Checks.launch, dite_eq_left (by omega)]
  have live := B.x.during true b z 2 (by omega)
  rw [Checks.launch, dite_eq_left (by omega)] at live
  exact live

theorem unit_test (hb : 4 ≤ b) :
    let f := fault B (second h) c
    (∑ r, mass (B.vector false b f r)) = 1 ∧
      ∀ r, 0 < mass (B.vector false b f r) → Handoff B h c b r :=
  ⟨(B.buffered false b _).total, every_tape B h c b hb⟩

end Patch.Spike

end LatticeSurgery.Seam.Parallel.Initialization
