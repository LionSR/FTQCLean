/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Folded

/-!
# Exactly the three stabilizer supplies used at a square port

Magic states are deliberately absent. A T supply must come from
a raw encoder or an accepted distillation attempt.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open SurfaceUniversal SurfaceGrowth PatchRegister
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Relay.Ledger (restrict)

inductive Kind
  | basis (plus : Bool)
  | y
  deriving DecidableEq, Fintype

namespace Kind

def target : Kind → Target
  | .basis false => .zero
  | .basis true => .plus
  | .y => .y

noncomputable def prepare (m : ℕ) : Kind → Recipe (SurfaceQubit m)
  | .basis p => (square m).circuit p
  | .y => Fold.prepareY m

noncomputable def model (m : ℕ) : (b : Kind) → (b.prepare m).Model
  | .basis false => ((square m).model false).restate (zero_phase m)
  | .basis true => ((square m).model true).restate (plus_phase m)
  | .y => Fold.model m

theorem goal (m : ℕ) (b : Kind) : (b.model m).goal = Target.ket m b.target := by
  rcases b with ⟨_|_⟩|_ <;> rfl

theorem size (m : ℕ) (b : Kind) :
    Fintype.card (b.prepare m).Event ≤ 85 * (Fintype.card (SurfaceQubit m) + 1) ^ 2 := by
  cases b with
  | basis p => exact ((square m).capacity p).trans (Nat.mul_le_mul_right _ (by decide))
  | y => exact Fold.capacity m

theorem count : Fintype.card Kind = 3 := by
  let e : Kind ≃ Option Bool := {
    toFun := fun | .basis p => some p | .y => none
    invFun := fun | some p => .basis p | none => .y
    left_inv := by rintro (b|_) <;> rfl
    right_inv := by rintro (_|b) <;> rfl }
  rw [Fintype.card_congr e]
  simp

end Kind

end LatticeSurgery.Seam.Parallel.Initialization
