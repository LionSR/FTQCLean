/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Load
import FTQCLean.FT.Surface.Register.Measurement
import FTQCLean.FT.Surface.Window.Preparation.Patch

/-!
# From a logical X displacement to the measured word

A computational-basis support statement survives arbitrary
phase errors even when the displaced vector has left the
quantum code. It suffices for the physical destructive read.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read

open SurfaceComputation.Window FrameDem

variable {m : ℕ}

def Class (a : F2) (ψ : PatchWord m → ℂ) : Prop :=
  ∀ y, ψ y ≠ 0 → y ∈ (surfaceCode m).C_Z.dual ∧ Readout.rawBit y = a

theorem target_zero : Class 0 (Target.ket m .zero) := by
  intro y hy
  constructor
  · by_contra hz
    exact hy (CSSCode.apply_eq_zero_of_mem_codeSpace _ (Target.mem m .zero) hz)
  by_contra hb
  exact hy (Register.Logical.ket_zero_of_ne 0 y (Ne.symm hb))

theorem goal_zero : Class 0 ((square m).goal false) := by
  obtain ⟨c,_,e⟩ := reverse (zero_phase m)
  intro y hy
  apply target_zero
  intro a
  exact hy (by rw [e, Pi.smul_apply, a, smul_zero])

theorem translated {x : PatchWord m} (z : PatchWord m) (c : ℂ) {a : F2}
    (code : x ∈ (surfaceCode m).C_Z.dual) (raw : Readout.rawBit x = a) :
    Class a (c • (Bell.pa (x,z) *ᵥ (square m).goal false)) := by
  intro y hy
  have nz : (square m).goal false (y + x) ≠ 0 := by
    intro h
    apply hy
    rw [Pi.smul_apply, Register.Factory.Prepared.Input.one]
    simp only [h, mul_zero, smul_zero]
  obtain ⟨hz,h⟩ := goal_zero (m := m) (y + x) nz
  have e : y + x + x = y := by rw [add_assoc, F2.vec_add_self, add_zero]
  constructor
  · exact e ▸ add_mem hz code
  have eq : Readout.rawBit (y + x + x) = Readout.rawBit (y + x) + Readout.rawBit x :=
    dotProduct_add _ _ _
  rwa [e, h, zero_add, raw] at eq

theorem flipped (z : PatchWord m) (c : ℂ) :
    Class 1 (c • (Bell.pa (xL m m,z) *ᵥ (square m).goal false)) := by
  have xl : xL m m = surfaceXLog m := by
    funext x
    cases x with
    | inl p => simp [xL, surfaceXLog]
    | inr p => rfl
  rw [xl]
  apply translated z c (surfaceXLog_mem_dual_C_Z m)
  rw [Readout.rawBit, dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogRight]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Read
