/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Selection

/-!
# Opposite inputs can release the very same quantum ray

The paired draw omits exactly the mandatory tips. All other
physical faults agree, including each required internal pulse.
The two private quantum tapes may differ. The proof applies to
every positive-weight tape in each draw.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared

variable {m : ℕ} (b : ℕ) (S : Finset (Row.Site m))

theorem toggled (m : ℕ) (x : F2) :
    Basis.kick m x + (xL m m, 0) = Basis.kick m (x + 1) := by
  have xl : xL m m = surfaceXLog m := by
    funext q
    cases q with
    | inl a => simp [xL, surfaceXLog]
    | inr a => rfl
  rw [xl]
  rcases F2.eq_zero_or_eq_one x with rfl|rfl
  · simp [Basis.kick]
  simp [Basis.kick,CharTwo.add_self_eq_zero,F2.vec_add_self]

theorem collision (x : F2) (h : Trigger b S) :
    ∃ u : Square m, (draw b (pulse b S) x).Ensures
          (fun a => Scanned.Phase a.ket u.ket) ∧
        (draw b (pulse b (S \ pins m b)) (x + 1)).Ensures
          (fun a => Scanned.Phase a.ket u.ket) := by
  refine ⟨released (x + 1) (phaseMask (square m) b (pulse b S)),
    drawn b _ _ (full b S h) (toggled m x),?_⟩
  rw [← mask b S]
  exact drawn b _ _ (empty b S) (by simp)

def Blind {Y : Type} (f : Square m → Y → ℝ) :=
  ∀ a u : Square m, Scanned.Phase a.ket u.ket → f a = f u

theorem collapse {Y : Type} (f : Square m → Y → ℝ) (hf : Blind f)
    (M : Draw (Square m)) {u : Square m}
    (h : M.Ensures (fun a => Scanned.Phase a.ket u.ket)) (y : Y) :
    M.expect (fun a => f a y) = f u y := by
  refine Eq.trans ?_ (Draw.expect_const M (f u y))
  unfold Draw.expect
  refine sum_congr rfl fun r _ => ?_
  rcases (M.nonneg r).eq_or_lt with z|l
  · rw [← z,zero_mul,zero_mul]
  exact congrArg (M.weight r * ·) (congrFun (hf _ _ (h r l)) y)

theorem indistinguishable {Y : Type} (f : Square m → Y → ℝ) (hf : Blind f)
    (x : F2) (h : Trigger b S) (y : Y) :
    (draw b (pulse b S) x).expect (fun a => f a y) =
      (draw b (pulse b (S \ pins m b)) (x + 1)).expect (fun a => f a y) := by
  obtain ⟨u,a,c⟩ := collision b S x h
  exact (collapse f hf _ a _).trans (collapse f hf _ c _).symm

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
