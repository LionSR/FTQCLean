/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Equalizer

/-!
# A common upper bound for the two shifted input laws

For every bit and every original support the reduced support
has enough probability. The common bound has total mass one
minus the physical trigger probability per shifted bit.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m b : ℕ} {p : ℝ} (S : Finset (Row.Site m))

open Classical in
noncomputable def cap (p : ℝ) (b : ℕ) := if Trigger b S then 0 else weight p S

theorem cap_mass (p : ℝ) (m b : ℕ) :
    ∑ S : Finset (Row.Site m), cap S p b = 1 - loss p m b := by
  classical
  rw [eq_sub_iff_add_eq, loss, Odds.chance, sum_filter, ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun T _ => ?_) (sum_faultWeight (fun _ : Row.Site m => p))
  by_cases h : Trigger b T <;> simp [cap,h,weight]

theorem cap_nn (hp : 0 ≤ p) (hu : p ≤ 1) (b : ℕ) : 0 ≤ cap S p b := by
  unfold cap
  split
  · exact le_rfl
  exact faultWeight_nonneg (fun _ => hp) (fun _ => hu) S

theorem domination (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (b : ℕ) :
    weight p S ≤ cap (reduce S b) p b := by
  rw [cap,ite_eq_right (outside S b)]
  exact lighter S hp hu b

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
