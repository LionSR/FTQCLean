/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Selection

/-!
# Exact mass of physical histories with a partner

The mass is charged under the original Bernoulli law on all
native preparation sites. No condition is imposed on the
unselected sites or on the rest of the computation.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m b : ℕ} {p : ℝ}

noncomputable def loss (p : ℝ) (m b : ℕ) := Odds.chance p (Trigger (m := m) b)

theorem large (p : ℝ) (size : 2 * (b + 2) ≤ m + 1) :
    loss p m b = Row.crossing p b (m + 1) (Row.stages m b) := by
  have e : Trigger (m := m) b = fun S => Row.Cross S b (Row.stages m b) :=
    funext fun _ => ite_eq_left size
  rw [loss,e]
  exact Row.exact_chance p (Row.size_of size)

theorem small (p : ℝ) (size : m + 1 < 2 * (b + 2)) :
    loss p m b = p ^ (m + 1) := by
  classical
  have e : Trigger (m := m) b = fun S => Row.short m ⊆ S :=
    funext fun _ => ite_eq_right (not_le_of_gt size)
  rw [loss,e,Odds.chance]
  have z := sum_faultWeight_superset (fun _ => p) (Row.short m)
  rw [prod_const, Row.short_card] at z
  refine Eq.trans ?_ z
  refine sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp only [mem_filter]

theorem range (hp : 0 ≤ p) (hu : p ≤ 1) (m b : ℕ) :
    0 ≤ loss p m b ∧ loss p m b ≤ 1 := by
  classical
  have w (S : Finset (Row.Site m)) : 0 ≤ weight p S :=
    faultWeight_nonneg (fun _ => hp) (fun _ => hu) S
  unfold loss Odds.chance
  refine ⟨sum_nonneg (fun S _ => w S),?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun S _ _ => w S)) (le_of_eq (sum_faultWeight _))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
