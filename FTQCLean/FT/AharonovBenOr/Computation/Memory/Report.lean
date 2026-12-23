/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Parallel
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Cancellation
import FTQCLean.FT.AharonovBenOr.Network.Response.VariationBound

/-!
# Signed bounds on a specific report on the joint memory clock
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock

variable [Fintype I] [DecidableEq I] [Fintype O]

omit [Fintype O] [Fintype I] in
theorem component_zero (T : (I → Mode) → O → ℝ) (o : O) (F : Finset I)
    (ht : ∀ E ⊆ F, T (mask (Seam.active I) E) o = 0) : paths T (Seam.active I) F o = 0 := by
  refine subdraw_unique (fun E => paths T (Seam.active I) E o) (fun _ => 0) F ?_
  intro S hS
  rw [← Finset.sum_apply, paths, subdraws, ht S hS, sum_const_zero]

theorem component_bound (T : (I → Mode) → O → ℝ) (o : O)
    (bad : Finset I → Prop) [DecidablePred bad]
    (he : ∀ F, ¬bad F → ∀ E ⊆ F, T (mask (Seam.active I) E) o = 0) :
    T (Seam.active I) o ≤ (variation O).size (∑ F with bad F, paths T (Seam.active I) F) := by
  have hh : T (Seam.active I) o = (∑ F with bad F, paths T (Seam.active I) F) o := by
    have hu : (∑ F, paths T (Seam.active I) F) = T (Seam.active I) := by
      simpa [inclusive] using total T (Seam.active I)
    have hz : (∑ F with ¬bad F, paths T (Seam.active I) F) o = 0 := by
      rw [Finset.sum_apply]
      exact sum_eq_zero fun F hF => component_zero T o F (he F (mem_filter.mp hF).2)
    rw [← sum_filter_add_sum_filter_not univ bad] at hu
    exact (congrFun hu o).symm.trans (by rw [Pi.add_apply, hz, add_zero])
  rw [hh]
  exact (le_abs_self _).trans (single_le_sum (f := fun z =>
    |(∑ F with bad F, paths T (Seam.active I) F) z|) (fun _ _ => abs_nonneg _) (mem_univ o))

variable {δ ρ : ℝ} [Fintype J]

theorem Family.measured (f : Family I J) (good : ∀ i, Charge (f.event i) δ ρ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ ρ) (M : (I → Mode) → O → ℝ)
    (hm : Bounded (variation O) (paths M (Seam.active I)) 1 δ)
    (T : Finset J) (o : O)
    (he : ∀ F, ¬ T ⊆ f.flags F → ∀ E ⊆ F, M (mask (Seam.active I) E) o = 0) :
    M (Seam.active I) o ≤ ρ ^ T.card := by
  classical
  have hp := f.parallel good hδ hr zero_le_one hm T
  rw [push_sum, mul_one] at hp
  exact (component_bound M o _ he).trans hp

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
