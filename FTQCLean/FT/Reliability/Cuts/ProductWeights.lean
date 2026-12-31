/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Changing a single factor of a product measure

The weights need not be normalised, except for the factor being integrated out.
-/

namespace Reliability

open Finset Function

variable {G R : Type*} [Fintype G]

/-- Weight of a configuration of a finite collection of independent coordinates. -/
noncomputable def mass (w : G → R → ℝ) (x : G → R) : ℝ := ∏ j, w j (x j)

theorem mass_nonneg {w : G → R → ℝ} (hw : ∀ j r, 0 ≤ w j r) (x : G → R) :
    0 ≤ mass w x :=
  prod_nonneg fun j _ ↦ hw j _

variable [DecidableEq G] [Fintype R]

private def exchange (i : G) : R × (G → R) ≃ R × (G → R) :=
  Involutive.toPerm (fun z ↦ (z.2 i, update z.2 i z.1)) (by
    rintro ⟨r, x⟩
    simp [update_idem])

/-- Change one factor by averaging over the new label after suppressing the old one.
This identity also applies when some of the weights vanish. -/
theorem sum_mass_change {w v : G → R → ℝ} {i : G}
    (hne : ∀ j, j ≠ i → w j = v j) (hone : ∑ r, v i r = 1) (f : (G → R) → ℝ) :
    ∑ x, mass w x * f x = ∑ r, w i r * ∑ x, mass v x * f (update x i r) := by
  calc
    _ = ∑ z : R × (G → R), v i z.1 * (mass w z.2 * f z.2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, ← sum_mul, hone, one_mul]
    _ = ∑ z : R × (G → R), w i z.1 * (mass v z.2 * f (update z.2 i z.1)) := by
      refine Fintype.sum_equiv (exchange i) _ _ ?_
      rintro ⟨r, x⟩
      change v i r * (mass w x * f x) =
        w i (x i) * (mass v (update x i r) * f (update (update x i r) i (x i)))
      rw [update_idem, update_eq_self]
      have h : ∏ j ∈ univ.erase i, v j (update x i r j) =
          ∏ j ∈ univ.erase i, w j (x j) := by
        refine prod_congr rfl fun j hj ↦ ?_
        have hji := (mem_erase.mp hj).1
        rw [update_of_ne hji, hne j hji]
      unfold mass
      rw [← mul_prod_erase univ (fun j ↦ w j (x j)) (mem_univ i),
        ← mul_prod_erase univ (fun j ↦ v j (update x i r j)) (mem_univ i), h, update_self]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [mul_sum]

/-- Concentration of a product of point masses. -/
theorem sum_mass_point [DecidableEq R] (x : G → R) (f : (G → R) → ℝ) :
    ∑ y, mass (fun j r ↦ if r = x j then 1 else 0) y * f y = f x := by
  rw [sum_eq_single x]
  · simp [mass]
  · intro y _ h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hz : mass (fun j r ↦ if r = x j then 1 else 0) y = 0 :=
      prod_eq_zero (mem_univ j) (ite_eq_right hj)
    rw [hz, zero_mul]
  · simp

end Reliability
