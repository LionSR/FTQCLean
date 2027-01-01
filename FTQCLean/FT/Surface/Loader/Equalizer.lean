/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Odds

/-!
# An injection that removes the ambiguous support sets

When a history triggers, omit both tips and toggle the input.
Otherwise keep both arguments. The old input together with the
new arguments determines the original support. Every surviving
support lies outside the trigger and is at least as likely.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open ToggleLaw

variable {m b : ℕ} {p : ℝ} (S : Finset (Row.Site m))

open Classical in
noncomputable def reduce (b : ℕ) := if Trigger b S then S \ pins m b else S

open Classical in
noncomputable def switch (b : ℕ) (x : F2) := if Trigger b S then x + 1 else x

theorem outside (b : ℕ) : ¬ Trigger b (reduce S b) := by
  classical
  unfold reduce
  split
  · intro h
    obtain ⟨u,hu⟩ := nonempty m b
    exact (mem_sdiff.mp (required _ _ h hu)).2 hu
  assumption

theorem invert (b : ℕ) (x : F2) :
    (if switch S b x = x then reduce S b else reduce S b ∪ pins m b) = S := by
  classical
  by_cases h : Trigger b S
  · have e : x + 1 ≠ x := fun z => one_ne_zero (add_left_cancel (z.trans (add_zero x).symm))
    rw [switch, ite_eq_left h, ite_eq_right e, reduce, ite_eq_left h]
    exact sdiff_union_of_subset (required _ _ h)
  simp [switch,reduce,h]

theorem lighter (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (b : ℕ) :
    weight p S ≤ weight p (reduce S b) := by
  have sub : reduce S b ⊆ S := by
    unfold reduce
    split
    · exact sdiff_subset
    exact Subset.rfl
  rw [weight,weight,expand,expand]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    rw [factor]
    split <;> linarith
  intro i _
  rw [factor,factor]
  by_cases h : i ∈ reduce S b
  · rw [ite_eq_left h, ite_eq_left (sub h)]
  rw [ite_eq_right h]
  split <;> linarith

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
