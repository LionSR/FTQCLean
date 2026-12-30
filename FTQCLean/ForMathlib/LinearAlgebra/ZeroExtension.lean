/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Matrix.Mul

/-! # Extension by zero along an embedding -/

open Finset

namespace Function.Embedding

variable {Q B R : Type*}

/-- Adding an embedded vector changes precisely the indicated coordinates
by the given amounts. No finiteness is required. -/
theorem eq_add_extend_iff [AddZeroClass R] (j : Q ↪ B) (x : Q → R) (y s : B → R) :
    y = s + Function.extend j x 0 ↔
      (∀ q, q ∉ Set.range j → y q = s q) ∧ y ∘ j = s ∘ j + x := by
  constructor
  · rintro rfl
    refine ⟨fun q hq => ?_, funext fun i => ?_⟩
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ hq, Pi.zero_apply, add_zero]
    · simp [j.injective.extend_apply]
  · rintro ⟨h, h'⟩
    funext q
    by_cases hq : q ∈ Set.range j
    · obtain ⟨i, rfl⟩ := hq
      rw [Pi.add_apply, j.injective.extend_apply]
      exact congrFun h' i
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ hq, Pi.zero_apply, add_zero, h q hq]

/-- Extension by zero is adjoint to restriction to the selected coordinates. -/
theorem extend_dotProduct [Fintype Q] [Fintype B] [NonUnitalNonAssocSemiring R]
    (j : Q ↪ B) (z : Q → R) (s : B → R) :
    Function.extend j z 0 ⬝ᵥ s = z ⬝ᵥ (s ∘ j) := by
  classical
  refine (Finset.sum_of_injOn j j.injective.injOn (fun _ _ => mem_univ _) (fun q _ hq => ?_)
    fun i _ => ?_).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hq ⟨i, mem_coe.2 (mem_univ _), hi⟩,
      Pi.zero_apply, zero_mul]
  · rw [j.injective.extend_apply, Function.comp_apply]

end Function.Embedding
