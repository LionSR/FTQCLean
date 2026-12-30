/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.SLThreePlane
import Mathlib.Tactic.FinCases

/-!
# Ten row additions suffice in the three-dimensional special linear group

An explicit bounded-generation argument over any field, for use in
the spectral estimate. Make a nonzero auxiliary entry, use it to make
the diagonal one and clear its column. After repeating in the lower
two rows, the determinant fixes the last diagonal entry.
-/

open Matrix

namespace SLThree

variable {F : Type*} [Field F] {i j k : Fin 3} {m : ℕ}

/-- A sequence of `m` elementary row additions. A zero multiple is allowed. -/
inductive Adds (M : Mat F) : ℕ → Mat F → Prop
  | start : Adds M 0 M
  | step {n : ℕ} {N : Mat F} {i j : Fin 3} (prev : Adds M n N)
      (h : i ≠ j) (c : F) : Adds M (n+1) (elem h c * N)

variable {M N : Mat F}

@[simp] theorem add_row (h : i ≠ j) (r : F) (M : Mat F) (b : Fin 3) :
    (elem h r * M).val i b = M.val i b + r * M.val j b :=
  transvection_mul_apply_same i j b r M.val

@[simp] theorem other_row (h : i ≠ j) (r : F) (M : Mat F) (b : Fin 3) (hk : k ≠ i) :
    (elem h r * M).val k b = M.val k b :=
  transvection_mul_apply_of_ne i j k b hk r M.val

private theorem first_pivot (M : Mat F) :
    ∃ N, Adds M 1 N ∧ N.val 1 0 ≠ 0 := by
  by_cases h : M.val 1 0 = 0
  · by_cases h₀ : M.val 0 0 = 0
    · have h₂ : M.val 2 0 ≠ 0 := by
        intro he
        have hdet : M.val.det = 1 := M.property
        rw [det_fin_three] at hdet
        simp [h₀,h,he] at hdet
      refine ⟨_,(Adds.start (M := M)).step (by decide : (1 : Fin 3) ≠ 2) 1,?_⟩
      simpa [h] using h₂
    · refine ⟨_,(Adds.start (M := M)).step (by decide : (1 : Fin 3) ≠ 0) 1,?_⟩
      simpa [h] using h₀
  · refine ⟨_,(Adds.start (M := M)).step (by decide : (1 : Fin 3) ≠ 0) 0,?_⟩
    simpa using h

private theorem first_column (M : Mat F) :
    ∃ N, Adds M 4 N ∧ N.val 0 0 = 1 ∧ N.val 1 0 = 0 ∧ N.val 2 0 = 0 := by
  obtain ⟨P,hP,h⟩ := first_pivot M
  have e := hP.step (by decide : (0 : Fin 3) ≠ 1) ((1 - P.val 0 0) / P.val 1 0)
  have e' := e.step (by decide : (1 : Fin 3) ≠ 0) (-P.val 1 0)
  refine ⟨_,e'.step (by decide : (2 : Fin 3) ≠ 0) (-P.val 2 0),?_⟩
  simp [show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,div_mul_cancel₀ _ h]

/-- The first column already has its final value. -/
def First (N : Mat F) := N.val 0 0 = 1 ∧ N.val 1 0 = 0 ∧ N.val 2 0 = 0

private theorem second_pivot (hN : Adds M m N) (hf : First N) :
    ∃ P, Adds M (m+1) P ∧ First P ∧ P.val 2 1 ≠ 0 := by
  obtain ⟨h₀,h₁,h₂⟩ := hf
  by_cases h : N.val 2 1 = 0
  · have hn : N.val 1 1 ≠ 0 := by
      intro he
      have hdet : N.val.det = 1 := N.property
      rw [det_fin_three] at hdet
      simp [h₁,h₂,h,he] at hdet
    refine ⟨_,hN.step (by decide : (2 : Fin 3) ≠ 1) 1,?_⟩
    simp [First,h₀,h₁,h₂,h,hn,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]
  · exact ⟨_,hN.step (by decide : (2 : Fin 3) ≠ 1) 0,by simpa [First,h₀,h₁,h₂] using h⟩

private theorem first_two_columns (M : Mat F) :
    ∃ N, Adds M 8 N ∧ First N ∧ N.val 0 1 = 0 ∧ N.val 1 1 = 1 ∧ N.val 2 1 = 0 := by
  obtain ⟨P,hP,hf⟩ := first_column M
  obtain ⟨Q,hQ,⟨h₀,h₁,h₂⟩,h⟩ := second_pivot hP hf
  have e := hQ.step (by decide : (1 : Fin 3) ≠ 2) ((1 - Q.val 1 1) / Q.val 2 1)
  have e' := e.step (by decide : (2 : Fin 3) ≠ 1) (-Q.val 2 1)
  refine ⟨_,e'.step (by decide : (0 : Fin 3) ≠ 1) (-Q.val 0 1),?_⟩
  simp [First,h₀,h₁,h₂,show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,show (2 : Fin 3) ≠ 1 by decide,div_mul_cancel₀ _ h]

/-- **Ten elementary row additions reduce any element of `SL₃(F)` to
the identity.** This bound is independent of the field. -/
theorem ten_steps (M : Mat F) : Adds M 10 1 := by
  obtain ⟨P,hP,⟨h₀,h₁,h₂⟩,e₀,e₁,e₂⟩ := first_two_columns M
  have hh : P.val 2 2 = 1 := by
    have hdet : P.val.det = 1 := P.property
    rw [det_fin_three] at hdet
    simpa [h₀,h₁,h₂,e₀,e₁,e₂] using hdet
  have t := hP.step (by decide : (0 : Fin 3) ≠ 2) (-P.val 0 2)
  have u := t.step (by decide : (1 : Fin 3) ≠ 2) (-P.val 1 2)
  convert u using 1
  apply Subtype.ext
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h₀,h₁,h₂,e₀,e₁,e₂,hh]

end SLThree
