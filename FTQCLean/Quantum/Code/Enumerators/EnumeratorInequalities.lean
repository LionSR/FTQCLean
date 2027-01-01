/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic

/-!
# The inequalities of Theorem 7.7 alone exclude no parameters

Theorem 7.7 says that the coefficients of the two weight enumerators of an `((n, K, d))` code
satisfy `A₀ = B₀ = 1`, `0 ≤ A_j ≤ B_j`, and `A_j = B_j` for `j < d`
(`QCode.weightCoeff_zero` and the statements after it in
`FTQCLean.Quantum.Code.Enumerators.WeightEnumerator`). These conditions alone have a solution for
all parameters: the one with `A_j = B_j = 0` for all `j > 0`. Bounds on codes arise only with the
quantum MacWilliams identity, which couples `A` and `B`
(`FTQCLean.Quantum.Code.Enumerators.LinearProgramming`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
the introduction of Section 7.4.2.
-/

namespace QCode

/-- **The conditions of Theorem 7.7 have a solution for all parameters** (Gottesman,
Section 7.4.2): for every length `n` and every distance `d` there are real coefficients with
`A₀ = B₀ = 1`, `0 ≤ A_j ≤ B_j`, `A_j = B_j` for `j < d`, and `A_j = B_j = 0` beyond the length. The
dimension `K` does not occur in the conditions. -/
theorem exists_enumerator_inequalities (n d : ℕ) :
    ∃ A B : ℕ → ℝ, A 0 = 1 ∧ B 0 = 1 ∧ (∀ j, 0 ≤ A j ∧ A j ≤ B j) ∧ (∀ j < d, A j = B j) ∧
      ∀ j, n < j → A j = 0 ∧ B j = 0 := by
  refine ⟨fun j => if j = 0 then 1 else 0, fun j => if j = 0 then 1 else 0, rfl, rfl,
    fun j => ⟨?_, le_rfl⟩, fun _ _ => rfl, fun j hj => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · have : j ≠ 0 := by omega
    simp [this]

end QCode
