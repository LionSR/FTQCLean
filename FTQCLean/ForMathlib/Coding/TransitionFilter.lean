/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChebyshevFilter

/-!
# A polynomial for shell transitions

The Dirichlet kernel is a degree-`h` polynomial in the cosine, with
endpoint value `2h+1`. After affine substitution we get a squared
response bounded both by the endpoint value squared and by `N/j`
at distance `j` from that endpoint.
-/

open Real

namespace Polynomial.HammingFilter

open Chebyshev

private noncomputable def dirichlet : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 => dirichlet m + C 2 * T ℝ (m + 1 : ℕ)

private theorem dirichlet_degree (m : ℕ) : (dirichlet m).natDegree ≤ m := by
  induction m with
  | zero => simp [dirichlet]
  | succ m ih =>
    rw [dirichlet]
    refine (natDegree_add_le _ _).trans (max_le (by omega) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_T _ _).le

private theorem dirichlet_one (m : ℕ) :
    (dirichlet m).eval 1 = 2 * (m : ℝ) + 1 := by
  induction m with
  | zero => simp [dirichlet]
  | succ m ih =>
    rw [dirichlet, eval_add, eval_mul, eval_C, T_eval_one, ih, Nat.cast_succ]
    ring

private theorem dirichlet_le (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(dirichlet m).eval x| ≤ 2 * (m : ℝ) + 1 := by
  induction m with
  | zero => simp [dirichlet]
  | succ m ih =>
    rw [dirichlet, eval_add, eval_mul, eval_C, Nat.cast_succ (R := ℝ)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_eval_T_real_le_one ((m + 1 : ℕ) : ℤ) hx]

private theorem sin_dirichlet (m : ℕ) (a : ℝ) :
    sin a * (dirichlet m).eval (cos (2 * a)) = sin ((2 * m + 1) * a) := by
  induction m with
  | zero => simp [dirichlet]
  | succ m ih =>
    rw [dirichlet, eval_add, eval_mul, eval_C, T_real_cos, Int.cast_natCast, Nat.cast_succ,
      mul_add (sin a), ih, ← mul_assoc (sin a), mul_comm (sin a), two_mul_sin_mul_cos,
      show a - (m + 1 : ℝ) * (2 * a) = -((2 * m + 1) * a) by ring, sin_neg,
      show a + (m + 1 : ℝ) * (2 * a) = (2 * ((m : ℝ) + 1) + 1) * a by ring]
    ring

/-- A polynomial with endpoint `2m+1` at input `b`, with uniform and
inverse-linear bounds on the square to its right. -/
theorem exists_transition_filter (N b m : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval (b : ℝ) = 2 * (m : ℝ) + 1 ∧
      ∀ j : ℕ, b ≤ j → j ≤ N →
        p.eval (j : ℝ) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 2 ∧
        (j - b : ℝ) * p.eval (j : ℝ) ^ 2 ≤ N := by
  let p := (dirichlet m).comp (1 - C (2 / (N : ℝ)) * (X - C (b : ℝ)))
  refine ⟨p, ?_, by simp [p, dirichlet_one], fun j hj hj' => ?_⟩
  · have hh : (1 - C (2 / (N : ℝ)) * (X - C (b : ℝ))).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
    unfold p
    rw [natDegree_comp]
    exact (Nat.mul_le_mul (dirichlet_degree m) hh).trans_eq (Nat.mul_one _)
  rcases eq_or_lt_of_le hj with h | h
  · subst j
    simp [p, dirichlet_one]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hj₀ : (b : ℝ) < j := by exact_mod_cast h
  have hj₁ : (j : ℝ) ≤ N := by exact_mod_cast hj'
  let x := 1 - 2 / (N : ℝ) * ((j : ℝ) - b)
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_le]
    constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  have hp : p.eval (j : ℝ) = (dirichlet m).eval x := by simp [x, p]
  rw [hp]
  refine ⟨by simpa using pow_le_pow_left₀ (abs_nonneg _) (dirichlet_le m hx) 2, ?_⟩
  let a := arccos x / 2
  have hc : cos (2 * a) = x := by
    rw [show 2 * a = arccos x by unfold a; ring]
    exact cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  have he : (j : ℝ) - b = N * sin a ^ 2 := by
    rw [cos_two_mul_eq_one_sub] at hc
    unfold x at hc
    field_simp at hc
    linarith
  rw [he, mul_assoc, ← mul_pow, ← hc, sin_dirichlet]
  exact mul_le_of_le_one_right hn.le (sin_sq_le_one _)

end Polynomial.HammingFilter
