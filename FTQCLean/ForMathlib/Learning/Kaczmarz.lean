/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The randomized Kaczmarz method

We solve a consistent linear system `⟪aᵢ, x⟫ = bᵢ` (`i : ι`), with nonzero rows `aᵢ` in a real
inner product space `E` and a solution `x⋆`. The Kaczmarz step for row `i` projects onto the
hyperplane of that equation: `x ↦ x + (bᵢ - ⟪aᵢ, x⟫)/‖aᵢ‖² · aᵢ`. The *randomized* method of
Strohmer and Vershynin draws row `i` with probability `pᵢ = ‖aᵢ‖² / ‖A‖_F²` at each step,
independently, where `‖A‖_F² = ∑ᵢ ‖aᵢ‖²`.

**Theorem** (`Kaczmarz.expected_le`; Strohmer–Vershynin 2009). If the rows satisfy the lower
frame bound `∑ᵢ ⟪aᵢ, e⟫² ≥ σ² ‖e‖²` (i.e. `σ` is the least singular value of `A`), then after
`T` steps `𝔼 ‖x_T - x⋆‖² ≤ (1 - σ²/‖A‖_F²)^T ‖x₀ - x⋆‖²`. The rate depends only on the
scaled condition number `‖A‖_F / σ`, not on the number of equations.

**Proof.** The error `e = x - x⋆` evolves by the orthogonal projection
`Πᵢ e = e - ⟪aᵢ, e⟫/‖aᵢ‖² aᵢ` (`Kaczmarz.step_sub`), with `‖Πᵢ e‖² = ‖e‖² - ⟪aᵢ, e⟫²/‖aᵢ‖²`.
Averaging with the weights `pᵢ` the subtracted terms add up to `∑ᵢ ⟪aᵢ, e⟫² / ‖A‖_F²`, at
least `σ²/‖A‖_F² · ‖e‖²` (`Kaczmarz.avg_le`). The expectation over i.i.d. row sequences
satisfies the first-step recursion `𝔼_T(e) = ∑ᵢ pᵢ 𝔼_{T-1}(Πᵢ e)` (`Kaczmarz.expect_succ`);
induct on `T`.

## References

* S. Kaczmarz, *Angenäherte Auflösung von Systemen linearer Gleichungen*, Bull. Int. Acad. Pol.
  Sci. Lett. A 35 (1937).
* T. Strohmer and R. Vershynin, *A randomized Kaczmarz algorithm with exponential convergence*,
  J. Fourier Anal. Appl. 15 (2009).
-/

open Finset

namespace Kaczmarz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] (a : ι → E)

/-- The squared Frobenius norm `‖A‖_F² = ∑ᵢ ‖aᵢ‖²`. -/
def frob : ℝ := ∑ i, ‖a i‖ ^ 2

/-- The Strohmer–Vershynin sampling probabilities `pᵢ = ‖aᵢ‖² / ‖A‖_F²`. -/
noncomputable def p (i : ι) : ℝ := ‖a i‖ ^ 2 / frob a

/-- The Kaczmarz step for row `i` and right-hand side `b`. -/
noncomputable def step (b : ι → ℝ) (i : ι) (x : E) : E :=
  x + ((b i - inner ℝ (a i) x) / ‖a i‖ ^ 2) • a i

/-- The projection of an error vector along row `i`. -/
noncomputable def proj (i : ι) (e : E) : E := e - (inner ℝ (a i) e / ‖a i‖ ^ 2) • a i

omit [Fintype ι] in
/-- For a consistent system, the error after a step is the projection of the error. -/
theorem step_sub (b : ι → ℝ) (xs : E) (hb : ∀ i, b i = inner ℝ (a i) xs) (i : ι) (x : E) :
    step a b i x - xs = proj a i (x - xs) := by
  simp only [step, proj, hb, inner_sub_right, sub_div, sub_smul]
  abel

omit [Fintype ι] in
theorem norm_proj_sq (ha : ∀ i, a i ≠ 0) (i : ι) (e : E) :
    ‖proj a i e‖ ^ 2 = ‖e‖ ^ 2 - inner ℝ (a i) e ^ 2 / ‖a i‖ ^ 2 := by
  have hn : ‖a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha i))
  rw [proj, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
theorem frob_pos [Nonempty ι] (ha : ∀ i, a i ≠ 0) : 0 < frob a :=
  sum_pos (fun i _ => pow_pos (norm_pos_iff.mpr (ha i)) 2) univ_nonempty

omit [InnerProductSpace ℝ E] in
theorem p_nonneg (i : ι) : 0 ≤ p a i :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem sum_p [Nonempty ι] (ha : ∀ i, a i ≠ 0) : ∑ i, p a i = 1 := by
  simp only [p, ← sum_div]; exact div_self (frob_pos a ha).ne'

/-- **One step in expectation**: `∑ᵢ pᵢ ‖Πᵢ e‖² ≤ (1 - σ²/‖A‖_F²) ‖e‖²`. -/
theorem avg_le [Nonempty ι] (ha : ∀ i, a i ≠ 0) {σ2 : ℝ}
    (hσ : ∀ e : E, σ2 * ‖e‖ ^ 2 ≤ ∑ i, inner ℝ (a i) e ^ 2) (e : E) :
    ∑ i, p a i * ‖proj a i e‖ ^ 2 ≤ (1 - σ2 / frob a) * ‖e‖ ^ 2 := by
  have hF := frob_pos a ha
  have : ∑ i, p a i * ‖proj a i e‖ ^ 2 =
      ‖e‖ ^ 2 - (∑ i, inner ℝ (a i) e ^ 2) / frob a := by
    have key : ∀ i, p a i * ‖proj a i e‖ ^ 2 =
        p a i * ‖e‖ ^ 2 - inner ℝ (a i) e ^ 2 / frob a := by
      intro i
      have hn : ‖a i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha i))
      rw [norm_proj_sq a ha]
      simp only [p]
      field_simp
      rw [mul_sub, mul_div_cancel₀ _ hn]
    simp only [key, sum_sub_distrib, ← sum_mul, sum_p a ha, one_mul, ← sum_div]
  rw [this, sub_mul, one_mul, div_mul_eq_mul_div]
  have := div_le_div_of_nonneg_right (hσ e) hF.le
  linarith

/-- Run the error projections along a list of rows, first row first. -/
noncomputable def run : List ι → E → E
  | [], e => e
  | i :: l, e => run l (proj a i e)

/-- The expected squared error after `T` random steps, starting from error `e`:
`𝔼 ‖e_T‖² = ∑_{x : Fin T → ι} (∏ⱼ p_{xⱼ}) ‖Π_{x_{T-1}} ⋯ Π_{x₀} e‖²`. -/
noncomputable def expect (T : ℕ) (e : E) : ℝ :=
  ∑ x : Fin T → ι, (∏ j, p a (x j)) * ‖run a (List.ofFn x) e‖ ^ 2

/-- **First-step recursion** for the expectation over i.i.d. row sequences. -/
theorem expect_succ (T : ℕ) (e : E) :
    expect a (T + 1) e = ∑ i, p a i * expect a T (proj a i e) := by
  simp only [expect]
  rw [← (Fin.consEquiv fun _ : Fin (T + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_succ, run]
  ring

theorem expect_zero (e : E) : expect a 0 e = ‖e‖ ^ 2 := by
  simp [expect, run]

/-- **Strohmer–Vershynin**: `𝔼 ‖e_T‖² ≤ (1 - σ²/‖A‖_F²)^T ‖e‖²`. -/
theorem expect_le [Nonempty ι] (ha : ∀ i, a i ≠ 0) {σ2 : ℝ}
    (hσ : ∀ e : E, σ2 * ‖e‖ ^ 2 ≤ ∑ i, inner ℝ (a i) e ^ 2) (T : ℕ) (e : E) :
    expect a T e ≤ (1 - σ2 / frob a) ^ T * ‖e‖ ^ 2 := by
  set c := 1 - σ2 / frob a
  induction T generalizing e with
  | zero => simp [expect_zero]
  | succ T ih =>
    rw [expect_succ]
    have h1 : ∑ i, p a i * expect a T (proj a i e) ≤ ∑ i, p a i * (c ^ T * ‖proj a i e‖ ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (p_nonneg a i)
    have h2 := avg_le a ha hσ e
    have h0 : 0 ≤ ∑ i, p a i * ‖proj a i e‖ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (p_nonneg a i) (sq_nonneg _)
    have h3 : ∑ i, p a i * (c ^ T * ‖proj a i e‖ ^ 2) =
        c ^ T * ∑ i, p a i * ‖proj a i e‖ ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h3] at h1
    refine h1.trans ?_
    rcases le_or_gt 0 (c ^ T) with hc | hc
    · calc c ^ T * ∑ i, p a i * ‖proj a i e‖ ^ 2 ≤ c ^ T * (c * ‖e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 hc
        _ = _ := by ring
    · -- `c^T < 0` forces `c < 0`, and then `e = 0`
      have hcneg : c < 0 := by
        by_contra hc0
        push Not at hc0
        exact absurd (pow_nonneg hc0 T) (not_le.mpr hc)
      have he : ‖e‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖e‖]
      have hs : ∑ i, p a i * ‖proj a i e‖ ^ 2 = 0 := by nlinarith
      rw [hs, he]; simp

/-- **Randomized Kaczmarz converges linearly in expectation**: for the iterates
`x_T = step_{i_{T-1}} ⋯ step_{i₀} x₀` with i.i.d. rows `iⱼ ~ p`,
`𝔼 ‖x_T - x⋆‖² ≤ (1 - σ²/‖A‖_F²)^T ‖x₀ - x⋆‖²`. -/
theorem expected_le [Nonempty ι] (ha : ∀ i, a i ≠ 0) {σ2 : ℝ}
    (hσ : ∀ e : E, σ2 * ‖e‖ ^ 2 ≤ ∑ i, inner ℝ (a i) e ^ 2) (b : ι → ℝ) (xs : E)
    (hb : ∀ i, b i = inner ℝ (a i) xs) (x₀ : E) (T : ℕ) :
    ∑ x : Fin T → ι, (∏ j, p a (x j)) *
        ‖(List.ofFn x).foldl (fun y i => step a b i y) x₀ - xs‖ ^ 2 ≤
      (1 - σ2 / frob a) ^ T * ‖x₀ - xs‖ ^ 2 := by
  have hrun : ∀ (l : List ι) (y : E), l.foldl (fun y i => step a b i y) y - xs =
      run a l (y - xs) := by
    intro l
    induction l with
    | nil => intro y; simp [run]
    | cons i l ih => intro y; rw [List.foldl_cons, ih, run, step_sub a b xs hb]
  simp only [hrun]
  exact expect_le a ha hσ T (x₀ - xs)

end Kaczmarz
