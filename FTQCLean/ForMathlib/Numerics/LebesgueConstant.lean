/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Lebesgue function of polynomial interpolation

For distinct real nodes `v i` (`i ∈ s`), the **Lebesgue function** of Lagrange interpolation is
`Λ(x) = ∑_{i ∈ s} |ℓᵢ(x)|`, with `ℓᵢ` the Lagrange basis polynomials.

* `eval_interpolate`: `(I r)(x) = ∑ rᵢ ℓᵢ(x)`;
* `abs_eval_interpolate_le`: data bounded by `M` interpolate to `|(I r)(x)| ≤ M Λ(x)`;
* `abs_eval_interpolate_sub_le` (**conditioning**): perturbing the data by at most `δ` changes
  the interpolant at `x` by at most `Λ(x) δ`;
* `one_le_lebesgue`: `Λ ≥ 1`, from `∑ ℓᵢ = 1`;
* `lebesgue_lemma` (**Lebesgue's lemma**): if a polynomial `p` of degree `< #s` approximates
  `f` within `E` at the nodes and at `x`, then `|f(x) - (I f)(x)| ≤ (1 + Λ(x)) E`. The
  interpolant is within a factor `1 + Λ` of the best polynomial approximation;
* `lebesgue_two_nodes`: for nodes `{0, 1}`, `Λ(x) = |1 - x| + |x|`; it equals `1` on `[0, 1]`
  (`lebesgue_two_nodes_of_mem`) but `Λ(2) = 3`: extrapolation amplifies errors.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, Ch. 15.
-/

open Polynomial Finset Lagrange

namespace LebesgueConstant

variable {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)

/-- The Lebesgue function. -/
noncomputable def lebesgue (x : ℝ) : ℝ := ∑ i ∈ s, |(Lagrange.basis s v i).eval x|

theorem eval_interpolate (r : ι → ℝ) (x : ℝ) :
    (interpolate s v r).eval x = ∑ i ∈ s, r i * (Lagrange.basis s v i).eval x := by
  simp [interpolate_apply, eval_finsetSum]

theorem abs_eval_interpolate_le {r : ι → ℝ} {M : ℝ} (hr : ∀ i ∈ s, |r i| ≤ M) (x : ℝ) :
    |(interpolate s v r).eval x| ≤ M * lebesgue s v x := by
  rw [eval_interpolate, lebesgue, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hr i hi) (abs_nonneg _)

/-- **Conditioning of interpolation**. -/
theorem abs_eval_interpolate_sub_le {r r' : ι → ℝ} {δ : ℝ} (hr : ∀ i ∈ s, |r i - r' i| ≤ δ)
    (x : ℝ) :
    |(interpolate s v r).eval x - (interpolate s v r').eval x| ≤ δ * lebesgue s v x := by
  rw [← eval_sub, ← map_sub]
  exact abs_eval_interpolate_le s v (fun i hi => by simpa using hr i hi) x

theorem one_le_lebesgue (hvs : Set.InjOn v s) (hs : s.Nonempty) (x : ℝ) :
    1 ≤ lebesgue s v x := by
  have h := congrArg (eval x) (sum_basis hvs hs)
  rw [eval_finsetSum, eval_one] at h
  calc (1 : ℝ) = |∑ i ∈ s, (Lagrange.basis s v i).eval x| := by rw [h, abs_one]
    _ ≤ _ := abs_sum_le_sum_abs _ _

/-- **Lebesgue's lemma**. -/
theorem lebesgue_lemma (hvs : Set.InjOn v s) (f : ℝ → ℝ) {p : ℝ[X]} (hp : p.degree < #s)
    {E : ℝ} (hnodes : ∀ i ∈ s, |f (v i) - p.eval (v i)| ≤ E) {x : ℝ}
    (hx : |f x - p.eval x| ≤ E) :
    |f x - (interpolate s v (fun i => f (v i))).eval x| ≤ (1 + lebesgue s v x) * E := by
  have hpI : (interpolate s v (fun i => p.eval (v i))).eval x = p.eval x := by
    rw [← eq_interpolate hvs hp]
  have h2 := abs_eval_interpolate_sub_le s v hnodes x
  rw [hpI] at h2
  calc _ = |(f x - p.eval x) -
        ((interpolate s v (fun i => f (v i))).eval x - p.eval x)| := by ring_nf
    _ ≤ |f x - p.eval x| + |(interpolate s v (fun i => f (v i))).eval x - p.eval x| :=
        abs_sub _ _
    _ ≤ E + E * lebesgue s v x := add_le_add hx h2
    _ = _ := by ring

/-! ### Two nodes -/

theorem lebesgue_two_nodes (x : ℝ) : lebesgue ({0, 1} : Finset ℝ) id x = |1 - x| + |x| := by
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  rw [lebesgue, sum_pair h01, basis_pair_left h01, basis_pair_right h01]
  simp only [basisDivisor, id, eval_mul, eval_C, eval_sub, eval_X]
  norm_num

theorem lebesgue_two_nodes_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    lebesgue ({0, 1} : Finset ℝ) id x = 1 := by
  rw [lebesgue_two_nodes, abs_of_nonneg (by linarith), abs_of_nonneg h0]; ring

theorem lebesgue_two_nodes_two : lebesgue ({0, 1} : Finset ℝ) id 2 = 3 := by
  rw [lebesgue_two_nodes]; norm_num

end LebesgueConstant
