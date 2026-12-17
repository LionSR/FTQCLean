/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# CountSketch: the error of a point query

A stream with frequency vector `f : Fin n → ℝ` is summarized by `w` counters. A hash
`h : Fin n → Fin w` and signs `x : Fin n → Bool` (`εⱼ = ±1`) define the counters
`C[b] = ∑_{h j = b} εⱼ fⱼ`, and the point query for item `i` returns `f̂ᵢ = εᵢ C[h i]`.

* `CountSketch.est_sub`: `f̂ᵢ - fᵢ = εᵢ ∑_{j ≠ i, h j = h i} εⱼ fⱼ`.
* `CountSketch.sum_sq_err_signs`: over uniformly random signs, the mean squared error is
  `∑_{j ≠ i, h j = h i} fⱼ²`, the colliding mass.
* `CountSketch.card_collide`: a uniformly random hash sends `j ≠ i` to the bucket of `i` with
  probability exactly `1/w`.
* `CountSketch.mse` (**Charikar–Chen–Farach-Colton**): over random hash and signs,
  `𝔼 (f̂ᵢ - fᵢ)² = (∑_{j ≠ i} fⱼ²) / w`. So by Chebyshev the error is `O(‖f‖₂ / √w)` with
  constant probability.

## References

* M. Charikar, K. Chen, M. Farach-Colton, *Finding frequent items in data streams*,
  ICALP 2002.
-/

open Finset Khintchine

namespace CountSketch

variable {n w : ℕ}

/-- The point-query estimate. -/
def est (f : Fin n → ℝ) (h : Fin n → Fin w) (x : Fin n → Bool) (i : Fin n) : ℝ :=
  sgn (x i) * ∑ j, (if h j = h i then sgn (x j) * f j else 0)

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The colliding coefficients. -/
def coll (f : Fin n → ℝ) (h : Fin n → Fin w) (i j : Fin n) : ℝ :=
  if j ≠ i ∧ h j = h i then f j else 0

theorem est_sub (f : Fin n → ℝ) (h : Fin n → Fin w) (x : Fin n → Bool) (i : Fin n) :
    est f h x i - f i = sgn (x i) * S (coll f h i) x := by
  rw [est, ← add_sum_erase _ _ (mem_univ i), S, ← add_sum_erase _ _ (mem_univ i)]
  simp only [↓reduceIte, coll, ne_eq, not_true_eq_false, false_and, zero_mul, zero_add]
  rw [mul_add, ← mul_assoc, sgn_mul_self, one_mul, add_sub_cancel_left]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := ne_of_mem_erase hj
  simp only [hji, not_false_eq_true, true_and]
  split_ifs <;> ring

/-- **Mean squared error over the signs.** -/
theorem sum_sq_err_signs (f : Fin n → ℝ) (h : Fin n → Fin w) (i : Fin n) :
    ∑ x, (est f h x i - f i) ^ 2 = 2 ^ n * ∑ j, coll f h i j ^ 2 := by
  have e : ∀ x, (est f h x i - f i) ^ 2 = S (coll f h i) x ^ 2 := by
    intro x
    rw [est_sub, mul_pow, sq (sgn (x i)), sgn_mul_self, one_mul]
  simp only [e]
  exact sum_sq _

/-- **A random hash collides with probability `1/w`.** -/
theorem card_collide [NeZero w] {i j : Fin n} (hij : j ≠ i) :
    (w : ℝ) * #(univ.filter fun h : Fin n → Fin w => h j = h i) = (w : ℝ) ^ n := by
  have hfib : ∀ c : Fin w, #(univ.filter fun h : Fin n → Fin w => h j - h i = c) =
      #(univ.filter fun h : Fin n → Fin w => h j = h i) := by
    intro c
    refine card_bij' (fun h _ => Function.update h j (h j - c))
      (fun h _ => Function.update h j (h j + c)) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [Function.update_self, Function.update_of_ne hij.symm, ← hh, sub_sub_cancel]
    · intro h hh
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      rw [Function.update_self, Function.update_of_ne hij.symm, hh, add_sub_cancel_left]
    · intro h _
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    · intro h _
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [Function.update_of_ne hk]
  have htot := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n → Fin w)))
    (t := (univ : Finset (Fin w))) (f := fun h => h j - h i) (fun _ _ => mem_univ _)
  simp only [hfib, sum_const, card_univ, Fintype.card_fin, Fintype.card_fun, smul_eq_mul]
    at htot
  have : (w : ℝ) ^ n = ((w ^ n : ℕ) : ℝ) := by push_cast; ring
  rw [this, htot]
  push_cast
  ring

/-- **The CountSketch mean squared error.** -/
theorem mse [NeZero w] (f : Fin n → ℝ) (i : Fin n) :
    (w : ℝ) * ∑ h : Fin n → Fin w, ∑ x, (est f h x i - f i) ^ 2 =
      2 ^ n * (w : ℝ) ^ n * ∑ j ∈ univ.erase i, f j ^ 2 := by
  simp only [sum_sq_err_signs, ← mul_sum]
  rw [sum_comm]
  have e : ∀ j, ∑ h : Fin n → Fin w, coll f h i j ^ 2 =
      if j = i then 0 else #(univ.filter fun h : Fin n → Fin w => h j = h i) * f j ^ 2 := by
    intro j
    split_ifs with hji
    · simp [coll, hji]
    · rw [← sum_filter_add_sum_filter_not univ (fun h : Fin n → Fin w => h j = h i)]
      have h1 : ∑ h ∈ univ.filter (fun h : Fin n → Fin w => h j = h i), coll f h i j ^ 2 =
          ∑ h ∈ univ.filter (fun h : Fin n → Fin w => h j = h i), f j ^ 2 :=
        sum_congr rfl fun h hh => by
          simp only [coll, ne_eq, hji, not_false_eq_true, (mem_filter.1 hh).2, and_self,
            ↓reduceIte]
      have h2 : ∑ h ∈ univ.filter (fun h : Fin n → Fin w => ¬ h j = h i), coll f h i j ^ 2 = 0 :=
        sum_eq_zero fun h hh => by simp [coll, (mem_filter.1 hh).2]
      rw [h1, h2, add_zero, sum_const, nsmul_eq_mul]
  simp only [e]
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [↓reduceIte, zero_add, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hji := ne_of_mem_erase hj
  have hc := card_collide (w := w) hji
  simp only [hji, ↓reduceIte]
  linear_combination (2 ^ n * f j ^ 2) * hc

end CountSketch
