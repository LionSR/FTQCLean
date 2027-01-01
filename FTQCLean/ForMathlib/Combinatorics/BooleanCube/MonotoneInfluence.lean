/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.KKL

/-!
# Influences of monotone Boolean functions

A `±1`-valued function on the cube is *monotone* if switching any input from `false` to `true`
never decreases its value.

* `KKL.inf_eq_neg_fhat_single`: for monotone `f`, the influence of coordinate `i` is
  `-f̂({i})`, a level-one Fourier coefficient.
* `KKL.totalInf_le_sqrt` (**monotone functions have total influence at most `√n`**). By
  Cauchy–Schwarz and Parseval, `I[f] = -∑ᵢ f̂({i}) ≤ √n (∑ᵢ f̂({i})²)^{1/2} ≤ √n`. Majority
  shows this is tight up to a constant.

Combined with the low-degree algorithm (`LowDegree.low_degree_influence`, with `K = √n` and
`d + 1 ≥ √n/ε`), monotone functions are learnable from uniform examples with `n^{O(√n/ε)}`
samples (Bshouty–Tamon).

## References

* N. H. Bshouty and C. Tamon, *On the Fourier spectrum of monotone functions*, J. ACM 43 (1996).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §2.3.
-/

open Finset Real Bonami

namespace KKL

variable {n : ℕ}

/-- `f` is monotone with respect to `false < true` in every coordinate. -/
def IsMonotone (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x x' : Fin n → Bool, (∀ i, x i ≤ x' i) → f x ≤ f x'

/-- The indicator of the singleton `{i}`. -/
def single (i : Fin n) : Fin n → Bool := fun j => decide (j = i)

theorem χ_single (i : Fin n) (x : Fin n → Bool) : χ (single i) x = if x i then -1 else 1 := by
  simp only [χ, single]
  rw [Fintype.prod_eq_single i fun j hj => by simp [hj]]
  simp

theorem single_injective : Function.Injective (single (n := n)) := fun i j h => by
  have := congrFun h i
  simp only [single, decide_true] at this
  exact of_decide_eq_true this.symm

/-- The sign of `Lᵢ f` for monotone `f` is determined by `xᵢ`. -/
theorem abs_lap {f : (Fin n → Bool) → ℝ} (hm : IsMonotone f) (i : Fin n) (x : Fin n → Bool) :
    |lap i f x| = -(χ (single i) x * lap i f x) := by
  rw [χ_single]
  have hcmp : ∀ j, (flip i x) j ≤ x j ∨ x j ≤ (flip i x) j := fun j => le_total _ _
  by_cases hx : x i = true
  · have hle : ∀ j, flip i x j ≤ x j := fun j => by
      by_cases hj : j = i
      · subst hj; simp [flip, hx]
      · simp [flip, Function.update_of_ne hj]
    have := hm _ _ hle
    simp only [hx, ↓reduceIte, neg_one_mul, neg_neg]
    exact abs_of_nonneg (by unfold lap; linarith)
  · have hle : ∀ j, x j ≤ flip i x j := fun j => by
      by_cases hj : j = i
      · subst hj; simp [flip, Bool.eq_false_iff.2 hx]
      · simp [flip, Function.update_of_ne hj]
    have := hm _ _ hle
    simp only [hx, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact abs_of_nonpos (by unfold lap; linarith)

/-- **The influence of a monotone function is a level-one Fourier coefficient**:
`Infᵢ f = -f̂({i})`. -/
theorem inf_eq_neg_fhat_single {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : IsMonotone f)
    (i : Fin n) : inf i f = -fhat f (single i) := by
  have hsq : ∀ x, lap i f x ^ 2 = |lap i f x| := fun x => by
    rcases lap_cases hf i x with h | h | h <;> rw [h] <;> norm_num
  have hfl := fhat_lap i f (single i)
  simp only [single, decide_true, ↓reduceIte] at hfl
  rw [← show fhat (lap i f) (single i) = fhat f (single i) by simpa [single] using hfl]
  simp only [inf, hsq, abs_lap hm, fhat, sum_neg_distrib, neg_div]
  congr 1
  exact congrArg (· / _) (sum_congr rfl fun x _ => mul_comm _ _)

/-- **Monotone functions have total influence at most `√n`.** -/
theorem totalInf_le_sqrt {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (hm : IsMonotone f) :
    totalInf f ≤ √n := by
  have hI : totalInf f = -∑ i, fhat f (single i) := by
    simp only [totalInf, inf_eq_neg_fhat_single hf hm, sum_neg_distrib]
  have hlev : ∑ i, fhat f (single i) ^ 2 ≤ 1 := by
    rw [← sum_fhat_sq hf]
    calc ∑ i, fhat f (single i) ^ 2 = ∑ y ∈ univ.image single, fhat f y ^ 2 :=
          (sum_image (f := fun y => fhat f y ^ 2) fun i _ j _ h => single_injective h).symm
      _ ≤ ∑ y, fhat f y ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun y _ _ => sq_nonneg _
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin n => fhat f (single i))
  simp only [card_univ, Fintype.card_fin] at hcs
  have hsq : totalInf f ^ 2 ≤ n := by
    rw [hI, neg_sq]
    calc (∑ i, fhat f (single i)) ^ 2 ≤ n * ∑ i, fhat f (single i) ^ 2 := hcs
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left hlev (Nat.cast_nonneg _)
      _ = n := mul_one _
  calc totalInf f = √(totalInf f ^ 2) := (sqrt_sq (totalInf_nonneg f)).symm
    _ ≤ √n := sqrt_le_sqrt hsq

end KKL
