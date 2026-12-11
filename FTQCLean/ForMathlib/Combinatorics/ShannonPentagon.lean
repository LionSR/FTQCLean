/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators

/-!
# The Shannon capacity of the pentagon is `√5`

The zero-error capacity of a noisy channel whose confusability graph is the pentagon `C₅` is
governed by the independence numbers of the strong powers `C₅^{⊠ k}`: two words
`x, y : ι → Fin 5` (residues mod 5) are *distinguishable* if in some coordinate they differ by `±2`.

**Theorem** (`Pentagon.card_le`, Lovász 1979). A set of pairwise distinguishable words of length
`k` has at most `√5^k` elements.

**Theorem** (`Pentagon.exists_card_eq`, Shannon 1956). For words of length `2m` there are `5^m`
pairwise distinguishable words, namely `(t, 2t)`.

Hence the Shannon capacity `Θ(C₅) = lim α(C₅^{⊠ k})^{1/k}` equals `√5`: this was Shannon's open
question, settled by Lovász with his `θ` function.

**Proof of the upper bound** (Lovász's umbrella). Take the profile `f : Fin 5 → ℝ`,
`f(p) = r + cos(2π p / 5)` with `r² = (1 + √5) / 8`; its translates `u_x = f(· - x)` satisfy
`⟨u_x, u_y⟩ = 0` whenever `x - y = ±2` (`Pentagon.gram_two`), while `⟨1, u_x⟩ = 5 r` and
`‖u_x‖² = 5 r² + 5/2`. The tensor products `U_x = ⊗ᵢ u_{x_i}` of distinguishable words are
orthogonal, so with `W = ∑_{x ∈ S} U_x` Cauchy–Schwarz gives
`(|S| (5 r)^k)² = ⟨1, W⟩² ≤ 5^k ‖W‖² = 5^k |S| (5 r² + 5/2)^k`, i.e.
`|S| ≤ (5 (5 r² + 5/2) / (25 r²))^k = √5^k`.

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2 (1956).
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
-/

open Finset

noncomputable section

namespace Pentagon

/-- `√5`. -/
def s : ℝ := √5

/-- `r = √((1 + √5) / 8)`. -/
def r : ℝ := √((1 + s) / 8)

theorem s_sq : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)

theorem r_sq : r ^ 2 = (1 + s) / 8 := Real.sq_sqrt (by have := s_pos; positivity)

theorem r_pos : 0 < r := Real.sqrt_pos.2 (by have := s_pos; positivity)

/-- The umbrella profile `f(p) = r + cos(2π p / 5)`. -/
def f : Fin 5 → ℝ := ![r + 1, r + (s - 1) / 4, r - (1 + s) / 4, r - (1 + s) / 4, r + (s - 1) / 4]

/-- The correlations of the profile. -/
def gram (t : Fin 5) : ℝ := ∑ q : Fin 5, f q * f (q + t)

theorem gram_two : gram 2 = 0 := by
  simp only [gram, f]
  rw [Fin.sum_univ_five]
  simp
  linear_combination 5 * r_sq - s_sq / 16

theorem gram_three : gram 3 = 0 := by
  simp only [gram, f]
  rw [Fin.sum_univ_five]
  simp
  linear_combination 5 * r_sq - s_sq / 16

theorem gram_zero : gram 0 = 5 * r ^ 2 + 5 / 2 := by
  simp only [gram, f]
  rw [Fin.sum_univ_five]
  simp
  linear_combination s_sq / 4

theorem sum_f : ∑ q : Fin 5, f q = 5 * r := by
  simp only [f]
  rw [Fin.sum_univ_five]
  simp
  ring

theorem sum_f_sub (a : Fin 5) : ∑ q : Fin 5, f (q - a) = 5 * r := by
  rw [← sum_f]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

theorem sum_f_sub_mul (a b : Fin 5) :
    ∑ q : Fin 5, f (q - a) * f (q - b) = gram (a - b) := by
  unfold gram
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun q => ?_
  simp only [Equiv.subRight_apply, sub_add_sub_cancel]

variable {ι : Type*} [Fintype ι]

/-- Two words are distinguishable: in some coordinate they differ by `±2`. -/
def Dist (x y : ι → Fin 5) : Prop := ∃ i, x i - y i = 2 ∨ x i - y i = 3

/-- The tensor product `U_x = ⊗ᵢ f(· - x_i)`. -/
def U (x : ι → Fin 5) (p : ι → Fin 5) : ℝ := ∏ i, f (p i - x i)

variable [DecidableEq ι] in
theorem inner_U (x y : ι → Fin 5) :
    ∑ p, U x p * U y p = ∏ i, gram (x i - y i) := by
  calc ∑ p, U x p * U y p = ∑ p : ι → Fin 5, ∏ i, (f (p i - x i) * f (p i - y i)) := by
        simp only [U, ← prod_mul_distrib]
    _ = ∏ i, ∑ q, f (q - x i) * f (q - y i) := by rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = ∏ i, gram (x i - y i) := prod_congr rfl fun i _ => sum_f_sub_mul _ _

variable [DecidableEq ι] in
theorem sum_U (x : ι → Fin 5) : ∑ p, U x p = (5 * r) ^ Fintype.card ι := by
  calc ∑ p, U x p = ∏ i, ∑ q, f (q - x i) := by
        simp only [U]
        rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = (5 * r) ^ Fintype.card ι := by simp [sum_f_sub]

/-- **Lovász's bound.** A set of pairwise distinguishable words of length `k` has at most
`√5^k` elements. -/
theorem card_le (S : Finset (ι → Fin 5)) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dist x y) :
    (#S : ℝ) ≤ √5 ^ Fintype.card ι := by
  classical
  change (#S : ℝ) ≤ s ^ Fintype.card ι
  set W : (ι → Fin 5) → ℝ := fun p => ∑ x ∈ S, U x p with hW
  have h1 : ∑ p, W p = #S * (5 * r) ^ Fintype.card ι := by
    simp only [hW]
    rw [sum_comm]
    simp [sum_U]
  have h2 : ∑ p, W p ^ 2 = #S * (5 * r ^ 2 + 5 / 2) ^ Fintype.card ι := by
    have : ∀ p, W p ^ 2 = ∑ x ∈ S, ∑ y ∈ S, U x p * U y p := fun p => by
      rw [sq, hW, sum_mul_sum]
    simp only [this]
    have hxy : ∀ x ∈ S, ∑ y ∈ S, ∑ p, U x p * U y p = (5 * r ^ 2 + 5 / 2) ^ Fintype.card ι := by
      intro x hx
      rw [sum_eq_single_of_mem x hx]
      · rw [inner_U]
        simp [gram_zero]
      · intro y hy hyx
        rw [inner_U]
        obtain ⟨i, hi⟩ := hS x hx y hy (Ne.symm hyx)
        refine prod_eq_zero (mem_univ i) ?_
        rcases hi with hi | hi
        · rw [hi, gram_two]
        · rw [hi, gram_three]
    calc ∑ p, ∑ x ∈ S, ∑ y ∈ S, U x p * U y p
        = ∑ x ∈ S, ∑ y ∈ S, ∑ p, U x p * U y p := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
      _ = ∑ _x ∈ S, (5 * r ^ 2 + 5 / 2) ^ Fintype.card ι := sum_congr rfl hxy
      _ = #S * (5 * r ^ 2 + 5 / 2) ^ Fintype.card ι := by rw [sum_const, nsmul_eq_mul]
  have hCS : (∑ p, (1 : ℝ) * W p) ^ 2 ≤ (∑ _p : ι → Fin 5, (1 : ℝ) ^ 2) * ∑ p, W p ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_pi, Fintype.card_fin,
    prod_const, nsmul_eq_mul, mul_one] at hCS
  rw [h1, h2] at hCS
  push_cast at hCS
  -- `5 (5 r² + 5/2) = √5 (5 r)²`
  have hkey : (5 : ℝ) * (5 * r ^ 2 + 5 / 2) = s * (5 * r) ^ 2 := by
    linear_combination (25 - 25 * s) * r_sq - (25 / 8) * s_sq
  have hL : (0 : ℝ) < (5 * r) ^ 2 := by have := r_pos; positivity
  generalize 5 * r = L at *
  generalize 5 * r ^ 2 + 5 / 2 = N at *
  set k := Fintype.card ι
  rcases (Nat.cast_nonneg (α := ℝ) #S).eq_or_lt with h0 | hpos
  · rw [← h0]; have := s_pos; positivity
  · have h3 : (#S : ℝ) * (#S * (L ^ 2) ^ k) ≤ #S * (s ^ k * (L ^ 2) ^ k) := by
      calc (#S : ℝ) * (#S * (L ^ 2) ^ k) = (#S * L ^ k) ^ 2 := by ring
        _ ≤ 5 ^ k * (#S * N ^ k) := hCS
        _ = #S * (5 * N) ^ k := by ring
        _ = #S * (s ^ k * (L ^ 2) ^ k) := by rw [hkey, mul_pow]
    have hLk : (0 : ℝ) < (L ^ 2) ^ k := pow_pos hL _
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h3 hpos) hLk

/-- **Shannon's construction.** For words indexed by `ι × Fin 2` (length `2m`), the `5^m` words
`(t, 2t)` are pairwise distinguishable. -/
theorem exists_card_eq (κ : Type*) [Fintype κ] :
    ∃ S : Finset (κ × Fin 2 → Fin 5), #S = 5 ^ Fintype.card κ ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Dist x y := by
  classical
  let e : (κ → Fin 5) → (κ × Fin 2 → Fin 5) := fun t p => if p.2 = 0 then t p.1 else 2 * t p.1
  have he : Function.Injective e := by
    intro t t' h
    funext i
    simpa [e] using congrFun h (i, 0)
  refine ⟨univ.image e, ?_, ?_⟩
  · rw [card_image_of_injective _ he, card_univ, Fintype.card_pi, Fintype.card_fin, prod_const,
      card_univ]
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ hne
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ t' i := by
      by_contra h
      push Not at h
      exact hne (congrArg e (funext h))
    have key : ∀ δ : Fin 5, δ ≠ 0 → (δ = 2 ∨ δ = 3) ∨ (2 * δ = 2 ∨ 2 * δ = 3) := by decide
    rcases key (t i - t' i) (sub_ne_zero.2 hi) with h | h
    · exact ⟨(i, 0), by simpa [e] using h⟩
    · refine ⟨(i, 1), ?_⟩
      simp only [e, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rwa [← mul_sub]

/-- The strong powers `C₅^{⊠ 2m}` have independence number exactly `5^m = √5^{2m}`. -/
theorem sqrt_five_pow_eq (m : ℕ) : √5 ^ (2 * m) = (5 : ℝ) ^ m := by
  rw [pow_mul, Real.sq_sqrt (by norm_num)]

end Pentagon
