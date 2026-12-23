/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# The Alon–Matias–Szegedy sketch of the second frequency moment

A stream with frequency vector `a : Fin n → ℝ` has second moment `F₂ = ∑ aᵢ²`. The
*tug-of-war* sketch keeps the single counter `S(x) = ∑ aᵢ εᵢ` for random signs `εᵢ = ±1`
(encoded by `x : Fin n → Bool`) and outputs `Z = S²`.

* `AMS.sum_Z`: `𝔼 Z = F₂` (unbiased).
* `AMS.sum_Z_sub_sq_le`: `Var Z ≤ 2 F₂²`, from Khintchine's sharp fourth moment `𝔼 S⁴ ≤ 3 F₂²`.
* `AMS.sum_T_sq`: for `k` i.i.d. uniform coordinates, the centered sum `T = ∑ⱼ c(xⱼ)` with
  `∑_b c b = 0` has `𝔼 T² = k 𝔼 c²` (variances add).
* `AMS.card_bad_le` (**AMS guarantee**): averaging `k` independent copies, the estimate deviates
  from `F₂` by at least `ε F₂` on at most a `2 / (k ε²)` fraction of the seeds. So
  `k = O(1/(ε² δ))` counters give a `(1 ± ε)`-approximation with probability `1 - δ`.

## References

* N. Alon, Y. Matias, M. Szegedy, *The space complexity of approximating the frequency
  moments*, J. Comput. Syst. Sci. 58 (1999), 137–147.
-/

open Finset Khintchine

namespace AMS

section Iid

variable {β : Type*} [Fintype β]

theorem sum_cons' {k : ℕ} {M : Type*} [AddCommMonoid M] (F : (Fin (k + 1) → β) → M) :
    ∑ x, F x = ∑ b, ∑ y : Fin k → β, F (Fin.cons b y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun p => rfl).symm

/-- The sum `T(x) = ∑ⱼ c(xⱼ)`. -/
def T (c : β → ℝ) {k : ℕ} (x : Fin k → β) : ℝ := ∑ j, c (x j)

omit [Fintype β] in
theorem T_cons (c : β → ℝ) {k : ℕ} (b : β) (y : Fin k → β) :
    T c (Fin.cons b y : Fin (k + 1) → β) = c b + T c y := by
  simp [T, Fin.sum_univ_succ]

theorem sum_T {c : β → ℝ} (hc : ∑ b, c b = 0) : ∀ k : ℕ, ∑ x : Fin k → β, T c x = 0
  | 0 => by simp [T]
  | k + 1 => by
    rw [sum_cons']
    simp only [T_cons, sum_add_distrib, sum_T hc k, add_zero, sum_const, ← smul_sum, hc,
      smul_zero]

/-- **Variances of independent terms add.** -/
theorem sum_T_sq {c : β → ℝ} (hc : ∑ b, c b = 0) : ∀ k : ℕ,
    (Fintype.card β : ℝ) * ∑ x : Fin k → β, T c x ^ 2 =
      k * (Fintype.card β : ℝ) ^ k * ∑ b, c b ^ 2
  | 0 => by simp [T]
  | k + 1 => by
    have ih := sum_T_sq hc k
    have e : ∀ b, ∑ y : Fin k → β, (c b + T c y) ^ 2 =
        (Fintype.card β : ℝ) ^ k * c b ^ 2 + 2 * c b * ∑ y : Fin k → β, T c y +
          ∑ y : Fin k → β, T c y ^ 2 := by
      intro b
      have h : ∀ y : Fin k → β, (c b + T c y) ^ 2 =
          c b ^ 2 + 2 * c b * T c y + T c y ^ 2 := fun y => by ring
      simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        ← mul_sum, nsmul_eq_mul]
      push_cast
      ring
    rw [sum_cons']
    simp only [T_cons, e, sum_T hc k, mul_zero, add_zero, sum_add_distrib, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul]
    rw [mul_add, ih]
    push_cast
    ring

/-- **Chebyshev** for the uniform measure. -/
theorem card_ge_mul_sq_le {k : ℕ} (f : (Fin k → β) → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (#(univ.filter fun x => t ≤ |f x|) : ℝ) * t ^ 2 ≤ ∑ x, f x ^ 2 :=
  calc (#(univ.filter fun x => t ≤ |f x|) : ℝ) * t ^ 2 = ∑ x ∈ univ.filter
        (fun x => t ≤ |f x|), t ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ univ.filter (fun x => t ≤ |f x|), f x ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have h := (mem_filter.1 hx).2
        rw [← sq_abs (f x)]
        exact pow_le_pow_left₀ ht h 2
    _ ≤ ∑ x, f x ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun x _ _ => sq_nonneg _

end Iid

variable {n : ℕ}

/-- The second moment `F₂`. -/
def F2 (a : Fin n → ℝ) : ℝ := ∑ i, a i ^ 2

/-- The tug-of-war estimate. -/
def Z (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ := S a x ^ 2

theorem card_seeds : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp

/-- **Unbiasedness.** -/
theorem sum_Z (a : Fin n → ℝ) : ∑ x, Z a x = 2 ^ n * F2 a := sum_sq a

/-- **Variance bound.** -/
theorem sum_Z_sub_sq_le (a : Fin n → ℝ) :
    ∑ x, (Z a x - F2 a) ^ 2 ≤ 2 * 2 ^ n * F2 a ^ 2 := by
  have e : ∀ x, (Z a x - F2 a) ^ 2 = S a x ^ 4 - 2 * F2 a * Z a x + F2 a ^ 2 := by
    intro x; simp only [Z]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_Z, sum_const, card_univ,
    nsmul_eq_mul, card_seeds]
  have := sum_four_le a
  unfold F2 at *
  nlinarith

/-- The average of `k` independent tug-of-war estimates. -/
noncomputable def avg (a : Fin n → ℝ) {k : ℕ} (x : Fin k → Fin n → Bool) : ℝ :=
  (∑ j, Z a (x j)) / k

/-- **The AMS guarantee.** -/
theorem card_bad_le (a : Fin n → ℝ) (hF : 0 < F2 a) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (#(univ.filter fun x : Fin k → Fin n → Bool => ε * F2 a ≤ |avg a x - F2 a|) : ℝ) ≤
      2 / (k * ε ^ 2) * (2 ^ n) ^ k := by
  set c : (Fin n → Bool) → ℝ := fun b => Z a b - F2 a
  have hc : ∑ b, c b = 0 := by
    simp only [c, sum_sub_distrib, sum_Z, sum_const, card_univ, nsmul_eq_mul, card_seeds]
    ring
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hdev : ∀ x : Fin k → Fin n → Bool, avg a x - F2 a = T c x / k := by
    intro x
    simp only [avg, T, c, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hset : (univ.filter fun x : Fin k → Fin n → Bool => ε * F2 a ≤ |avg a x - F2 a|) =
      univ.filter fun x => k * ε * F2 a ≤ |T c x| := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hdev, abs_div, abs_of_pos hk']
    rw [le_div_iff₀ hk']
    constructor <;> intro h <;> linarith
  rw [hset]
  have hcheb := card_ge_mul_sq_le (k := k) (T c) (t := k * ε * F2 a) (by positivity)
  have hvar := sum_T_sq hc k
  have hZ := sum_Z_sub_sq_le a
  rw [card_seeds] at hvar
  have hpos : (0 : ℝ) < (k * ε * F2 a) ^ 2 := by positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  set B := (#(univ.filter fun x : Fin k → Fin n → Bool => k * ε * F2 a ≤ |T c x|) : ℝ)
  have key : B * (k * ε * F2 a) ^ 2 * 2 ^ n ≤ k * (2 ^ n) ^ k * (2 * 2 ^ n * F2 a ^ 2) := by
    calc _ ≤ (∑ x, T c x ^ 2) * 2 ^ n := by
          exact mul_le_mul_of_nonneg_right hcheb h2n.le
      _ = k * (2 ^ n) ^ k * ∑ b, c b ^ 2 := by rw [mul_comm, hvar]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left hZ (by positivity)
  have : B * (k * ε ^ 2) * (k * F2 a ^ 2 * 2 ^ n) ≤ 2 * (2 ^ n) ^ k * (k * F2 a ^ 2 * 2 ^ n) := by
    nlinarith [key]
  exact le_of_mul_le_mul_right this (by positivity)

end AMS
