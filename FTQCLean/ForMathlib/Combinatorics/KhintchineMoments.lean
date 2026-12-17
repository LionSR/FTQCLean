/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-!
# All even moments of Rademacher sums

For `S(x) = ∑ᵢ aᵢ εᵢ` with independent uniform signs and `σ² = ∑ᵢ aᵢ²`,

`𝔼 S^{2m} ≤ (2m-1)!! σ^{2m}`,

i.e. the moments of a Rademacher sum are dominated by those of a centred Gaussian of the
same variance. This is the input to sub-Gaussian (Johnson–Lindenstrauss type) tail bounds.

* `KhintchineMoments.two_mul_factorial` : `(2a)! = 2^a a! (2a-1)!!`.
* `KhintchineMoments.choose_mul_dfact` :
  `C(2m, 2j) (2j-1)!! (2(m-j)-1)!! = C(m, j) (2m-1)!!`.
* `KhintchineMoments.pow_add_pow_neg` :
  `(c + T)^{2m} + (-c + T)^{2m} = 2 ∑_j C(2m,2j) c^{2j} T^{2m-2j}`.
* `KhintchineMoments.sum_pow_le` : `∑ₓ S(x)^{2m} ≤ 2ⁿ (2m-1)!! σ^{2m}`.

**Proof.** Induction on `n`: averaging over the new sign kills the odd terms of the binomial
expansion, and the termwise inequality `C(2m, 2j)(2(m-j)-1)!! ≤ C(m, j)(2m-1)!!` closes the
induction against `(c² + σ²)^m = ∑ⱼ C(m,j) c^{2j} σ^{2(m-j)}`.
-/

open Finset Nat

namespace KhintchineMoments

/-- `(2a)! = 2^a · a! · (2a-1)!!`. -/
theorem two_mul_factorial (a : ℕ) : (2 * a)! = 2 ^ a * a ! * (2 * a - 1)‼ := by
  cases a with
  | zero => simp
  | succ a =>
    rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring, factorial_eq_mul_doubleFactorial,
      show 2 * a + 1 + 1 = 2 * (a + 1) by ring, doubleFactorial_two_mul,
      show 2 * (a + 1) - 1 = 2 * a + 1 by omega]

/-- `C(2m, 2j) (2j-1)!! (2(m-j)-1)!! = C(m, j) (2m-1)!!`. -/
theorem choose_mul_dfact {m j : ℕ} (hj : j ≤ m) :
    (2 * m).choose (2 * j) * (2 * j - 1)‼ * (2 * (m - j) - 1)‼ =
      m.choose j * (2 * m - 1)‼ := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * m by omega)
  rw [show 2 * m - 2 * j = 2 * (m - j) by omega, two_mul_factorial, two_mul_factorial,
    two_mul_factorial] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ j * 2 ^ (m - j) = 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hK : 0 < 2 ^ m * j ! * (m - j)! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hK
  have h1' : ((2 * m).choose (2 * j) : ℤ) * (2 ^ j * j ! * (2 * j - 1)‼) *
      (2 ^ (m - j) * (m - j)! * (2 * (m - j) - 1)‼) = 2 ^ m * m ! * (2 * m - 1)‼ := by
    exact_mod_cast h1
  have h2' : (m.choose j : ℤ) * j ! * (m - j)! = m ! := by exact_mod_cast h2
  have hpow' : (2 : ℤ) ^ j * 2 ^ (m - j) = 2 ^ m := by exact_mod_cast hpow
  have : ((2 * m).choose (2 * j) : ℤ) * (2 * j - 1)‼ * (2 * (m - j) - 1)‼ *
      (2 ^ m * j ! * (m - j)!) = m.choose j * (2 * m - 1)‼ * (2 ^ m * j ! * (m - j)!) := by
    linear_combination h1' - (2 : ℤ) ^ m * (2 * m - 1)‼ * h2' -
      ((2 * m).choose (2 * j) : ℤ) * (2 * j - 1)‼ * (2 * (m - j) - 1)‼ * j ! * (m - j)! *
        hpow'
  exact_mod_cast this

/-- The termwise inequality `C(2m, 2j) (2(m-j)-1)!! ≤ C(m, j) (2m-1)!!`. -/
theorem choose_mul_dfact_le {m j : ℕ} (hj : j ≤ m) :
    (2 * m).choose (2 * j) * (2 * (m - j) - 1)‼ ≤ m.choose j * (2 * m - 1)‼ := by
  rw [← choose_mul_dfact hj]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (doubleFactorial_pos _))

/-- Keeping only the even terms of a sum over `range (2m+1)`. -/
theorem sum_range_even (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), f k * (1 + (-1) ^ k) = 2 * ∑ j ∈ range (m + 1), f (2 * j) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)) (m + 1)]
    have h1 : ((-1 : ℝ)) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : ((-1 : ℝ)) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
    rw [h1, h2, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    ring

/-- `(c + T)^{2m} + (-c + T)^{2m} = 2 ∑ⱼ C(2m, 2j) c^{2j} T^{2m-2j}`. -/
theorem pow_add_pow_neg (c T : ℝ) (m : ℕ) :
    (c + T) ^ (2 * m) + (-c + T) ^ (2 * m) =
      2 * ∑ j ∈ range (m + 1),
        ((2 * m).choose (2 * j) : ℝ) * c ^ (2 * j) * T ^ (2 * m - 2 * j) := by
  rw [add_pow, add_pow, ← sum_add_distrib]
  have : ∀ k ∈ range (2 * m + 1), c ^ k * T ^ (2 * m - k) * ((2 * m).choose k : ℝ) +
      (-c) ^ k * T ^ (2 * m - k) * ((2 * m).choose k : ℝ) =
      ((2 * m).choose k : ℝ) * c ^ k * T ^ (2 * m - k) * (1 + (-1) ^ k) := fun k _ => by
    rw [neg_pow]; ring
  rw [sum_congr rfl this, sum_range_even (fun k => ((2 * m).choose k : ℝ) * c ^ k *
    T ^ (2 * m - k)) m]

open Khintchine

/-- **Gaussian domination of Rademacher moments**: `∑ₓ S(x)^{2m} ≤ 2ⁿ (2m-1)!! σ^{2m}`. -/
theorem sum_pow_le : ∀ {n : ℕ} (a : Fin n → ℝ) (m : ℕ),
    ∑ x, S a x ^ (2 * m) ≤ 2 ^ n * ((2 * m - 1)‼ : ℝ) * (∑ i, a i ^ 2) ^ m
  | 0, a, m => by
    cases m with
    | zero => simp
    | succ m => simp [S]
  | n + 1, a, m => by
    rw [Bonami.sum_cons]
    simp only [S_cons, sgn, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
    set T := S fun i => a i.succ
    set c := a 0
    set s := ∑ i : Fin n, a i.succ ^ 2
    have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    have hsplit : ∀ x : Fin n → Bool, (-c + T x) ^ (2 * m) + (c + T x) ^ (2 * m) =
        2 * ∑ j ∈ range (m + 1), ((2 * m).choose (2 * j) : ℝ) * c ^ (2 * j) *
          T x ^ (2 * (m - j)) := fun x => by
      rw [add_comm, pow_add_pow_neg]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [show 2 * m - 2 * j = 2 * (m - j) by omega]
    simp only [hsplit, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum]
    have hσ : ∑ i : Fin (n + 1), a i ^ 2 = c ^ 2 + s := Fin.sum_univ_succ _
    rw [hσ, add_pow, mul_sum, pow_succ]
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have ih := sum_pow_le (fun i => a i.succ) (m - j)
    have hle : ((2 * m).choose (2 * j) : ℝ) * ((2 * (m - j) - 1)‼ : ℝ) ≤
        (m.choose j : ℝ) * ((2 * m - 1)‼ : ℝ) := by exact_mod_cast choose_mul_dfact_le hjm
    have hc : 0 ≤ c ^ (2 * j) := by rw [pow_mul]; positivity
    have hsj : 0 ≤ s ^ (m - j) := pow_nonneg hs _
    have hN : (0 : ℝ) ≤ 2 ^ n := by positivity
    rw [pow_mul]
    calc 2 * (((2 * m).choose (2 * j) : ℝ) * (c ^ 2) ^ j * ∑ x, T x ^ (2 * (m - j)))
        ≤ 2 * (((2 * m).choose (2 * j) : ℝ) * (c ^ 2) ^ j *
            (2 ^ n * ((2 * (m - j) - 1)‼ : ℝ) * s ^ (m - j))) := by
          gcongr
      _ = 2 * 2 ^ n * (c ^ 2) ^ j * s ^ (m - j) *
            (((2 * m).choose (2 * j) : ℝ) * ((2 * (m - j) - 1)‼ : ℝ)) := by ring
      _ ≤ 2 * 2 ^ n * (c ^ 2) ^ j * s ^ (m - j) *
            ((m.choose j : ℝ) * ((2 * m - 1)‼ : ℝ)) := by
          gcongr
      _ = 2 ^ n * 2 * ((2 * m - 1)‼ : ℝ) *
            ((c ^ 2) ^ j * s ^ (m - j) * (m.choose j : ℝ)) := by
          ring

end KhintchineMoments
