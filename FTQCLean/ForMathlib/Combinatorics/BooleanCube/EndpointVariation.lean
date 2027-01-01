/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.SignedCube
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Total signed weight independent of the ambient cube

Counting the Fourier support of a degree-t polynomial costs roughly
t log(n/t) bits. For the endpoint projection we get a linear cost
of at most 3t bits, uniformly in n. Multiplying by a linear factor
a − |x| has Fourier ℓ¹ norm at most max(|a|, |a − n|). Applying the
discrete Leibniz rule to the product defining the projection bounds
its variation before division by the normalizing factorials.
-/

open Finset Real KKL Bonami EndpointApproximation

namespace SignedCube

variable {n t : ℕ}

private noncomputable def mass (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ z : Fin n → Bool, |fhat (fun x => f (wt x)) z|

private theorem mass_add (n : ℕ) (f g : ℕ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    mass n (fun k => f k + b * g k) ≤ mass n f + b * mass n g := by
  unfold mass
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  simp only [fhat, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, add_div, mul_div_assoc]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hb])

private theorem chars (z x : Fin n → Bool) :
    ∑ i, χ (KKL.flip i z) x = (n - 2 * (wt x : ℝ)) * χ z x := by
  have h (i : Fin n) : χ (KKL.flip i z) x =
      (1 - (if x i then 2 else 0)) * χ z x := by
    rw [χ_comm, χ_flip, χ_comm x z]
    cases x i <;> norm_num
  simp_rw [h]
  rw [← sum_mul, sum_sub_distrib, ← sum_filter]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, wt, Fintype.trueSet, mul_one]
  ring

private theorem affine_hat (a : ℝ) (f : ℕ → ℝ) (z : Fin n → Bool) :
    fhat (fun x => (a - wt x) * f (wt x)) z =
      (a - n / 2) * fhat (fun x => f (wt x)) z +
        (1 / 2) * ∑ i, fhat (fun x => f (wt x)) (KKL.flip i z) := by
  simp only [fhat, ← sum_div, ← mul_div_assoc, ← add_div]
  congr 1
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, chars]
  ring

private theorem mass_affine (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    mass n (fun k => (a - k) * f k) ≤ (|a - n / 2| + n / 2) * mass n f := by
  unfold mass
  simp_rw [affine_hat]
  refine (sum_le_sum fun z _ => (abs_add_le _ _).trans (add_le_add le_rfl
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (abs_sum_le_sum_abs _ _) (abs_nonneg _))))).trans_eq ?_
  simp only [sum_add_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← mul_sum]
  rw [sum_comm]
  simp_rw [sum_flip _ (fun z => |fhat (fun x => f (wt x)) z|)]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem mass_one (n : ℕ) : mass n (fun _ => 1) = 1 := by
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp [mass, fhat, sum_χ, ite_div, hp, apply_ite abs]

private theorem descend (k m : ℕ) (B : ℝ) :
    B * ((k.descFactorial (m + 1) : ℝ) * B ^ (k - (m + 1))) +
      (m + 1 : ℝ) * (k.descFactorial m * B ^ (k - m)) =
      (k + 1).descFactorial (m + 1) * B ^ (k + 1 - (m + 1)) := by
  have hp : B * ((k.descFactorial (m + 1) : ℝ) * B ^ (k - (m + 1))) =
      k.descFactorial (m + 1) * B ^ (k - m) := by
    rcases le_or_gt (m + 1) k with h | h
    · rw [mul_left_comm, ← pow_succ', show k - (m + 1) + 1 = k - m by omega]
    rw [Nat.descFactorial_of_lt h]
    simp
  have he : ((k + 1).descFactorial (m + 1) : ℝ) =
      k.descFactorial (m + 1) + (m + 1 : ℝ) * k.descFactorial m := by
    exact_mod_cast (show (k + 1).descFactorial (m + 1) =
      k.descFactorial (m + 1) + (m + 1) * k.descFactorial m by
        rw [Nat.succ_descFactorial_succ]
        nlinarith only [Nat.descFactorial_mul_self k m])
  rw [hp, he, Nat.succ_sub_succ_eq_sub]
  ring

private theorem linear_le (n t : ℕ) {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ n + t + 1)
    {s : ℕ} (hs : s ≤ t + 1) (f : ℕ → ℝ) :
    mass n (fun j => (a - (j + s : ℕ)) * f j) ≤ (n + t + 1 : ℝ) * mass n f := by
  have he : (fun j : ℕ => (a - (j + s : ℕ)) * f j) =
      fun j => (a - s - j) * f j := by ext j; push_cast; ring
  rw [he]
  refine (mass_affine n _ _).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => abs_nonneg _))
  have h : (s : ℝ) ≤ t + 1 := by exact_mod_cast hs
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]

private noncomputable def seed (a : ℕ → ℝ) (k j : ℕ) : ℝ :=
  ∏ i ∈ range k, (a i - j)

private theorem mass_seed (n t : ℕ) (a : ℕ → ℝ) (k : ℕ)
    (ha : ∀ i < k, 1 ≤ a i ∧ a i ≤ n + t + 1) (m s : ℕ) (hs : s + m ≤ t + 1) :
    mass n (fun j => step^[m] (seed a k) (j + s)) ≤
      k.descFactorial m * (n + t + 1 : ℝ) ^ (k - m) := by
  induction k generalizing m s with
  | zero =>
    rcases m with _ | m
    · simpa [seed] using (mass_one n).le
    have he : step^[m + 1] (seed a 0) = 0 := by
      rw [Function.iterate_succ_apply]
      have hz : step (seed a 0) = 0 := by ext i; simp [seed, step]
      rw [hz]
      exact Function.iterate_fixed (show step (0 : ℕ → ℝ) = 0 by ext i; simp [step]) m
    simp [he, mass, fhat]
  | succ k ih =>
    have hk := ha k (Nat.lt_succ_self _)
    have hi := ih (fun i h => ha i (by omega))
    have he : seed a (k + 1) = fun j => (a k - j) * seed a k j := by
      ext j
      rw [seed, seed, prod_range_succ, mul_comm]
    rw [he]
    rcases m with _ | m
    · rw [Function.iterate_zero, Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul,
        pow_succ']
      refine (linear_le n t hk.1 hk.2 hs (fun j => seed a k (j + s))).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa using hi 0 s hs
    simp_rw [diff_mul_linear, Nat.add_assoc _ s 1]
    refine (mass_add n _ _ (by positivity)).trans ?_
    rw [← descend]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hi m (s + 1) (by omega)) (by positivity))
    exact (linear_le n t hk.1 hk.2 (by omega) _).trans
      (mul_le_mul_of_nonneg_left (hi (m + 1) s hs) (by positivity))

private theorem numerator (n t : ℕ) :
    mass n (step^[t + 1] (product n t)) ≤
      (2 * t + 1).descFactorial (t + 1) * (n + t + 1 : ℝ) ^ t := by
  let a (i : ℕ) : ℝ := if i < t then (i : ℝ) + 1 else n + (i - t : ℕ) + 1
  have ha (i : ℕ) (hi : i < t + (t + 1)) : 1 ≤ a i ∧ a i ≤ n + t + 1 := by
    have h : ((i - t : ℕ) : ℝ) ≤ t := by exact_mod_cast (show i - t ≤ t by omega)
    unfold a
    split
    · have ht : (i : ℝ) ≤ t := by exact_mod_cast (show i ≤ t by omega)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) n]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (i - t)]
  have he : seed a (t + (t + 1)) = product n t := by
    ext j
    rw [seed, prod_range_add, product]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [show a i = i + 1 from ite_eq_left (mem_range.1 hi)]
    exact prod_congr rfl fun i _ => by simp [a]
  have h := mass_seed n t a _ ha (t + 1) 0 (by omega)
  rw [he, show t + (t + 1) - (t + 1) = t by omega, show t + (t + 1) = 2 * t + 1 by omega] at h
  exact h

private theorem denominator (n t : ℕ) :
    (t.factorial : ℝ) * (n + 1 : ℝ) ^ (t + 1) ≤ product n t 0 := by
  simp only [product, Nat.cast_zero, sub_zero, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => by positivity)
  rw [show (n + 1 : ℝ) ^ (t + 1) = ∏ _i ∈ range (t + 1), (n + 1 : ℝ) by simp]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by linarith [Nat.cast_nonneg (α := ℝ) i]

private theorem ratio (ht : t ≤ n) :
    (2 * t + 1).descFactorial (t + 1) * (n + t + 1 : ℝ) ^ t ≤
      8 ^ t * product n t 0 := by
  have hc : (((2 * t + 1).choose (t + 1)) : ℝ) ≤ (4 : ℝ) ^ t := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast Nat.choose_succ_le_two_pow (2 * t) (t + 1)
  have ht' : (t : ℝ) ≤ n := by exact_mod_cast ht
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (denominator n t) (by positivity))
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add ht' le_rfl)
    (Nat.cast_nonneg (α := ℝ) t.factorial)) hc (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) (show (n + t + 1 : ℝ) ≤ 2 * (n + 1) by linarith) t)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, pow_succ, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
  ring

/-- **Variation bound with no dependence on n.** At degree t the
total absolute weight of the signed average costs at most 3t bits. -/
theorem sum_abs_le (ht : t ≤ n) : ∑ z, |coeff n t z| ≤ 8 ^ t := by
  have h (z : Fin n → Bool) :
      coeff n t z = fhat (fun x => step^[t + 1] (product n t) (wt x)) z / product n t 0 := by
    simp only [coeff, fhat, kernel, div_mul_eq_mul_div, ← sum_div]
    ring
  simp only [h, abs_div, abs_of_pos (product_pos n t), ← sum_div]
  exact (div_le_iff₀ (product_pos n t)).2 ((numerator n t).trans (ratio ht))

end SignedCube
