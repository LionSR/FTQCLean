/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.AME.QuantumMDSQubit

/-!
# The quantum Singleton bound from the weight enumerators

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
L6256–6260 (Section 7.4.4), remarks that the constraints on the weight enumerators, handled
through the Krawtchouk polynomials, give another proof of the quantum Singleton bound
`n - k ≥ 2(d - 1)` (Theorem 7.3) and can give tighter bounds on the existence of codes. The
passage names no particular bound besides the Singleton bound.

We give this second proof for qubit codes, following E. M. Rains, *Nonbinary quantum codes*,
arXiv:quant-ph/9703048, proof of Theorem 2. It uses only the quantum MacWilliams identity
(Theorem 7.8), through its binomial moments, and the characterization of the distance by
`A_j = B_j` for `j < d` (Theorem 7.7 (c)); the no-cloning argument of `QCode.singleton_bound` is
not used. Write `K` for the dimension of the code and `δ = d - 1`.

1. The binomial moments of the identity and of its inverse
   (`QCode.weightCoeff_binomialMoment`, `QCode.dualWeightCoeff_binomialMoment`):
   `2^n K ∑_j A_j C(n - j, s) = 4^{n-s} ∑_{j ≤ s} B_j C(n - j, s - j)` and
   `2^n ∑_j B_j C(n - j, s) = K 4^{n-s} ∑_{j ≤ s} A_j C(n - j, s - j)`.
2. If `n ≤ 2δ`, then at `s = n - min(δ, n)` only coefficients with `j ≤ δ`, where `A_j = B_j`,
   occur, and the two moments give `K² = 1` (`QCode.two_mul_add_one_le_card_of_macWilliams`).
3. If `n ≥ 2δ + 1`, the first moment at `s = δ` reads
   `2^n K ∑_j A_j C(n - j, δ) = 4^{n-δ} ∑_{j ≤ δ} A_j C(n - j, δ - j)`, and
   `C(n - j, δ - j) ≤ C(n - j, δ)` gives `2^n K ≤ 4^{n-δ}`, that is `K 4^δ ≤ 2^n`
   (`QCode.singleton_bound_of_macWilliams`).

## Main statements

* `QCode.dualWeightCoeff_binomialMoment`: the binomial moments of the MacWilliams identity.
* `QCode.two_mul_add_one_le_card_of_macWilliams`: Lemma 7.4 for qubit codes, from the
  enumerators.
* `QCode.singleton_bound_of_macWilliams`: Theorem 7.3 for qubit codes, from the enumerators.
-/

open Finset Module Polynomial

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The binomial moments of the quantum MacWilliams identity** (the coefficient of `u^s` in
Gottesman's Theorem 7.8, `2^n B(x, y) = K A(x + 3y, x - y)`, at `x = u + 1`, `y = 1`):
`2^n ∑_j B_j C(n - j, s) = K 4^{n-s} ∑_{j ≤ s} A_j C(n - j, s - j)`. -/
theorem dualWeightCoeff_binomialMoment (s : ℕ) (hs : s ≤ Fintype.card ι) :
    (2 : ℝ) ^ Fintype.card ι *
        ∑ j ∈ range (Fintype.card ι + 1),
          Q.dualWeightCoeff j * ((Fintype.card ι - j).choose s : ℝ) =
      (finrank ℂ Q : ℝ) * 4 ^ (Fintype.card ι - s) *
        ∑ j ∈ range (s + 1),
          Q.weightCoeff j * ((Fintype.card ι - j).choose (s - j) : ℝ) := by
  set n := Fintype.card ι with hn
  set c : ℝ := (finrank ℂ Q : ℝ)
  let P : ℝ[X] := ∑ j ∈ range (n + 1),
    C ((2 : ℝ) ^ n * Q.dualWeightCoeff j) * (X + C 1) ^ (n - j)
  let R : ℝ[X] := ∑ j ∈ range (n + 1), C (c * Q.weightCoeff j) * ((X + C 4) ^ (n - j) * X ^ j)
  have hPR : P = R := by
    refine Polynomial.funext fun u => ?_
    have h := Q.macWilliams_enumerator (u + 1) 1
    rw [weightEnumerator, dualWeightEnumerator, mul_sum, mul_sum] at h
    simp only [P, R, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
    rw [← hn] at h
    refine ((sum_congr rfl fun j _ => ?_).trans h).trans (sum_congr rfl fun j _ => ?_)
    · simp only [one_pow, mul_one]; ring
    · simp only [c]; ring_nf
  have hc := congrArg (fun p => p.coeff s) hPR
  simp only [P, R, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul,
    ← mul_assoc, coeff_mul_X_pow'] at hc
  rw [mul_sum]
  refine (sum_congr rfl fun j _ => by ring).trans (hc.trans ?_)
  rw [mul_sum, ← sum_range_add_sum_Ico _ (show s + 1 ≤ n + 1 by omega)]
  rw [sum_eq_zero (s := Ico (s + 1) (n + 1)), add_zero]
  · refine sum_congr rfl fun j hj => ?_
    have hj : j ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hj)
    simp only [hj, ↓reduceIte, show n - j - (s - j) = n - s by omega]
    ring
  · intro j hj
    have : ¬ j ≤ s := by have := (mem_Ico.1 hj).1; omega
    simp [this]

/-- **Lemma 7.4 for qubit codes from the weight enumerators** (Rains, arXiv:quant-ph/9703048,
proof of Theorem 2, first case): a qubit code of dimension at least `2` and distance at least
`δ + 1` has `n ≥ 2δ + 1`. If `n ≤ 2δ`, the binomial moments at `s = n - min(δ, n)` involve
only `A_j = B_j` and force `K² = 1`. -/
theorem two_mul_add_one_le_card_of_macWilliams {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1)) : 2 * δ + 1 ≤ Fintype.card ι := by
  by_contra hlt
  set n := Fintype.card ι with hn
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  set s := n - min δ n with hs
  have hsn : s ≤ n := Nat.sub_le _ _
  have h1 := Q.weightCoeff_binomialMoment s hsn
  have h2 := Q.dualWeightCoeff_binomialMoment s hsn
  have hU : ∑ j ∈ range (n + 1), Q.dualWeightCoeff j * ((n - j).choose s : ℝ) =
      ∑ j ∈ range (n + 1), Q.weightCoeff j * ((n - j).choose s : ℝ) := by
    refine sum_congr rfl fun j hj => ?_
    have hjn := mem_range.1 hj
    by_cases hjδ : j ≤ δ
    · rw [hd.weightCoeff_eq (show j < δ + 1 by omega)]
    · rw [Nat.choose_eq_zero_of_lt (show n - j < s by omega), Nat.cast_zero, mul_zero,
        mul_zero]
  have hT : ∑ j ∈ range (s + 1), Q.dualWeightCoeff j * ((n - j).choose (s - j) : ℝ) =
      ∑ j ∈ range (s + 1), Q.weightCoeff j * ((n - j).choose (s - j) : ℝ) :=
    sum_congr rfl fun j hj => by
      rw [hd.weightCoeff_eq (show j < δ + 1 by have := mem_range.1 hj; omega)]
  have hUpos : 0 < ∑ j ∈ range (n + 1), Q.weightCoeff j * ((n - j).choose s : ℝ) := by
    calc (0 : ℝ) < Q.weightCoeff 0 * ((n - 0).choose s : ℝ) := by
          rw [weightCoeff_zero Q hQ, Nat.sub_zero, one_mul]
          exact_mod_cast Nat.choose_pos hsn
      _ ≤ _ := single_le_sum (f := fun j => Q.weightCoeff j * ((n - j).choose s : ℝ))
          (fun j _ => mul_nonneg (Q.weightCoeff_nonneg j) (by positivity))
          (mem_range.2 (Nat.succ_pos n))
  rw [← hn] at h1 h2
  rw [hT] at h1
  rw [hU] at h2
  set U := ∑ j ∈ range (n + 1), Q.weightCoeff j * ((n - j).choose s : ℝ)
  set T := ∑ j ∈ range (s + 1), Q.weightCoeff j * ((n - j).choose (s - j) : ℝ)
  have hK' : (2 : ℝ) ≤ finrank ℂ Q := by exact_mod_cast hK
  have hb : 0 < (4 : ℝ) ^ (n - s) * T := by rw [← h1]; positivity
  have key : ((finrank ℂ Q : ℝ) ^ 2 - 1) * ((4 : ℝ) ^ (n - s) * T) = 0 := by
    linear_combination h1 - (finrank ℂ Q : ℝ) * h2
  rcases mul_eq_zero.1 key with h | h
  · nlinarith
  · exact hb.ne' h

/-- **The quantum Singleton bound for qubit codes from the weight enumerators** (Gottesman,
L6256–6260, the second proof of Theorem 7.3; Rains, arXiv:quant-ph/9703048, proof of Theorem 2):
a qubit code of dimension `K ≥ 2` and distance at least `δ + 1` has `K 4^δ ≤ 2^n`, that is
`n - k ≥ 2(d - 1)`. The hypothesis `2 ≤ K` is necessary (the **Book erratum** of
`QCode.singleton_bound`). The passage states no other existence bound. -/
theorem singleton_bound_of_macWilliams {δ : ℕ} (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => F2) Q (δ + 1)) :
    finrank ℂ Q * 2 ^ (2 * δ) ≤ 2 ^ Fintype.card ι := by
  have hn2 := Q.two_mul_add_one_le_card_of_macWilliams hK hd
  set n := Fintype.card ι with hn
  have hQ : Q ≠ ⊥ := (finrank_pos_iff Q).1 (by omega)
  have h := Q.weightCoeff_binomialMoment δ (by omega)
  rw [← hn] at h
  have hT : ∑ j ∈ range (δ + 1), Q.dualWeightCoeff j * ((n - j).choose (δ - j) : ℝ) =
      ∑ j ∈ range (δ + 1), Q.weightCoeff j * ((n - j).choose (δ - j) : ℝ) :=
    sum_congr rfl fun j hj => by rw [hd.weightCoeff_eq (mem_range.1 hj)]
  rw [hT] at h
  set S := ∑ j ∈ range (n + 1), Q.weightCoeff j * ((n - j).choose δ : ℝ)
  have hle : ∑ j ∈ range (δ + 1), Q.weightCoeff j * ((n - j).choose (δ - j) : ℝ) ≤ S := by
    calc ∑ j ∈ range (δ + 1), Q.weightCoeff j * ((n - j).choose (δ - j) : ℝ)
        ≤ ∑ j ∈ range (δ + 1), Q.weightCoeff j * ((n - j).choose δ : ℝ) := by
          refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Q.weightCoeff_nonneg j)
          have hj : j ≤ δ := Nat.lt_succ_iff.1 (mem_range.1 hj)
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · simp
          · exact_mod_cast (QuantumMDSPure.choose_lt_choose (m := n - j) (by omega)
              (by omega)).le
      _ ≤ S := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun j _ _ => mul_nonneg (Q.weightCoeff_nonneg j) (by positivity)
  have hSpos : 0 < S := by
    calc (0 : ℝ) < Q.weightCoeff 0 * ((n - 0).choose δ : ℝ) := by
          rw [weightCoeff_zero Q hQ, Nat.sub_zero, one_mul]
          exact_mod_cast Nat.choose_pos (by omega)
      _ ≤ S := single_le_sum (f := fun j => Q.weightCoeff j * ((n - j).choose δ : ℝ))
          (fun j _ => mul_nonneg (Q.weightCoeff_nonneg j) (by positivity))
          (mem_range.2 (Nat.succ_pos n))
  have hreal : (2 : ℝ) ^ n * (finrank ℂ Q : ℝ) ≤ 4 ^ (n - δ) := by
    refine le_of_mul_le_mul_right ?_ hSpos
    rw [h]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have h4 : (4 : ℝ) ^ (n - δ) * 2 ^ (2 * δ) = 2 ^ n * 2 ^ n := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hfin : (2 : ℝ) ^ n * ((finrank ℂ Q : ℝ) * 2 ^ (2 * δ)) ≤ 2 ^ n * 2 ^ n := by
    rw [← h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hreal (by positivity)
  exact_mod_cast le_of_mul_le_mul_left hfin (by positivity)

end QCode
