/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.VdCDifference
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Weyl's equidistribution theorem for polynomials

If `P ∈ ℝ[X]` has degree `d ≥ 1` and irrational leading coefficient, then the sequence
`P(n) mod 1` is equidistributed in `ℝ/ℤ`. In particular `α n^d` is equidistributed for
irrational `α` and `d ≥ 1`.

Proof by induction on the degree. Degree one is `WeylCriterion.equidistributed_linear`.
For degree `d + 2`, the difference `P(X + m) - P(X)` (`taylor m P - P`) has degree `d + 1`
and leading coefficient `(d + 2) m · lead P`, again irrational, so all difference
sequences are equidistributed and van der Corput's difference theorem applies.

## Main results

* `WeylPolynomial.equidistributed_eval`: Weyl's theorem for polynomials.
* `WeylPolynomial.equidistributed_mul_pow`: `α n^d` is equidistributed.
-/

open MeasureTheory Filter Topology Finset AddCircle Polynomial

namespace WeylPolynomial

local notation "𝕋" => AddCircle (1 : ℝ)

open WeylCriterion

variable {P : ℝ[X]} {d : ℕ}

lemma eval_hasseDeriv (hP : P.natDegree = d + 2) (m : ℝ) :
    (hasseDeriv (d + 1) P).eval m = P.coeff (d + 1) + (d + 2) * P.leadingCoeff * m := by
  have hle : (hasseDeriv (d + 1) P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P (d + 1)).trans (by omega)
  rw [eq_X_add_C_of_natDegree_le_one hle, eval_add, eval_mul, eval_C, eval_X, eval_C,
    hasseDeriv_coeff, hasseDeriv_coeff, leadingCoeff, hP]
  have e1 : 1 + (d + 1) = d + 2 := by omega
  rw [e1, zero_add, Nat.choose_self, Nat.choose_succ_self_right]
  push_cast
  ring

lemma coeff_sub_top (hP : P.natDegree = d + 2) (m : ℝ) : (taylor m P - P).coeff (d + 1) =
    (d + 2) * P.leadingCoeff * m := by
  rw [coeff_sub, taylor_coeff, eval_hasseDeriv hP]
  ring

lemma coeff_sub_eq_zero (hP : P.natDegree = d + 2) (m : ℝ) {j : ℕ} (hj : d + 1 < j) :
    (taylor m P - P).coeff j = 0 := by
  rw [coeff_sub]
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
  · have h' : j = P.natDegree := by omega
    rw [h', coeff_taylor_natDegree, leadingCoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_self]

lemma natDegree_sub (hP : P.natDegree = d + 2) (hl : P.leadingCoeff ≠ 0) {m : ℝ} (hm : m ≠ 0) :
    (taylor m P - P).natDegree = d + 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
      coeff_sub_eq_zero hP m (by exact_mod_cast hj)
  · rw [coeff_sub_top hP]
    have : (d : ℝ) + 2 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero this hl) hm

/-- **Weyl's equidistribution theorem for polynomials**: if `P ∈ ℝ[X]` has degree `≥ 1` and
irrational leading coefficient, then `P(n) mod 1` is equidistributed. -/
theorem equidistributed_eval :
    ∀ (d : ℕ) (P : ℝ[X]), P.natDegree = d + 1 → Irrational P.leadingCoeff →
      Equidistributed fun n : ℕ => ((P.eval (n : ℝ) : ℝ) : 𝕋) := by
  intro d
  induction d with
  | zero =>
    intro P hP hl
    have hle : P.natDegree ≤ 1 := hP.le
    have hl1 : P.leadingCoeff = P.coeff 1 := by rw [leadingCoeff, hP]
    have e : (fun n : ℕ => ((P.eval (n : ℝ) : ℝ) : 𝕋)) =
        fun n => n • ((P.coeff 1 : ℝ) : 𝕋) + ((P.coeff 0 : ℝ) : 𝕋) := by
      funext n
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_add, nsmul_eq_mul]
      congr 1
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hle]
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C, mul_comm]
    rw [e]
    rw [hl1] at hl
    exact equidistributed_linear hl _
  | succ d ih =>
    intro P hP hl
    have hl0 : P.leadingCoeff ≠ 0 := fun h => hl.ne_rat 0 (by rw [h]; simp)
    refine VdCDifference.equidistributed_of_diff _ fun m hm => ?_
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hdeg := natDegree_sub hP hl0 hm0
    have hirr : Irrational (taylor (m : ℝ) P - P).leadingCoeff := by
      rw [leadingCoeff, hdeg, coeff_sub_top hP]
      have h := hl.natCast_mul (m := (d + 2) * m) (by positivity)
      have e : (((d + 2) * m : ℕ) : ℝ) * P.leadingCoeff = (d + 2) * P.leadingCoeff * m := by
        push_cast
        ring
      rwa [e] at h
    have h := ih _ hdeg hirr
    have e : (fun n : ℕ => ((P.eval ((n + m : ℕ) : ℝ) : ℝ) : 𝕋) - ((P.eval (n : ℝ) : ℝ) : 𝕋)) =
        fun n : ℕ => (((taylor (m : ℝ) P - P).eval (n : ℝ) : ℝ) : 𝕋) := by
      funext n
      rw [eval_sub, taylor_eval, AddCircle.coe_sub, Nat.cast_add]
    rw [e]
    exact h

/-- `α n^d` is equidistributed mod 1 for irrational `α` and `d ≥ 1`. -/
theorem equidistributed_mul_pow {α : ℝ} (hα : Irrational α) {d : ℕ} (hd : 1 ≤ d) :
    Equidistributed fun n : ℕ => ((α * (n : ℝ) ^ d : ℝ) : 𝕋) := by
  have hα0 : α ≠ 0 := fun h => hα.ne_rat 0 (by rw [h]; simp)
  have h := equidistributed_eval (d - 1) (C α * X ^ d)
    (by rw [natDegree_C_mul_X_pow d α hα0]; omega)
    (by rwa [leadingCoeff_C_mul_X_pow])
  have e : (fun n : ℕ => (((C α * X ^ d).eval (n : ℝ) : ℝ) : 𝕋)) =
      fun n : ℕ => ((α * (n : ℝ) ^ d : ℝ) : 𝕋) := by
    funext n
    rw [eval_mul, eval_C, eval_pow, eval_X]
  rwa [e] at h

end WeylPolynomial
