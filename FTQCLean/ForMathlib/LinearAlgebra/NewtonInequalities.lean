/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Newton's inequalities

For real numbers `x₁, …, xₙ` with elementary symmetric polynomials `eₖ` and normalised means
`Eₖ = eₖ / C(n, k)`, **Newton's inequalities** state `E_{k-1} E_{k+1} ≤ Eₖ²` for `1 ≤ k < n`.

**Proof.** The polynomial `P(t) = ∏ (t + xᵢ) = ∑ eⱼ t^{n-j}` splits over `ℝ`. Splitting over `ℝ`
is preserved by differentiation (Rolle: `Polynomial.card_roots_le_derivative`) and by reversal of
coefficients. Differentiating `n - k - 1` times, reversing, and differentiating `k - 1` times
leaves a quadratic `a t² + b t + c` with `a ∝ e_{k-1}`, `b ∝ eₖ`, `c ∝ e_{k+1}`. It has a real
root, so `b² ≥ 4ac`, which is Newton's inequality.

* `Splits.derivative'` : over `ℝ`, the derivative of a split polynomial splits.
* `Splits.reverse'` : the reversal of a split polynomial splits.
* `newton_factorial` : `j! (l+2)! (j+2)! l! · e_j e_{j+2} ≤ ((j+1)! (l+1)!)² e_{j+1}²` for
  `n = j + l + 2`.
* `newton` : `E_{k-1} E_{k+1} ≤ Eₖ²`.

## References

* G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, Cambridge (1934), §2.22.
-/

open Polynomial Finset

namespace NewtonInequalities

/-- Over `ℝ`, differentiation preserves splitting (by Rolle's theorem). -/
theorem Splits.derivative' {p : ℝ[X]} (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := card_roots' (derivative p)
  rw [natDegree_derivative] at h2 ⊢
  omega

theorem Splits.iterate_derivative' {p : ℝ[X]} (hp : p.Splits) (m : ℕ) :
    (derivative^[m] p).Splits := by
  induction m with
  | zero => exact hp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact Splits.derivative' ih

/-- The reversal of a split polynomial splits. -/
theorem Splits.reverse' {K : Type*} [Field K] {p : K[X]} (hp : p.Splits) : p.reverse.Splits := by
  rw [hp.eq_prod_roots, reverse_mul_of_domain, reverse_C]
  refine Splits.C_mul ?_ _
  induction p.roots using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
    exact Splits.C 1
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
    refine Splits.mul (Splits.of_natDegree_le_one ?_) ih
    refine (reverse_natDegree_le _).trans ?_
    rw [natDegree_X_sub_C]

/-- **Newton's inequality**, factorial form. For a multiset of `j + l + 2` reals,
`j! (l+2)! (j+2)! l! · e_j e_{j+2} ≤ ((j+1)! (l+1)!)² e_{j+1}²`. -/
theorem newton_factorial (s : Multiset ℝ) (j l : ℕ) (hs : Multiset.card s = j + l + 2) :
    (j.factorial * (l + 2).factorial * (j + 2).factorial * l.factorial : ℝ) *
        (s.esymm j * s.esymm (j + 2)) ≤
      ((j + 1).factorial * (l + 1).factorial : ℝ) ^ 2 * s.esymm (j + 1) ^ 2 := by
  set P : ℝ[X] := (s.map fun r => X + C r).prod
  have hPs : P.Splits := Splits.multisetProd fun f hf => by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_add_C r
  have hPc : ∀ m, m ≤ j + l + 2 → P.coeff m = s.esymm (j + l + 2 - m) := fun m hm => by
    rw [← hs]; exact Multiset.prod_X_add_C_coeff s (hs ▸ hm)
  have hPz : ∀ m, j + l + 2 < m → P.coeff m = 0 := by
    intro m hm
    rw [show P = _ from Multiset.prod_X_add_C_eq_sum_esymm s, finsetSum_coeff]
    refine sum_eq_zero fun i hi => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  set Q := derivative^[l] P
  have hQc : ∀ m, Q.coeff m = ((m + l).descFactorial l : ℝ) * P.coeff (m + l) := by
    intro m
    rw [coeff_iterate_derivative, nsmul_eq_mul]
  have hQdeg : Q.natDegree = j + 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have : j + 2 < m := by exact_mod_cast hm
      rw [hQc, hPz _ (by omega), mul_zero]
    · rw [hQc, hPc _ (by omega), show j + l + 2 - (j + 2 + l) = 0 by omega, Multiset.esymm_zero,
        mul_one]
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
  set R := Q.reverse
  have hRc : ∀ i, i ≤ 2 → R.coeff (i + j) = Q.coeff (2 - i) := by
    intro i hi
    rw [coeff_reverse, hQdeg, revAt_le (by omega)]
    congr 1
    omega
  have hRz : ∀ i, 3 ≤ i → R.coeff (i + j) = 0 := by
    intro i hi
    rw [coeff_reverse, hQdeg]
    have : revAt (j + 2) (i + j) = i + j := by
      change revAtFun (j + 2) (i + j) = i + j
      rw [revAtFun, ite_eq_right (by omega)]
    rw [this, coeff_eq_zero_of_natDegree_lt (by rw [hQdeg]; omega)]
  set T := derivative^[j] R
  have hTc : ∀ i, T.coeff i = ((i + j).descFactorial j : ℝ) * R.coeff (i + j) := by
    intro i
    rw [coeff_iterate_derivative, nsmul_eq_mul]
  have hTs : T.Splits :=
    Splits.iterate_derivative' (Splits.reverse' (Splits.iterate_derivative' hPs l)) j
  set a := T.coeff 2
  set b := T.coeff 1
  set c := T.coeff 0
  have hT : ∀ x, T.eval x = a * (x * x) + b * x + c := by
    intro x
    have hdeg : T.natDegree < 3 := by
      rw [Nat.lt_iff_add_one_le, ← Nat.lt_iff_add_one_le]
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_)
        (by norm_num : 2 < 3)
      have : 2 < m := by exact_mod_cast hm
      rw [hTc, hRz m (by omega), mul_zero]
    rw [eval_eq_sum_range' hdeg]
    simp [sum_range_succ, a, b, c]
    ring
  have hdisc : 4 * a * c ≤ b ^ 2 := by
    by_cases ha : a = 0
    · rw [ha, mul_zero, zero_mul]; exact sq_nonneg b
    · have hdeg : T.degree ≠ 0 := by
        intro h0
        have : T.natDegree = 0 := natDegree_eq_of_degree_eq_some (n := 0) h0
        have h2 : T.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        exact ha h2
      obtain ⟨x, hx⟩ := hTs.exists_eval_eq_zero hdeg
      rw [hT] at hx
      have := discrim_eq_sq_of_quadratic_eq_zero hx
      rw [discrim] at this
      nlinarith [sq_nonneg (2 * a * x + b)]
  -- identify the coefficients
  have hc : c = (j.descFactorial j : ℝ) * ((2 + l).descFactorial l : ℝ) * s.esymm j := by
    have h1 := hTc 0
    have h2 := hRc 0 (by norm_num)
    have h3 := hQc 2
    have h4 := hPc (2 + l) (by omega)
    rw [zero_add] at h1 h2
    rw [show j + l + 2 - (2 + l) = j by omega] at h4
    rw [show c = T.coeff 0 from rfl, h1, h2, Nat.sub_zero, h3, h4]
    ring
  have hb : b = ((1 + j).descFactorial j : ℝ) * ((1 + l).descFactorial l : ℝ) *
      s.esymm (j + 1) := by
    have h1 := hTc 1
    have h2 := hRc 1 (by norm_num)
    have h3 := hQc 1
    have h4 := hPc (1 + l) (by omega)
    rw [show j + l + 2 - (1 + l) = j + 1 by omega] at h4
    rw [show b = T.coeff 1 from rfl, h1, h2, show 2 - 1 = 1 from rfl, h3, h4]
    ring
  have ha' : a = ((2 + j).descFactorial j : ℝ) * (l.descFactorial l : ℝ) * s.esymm (j + 2) := by
    have h1 := hTc 2
    have h2 := hRc 2 (by norm_num)
    have h3 := hQc 0
    have h4 := hPc l (by omega)
    rw [zero_add] at h3
    rw [show j + l + 2 - l = j + 2 by omega] at h4
    rw [show a = T.coeff 2 from rfl, h1, h2, show 2 - 2 = 0 from rfl, h3, h4]
    ring
  have f1 : (j.descFactorial j : ℝ) = j.factorial := by rw [Nat.descFactorial_self]
  have f2 : (l.descFactorial l : ℝ) = l.factorial := by rw [Nat.descFactorial_self]
  have f3 : ((1 + j).descFactorial j : ℝ) = (j + 1).factorial := by
    rw [show 1 + j = j + 1 by omega]
    have := Nat.factorial_mul_descFactorial (show j ≤ j + 1 by omega)
    rw [show j + 1 - j = 1 by omega, Nat.factorial_one, one_mul] at this
    exact_mod_cast this
  have f4 : ((1 + l).descFactorial l : ℝ) = (l + 1).factorial := by
    rw [show 1 + l = l + 1 by omega]
    have := Nat.factorial_mul_descFactorial (show l ≤ l + 1 by omega)
    rw [show l + 1 - l = 1 by omega, Nat.factorial_one, one_mul] at this
    exact_mod_cast this
  have f5 : 2 * ((2 + j).descFactorial j : ℝ) = (j + 2).factorial := by
    rw [show 2 + j = j + 2 by omega]
    have := Nat.factorial_mul_descFactorial (show j ≤ j + 2 by omega)
    rw [show j + 2 - j = 2 by omega, Nat.factorial_two] at this
    exact_mod_cast this
  have f6 : 2 * ((2 + l).descFactorial l : ℝ) = (l + 2).factorial := by
    rw [show 2 + l = l + 2 by omega]
    have := Nat.factorial_mul_descFactorial (show l ≤ l + 2 by omega)
    rw [show l + 2 - l = 2 by omega, Nat.factorial_two] at this
    exact_mod_cast this
  rw [ha', hb, hc, f1, f2, f3, f4] at hdisc
  rw [← f5, ← f6]
  nlinarith [hdisc]

/-- **Newton's inequalities**: with `Eₖ = eₖ / C(n, k)`, `E_{k-1} E_{k+1} ≤ Eₖ²` for
`1 ≤ k < n`. -/
theorem newton (s : Multiset ℝ) {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ Multiset.card s) :
    s.esymm (k - 1) / (Multiset.card s).choose (k - 1) *
        (s.esymm (k + 1) / (Multiset.card s).choose (k + 1)) ≤
      (s.esymm k / (Multiset.card s).choose k) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, Multiset.card s = j + l + 2 := ⟨Multiset.card s - j - 2, by omega⟩
  have h := newton_factorial s j l hl
  rw [hl, show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]
  have c1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + l + 2 by omega)
  have c2 := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ j + l + 2 by omega)
  have c3 := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ j + l + 2 by omega)
  rw [show j + l + 2 - j = l + 2 by omega] at c1
  rw [show j + l + 2 - (j + 1) = l + 1 by omega] at c2
  rw [show j + l + 2 - (j + 2) = l by omega] at c3
  set N := ((j + l + 2).factorial : ℝ)
  have hN : 0 < N := by positivity
  have e1 : ((j + l + 2).choose j : ℝ) = N / (j.factorial * (l + 2).factorial) := by
    rw [eq_div_iff (by positivity), ← mul_assoc, show N = ((j + l + 2).factorial : ℝ) from rfl]
    exact_mod_cast c1
  have e2 : ((j + l + 2).choose (j + 1) : ℝ) = N / ((j + 1).factorial * (l + 1).factorial) := by
    rw [eq_div_iff (by positivity), ← mul_assoc, show N = ((j + l + 2).factorial : ℝ) from rfl]
    exact_mod_cast c2
  have e3 : ((j + l + 2).choose (j + 2) : ℝ) = N / ((j + 2).factorial * l.factorial) := by
    rw [eq_div_iff (by positivity), ← mul_assoc, show N = ((j + l + 2).factorial : ℝ) from rfl]
    exact_mod_cast c3
  rw [e1, e2, e3]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div]
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hN2 : 0 < N ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h hN2.le]

end NewtonInequalities
