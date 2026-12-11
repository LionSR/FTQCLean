/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MinimaxLowerBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Pi

/-!
# Hellinger affinity, total variation, and testing with `n` samples

For finite distributions `P, Q` let `BC(P, Q) = ∑ₓ √(P x Q x)` be the **Bhattacharyya
coefficient** (Hellinger affinity); the squared Hellinger distance is `H² = 1 - BC`.

* `Hellinger.one_sub_bc_le_tv`: `1 - BC ≤ TV`.
* `Hellinger.tv_le` (**Le Cam's inequality**): `TV ≤ √(1 - BC²)`.
* `Hellinger.bc_pow` (**tensorization**): for the `n`-fold product distributions,
  `BC(Pⁿ, Qⁿ) = BC(P, Q)ⁿ`.
* `Hellinger.test_error_n`: any test based on `n` i.i.d. samples has
  `P(reject) + Q(accept) ≥ 1 - √(1 - BC(P,Q)^{2n})`. So reliable testing needs
  `n ≳ 1 / H²(P, Q)` samples.

## References

* L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer 1986.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer 2009, §2.4.
-/

open Finset Real

namespace Hellinger

variable {α : Type*} [Fintype α]

/-- The Bhattacharyya coefficient `∑ₓ √(P x Q x)`. -/
noncomputable def bc (P Q : α → ℝ) : ℝ := ∑ x, √(P x * Q x)

theorem bc_nonneg (P Q : α → ℝ) : 0 ≤ bc P Q := sum_nonneg fun _ _ => sqrt_nonneg _

theorem sum_sqrt_sq {P : α → ℝ} (hP : IsProbDist P) : ∑ x, √(P x) ^ 2 = 1 := by
  simp only [sq_sqrt (hP.nonneg _), hP.sum_eq_one]

theorem bc_eq {P Q : α → ℝ} (hP : IsProbDist P) : bc P Q = ∑ x, √(P x) * √(Q x) :=
  sum_congr rfl fun x _ => sqrt_mul (hP.nonneg x) _

theorem bc_le_one {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) : bc P Q ≤ 1 := by
  rw [bc_eq hP]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => √(P x)) (fun x => √(Q x))
  simp only [sum_sqrt_sq hP, sum_sqrt_sq hQ, sqrt_one, mul_one] at h
  exact h

/-- `1 - BC ≤ TV`: since `√(P Q) ≥ min(P, Q)` and `∑ min(P, Q) = 1 - TV`. -/
theorem one_sub_bc_le_tv {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    1 - bc P Q ≤ statDist P Q := by
  have hmin : ∀ x, min (P x) (Q x) ≤ √(P x * Q x) := by
    intro x
    have h0 : 0 ≤ min (P x) (Q x) := le_min (hP.nonneg x) (hQ.nonneg x)
    rw [← sqrt_sq h0]
    refine sqrt_le_sqrt ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 (hP.nonneg x)
  have hid : ∀ x, min (P x) (Q x) = (P x + Q x - |P x - Q x|) / 2 := by
    intro x
    rcases le_total (P x) (Q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hsum : ∑ x, min (P x) (Q x) = 1 - statDist P Q := by
    simp only [hid, ← sum_div, sum_sub_distrib, sum_add_distrib, hP.sum_eq_one, hQ.sum_eq_one,
      statDist]
    ring
  have := sum_le_sum fun x (_ : x ∈ univ) => hmin x
  rw [hsum] at this
  unfold bc
  linarith

/-- **Le Cam's inequality**: `TV ≤ √(1 - BC²)`. -/
theorem tv_le {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) :
    statDist P Q ≤ √(1 - bc P Q ^ 2) := by
  set a : α → ℝ := fun x => √(P x)
  set b : α → ℝ := fun x => √(Q x)
  have hfac : ∀ x, |P x - Q x| = |a x - b x| * (a x + b x) := by
    intro x
    have hpx : P x = a x ^ 2 := (sq_sqrt (hP.nonneg x)).symm
    have hqx : Q x = b x ^ 2 := (sq_sqrt (hQ.nonneg x)).symm
    rw [hpx, hqx, show a x ^ 2 - b x ^ 2 = (a x - b x) * (a x + b x) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => |a x - b x|) (fun x => a x + b x)
  simp only [sq_abs] at hcs
  have ha : ∑ x, a x ^ 2 = 1 := sum_sqrt_sq hP
  have hb : ∑ x, b x ^ 2 = 1 := sum_sqrt_sq hQ
  have hab : ∑ x, a x * b x = bc P Q := (bc_eq hP).symm
  have e1 : ∑ x, (a x - b x) ^ 2 = 2 - 2 * bc P Q := by
    have : ∀ x, (a x - b x) ^ 2 = a x ^ 2 + b x ^ 2 - 2 * (a x * b x) := fun x => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, ha, hb, hab]
    ring
  have e2 : ∑ x, (a x + b x) ^ 2 = 2 + 2 * bc P Q := by
    have : ∀ x, (a x + b x) ^ 2 = a x ^ 2 + b x ^ 2 + 2 * (a x * b x) := fun x => by ring
    simp only [this, sum_add_distrib, ← mul_sum, ha, hb, hab]
    ring
  rw [e1, e2, ← sqrt_mul (by linarith [bc_le_one hP hQ])] at hcs
  have e3 : (2 - 2 * bc P Q) * (2 + 2 * bc P Q) = 2 ^ 2 * (1 - bc P Q ^ 2) := by ring
  rw [e3, sqrt_mul (by positivity), sqrt_sq (by norm_num)] at hcs
  rw [statDist]
  simp only [hfac]
  linarith

section Product

variable {n : ℕ}

/-- The `n`-fold product distribution. -/
def pow (P : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ := ∏ i, P (x i)

theorem pow_isProbDist {P : α → ℝ} (hP : IsProbDist P) (n : ℕ) : IsProbDist (pow P n) := by
  refine ⟨fun x => prod_nonneg fun i _ => hP.nonneg _, ?_⟩
  unfold pow
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => P a)]
  simp [hP.sum_eq_one]

/-- **Tensorization** of the Bhattacharyya coefficient. -/
theorem bc_pow {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (n : ℕ) :
    bc (pow P n) (pow Q n) = bc P Q ^ n := by
  have h : ∀ x : Fin n → α, √(pow P n x * pow Q n x) = ∏ i, √(P (x i) * Q (x i)) := by
    intro x
    rw [pow, pow, ← prod_mul_distrib]
    exact sqrt_prod _ fun i _ => mul_nonneg (hP.nonneg _) (hQ.nonneg _)
  simp only [bc, h]
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => √(P a * Q a))]
  simp

/-- **Testing with `n` samples**: every test has total error at least
`1 - √(1 - BC(P, Q)^{2n})`. -/
theorem test_error_n {P Q : α → ℝ} (hP : IsProbDist P) (hQ : IsProbDist Q) (n : ℕ)
    [DecidableEq α] (s : Finset (Fin n → α)) :
    1 - √(1 - bc P Q ^ (2 * n)) ≤ ∑ x ∈ sᶜ, pow P n x + ∑ x ∈ s, pow Q n x := by
  have h := MinimaxLowerBounds.test_error_ge (pow_isProbDist hP n) (pow_isProbDist hQ n) s
  have htv := tv_le (pow_isProbDist hP n) (pow_isProbDist hQ n)
  rw [bc_pow hP hQ, ← pow_mul, mul_comm] at htv
  linarith

end Product

end Hellinger
