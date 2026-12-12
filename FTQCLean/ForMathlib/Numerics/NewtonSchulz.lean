/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Newton–Schulz and hyperpower iterations for the inverse

Let `R` be a normed ring and `A ∈ R`. The **hyperpower iteration of order `p`** updates an
approximate inverse `X` by
`X ↦ X (1 + E + E² + ⋯ + E^{p-1})`, where `E = 1 - A X` is the residual.
For `p = 2` this is the **Newton–Schulz** (Hotelling–Bodewig) iteration `X ↦ X (2 - A X)`.

* `residual_step`: the new residual is exactly `E^p`.
* `residual_iter`: after `k` steps the residual is `(1 - A X₀)^{p^k}`.
* `norm_residual_le`: `‖1 - A Xₖ‖ ≤ ‖1 - A X₀‖^{p^k}`, which is convergence of order `p`
  (quadratic for Newton–Schulz) as soon as `‖1 - A X₀‖ < 1`.
* `norm_sub_le`: if `B A = 1`, then `‖B - Xₖ‖ ≤ ‖B‖ ‖1 - A X₀‖^{p^k}`.

No commutativity is needed, so the statements hold for matrices with any submultiplicative norm.

## References

* G. Schulz, *Iterative Berechnung der reziproken Matrix*, Z. Angew. Math. Mech. 13 (1933).
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses*, 2nd ed., Springer (2003), §7.7.
-/

open Finset

namespace NewtonSchulz

variable {R : Type*} [Ring R]

/-- One step of the hyperpower iteration of order `p`. -/
def step (p : ℕ) (A X : R) : R := X * ∑ i ∈ range p, (1 - A * X) ^ i

/-- The iterates. -/
def iter (p : ℕ) (A X₀ : R) : ℕ → R
  | 0 => X₀
  | k + 1 => step p A (iter p A X₀ k)

/-- For `p = 2` the step is the Newton–Schulz step `X (2 - A X)`. -/
lemma step_two (A X : R) : step 2 A X = X * (2 - A * X) := by
  simp only [step, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
  congr 1
  rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm]
  abel

/-- The residual of one step is the `p`-th power of the residual. -/
theorem residual_step (p : ℕ) (A X : R) : 1 - A * step p A X = (1 - A * X) ^ p := by
  rw [step, ← mul_assoc]
  have h := mul_neg_geom_sum (1 - A * X) p
  rw [sub_sub_cancel] at h
  rw [h, sub_sub_cancel]

/-- After `k` steps the residual is `(1 - A X₀)^{p^k}`. -/
theorem residual_iter (p : ℕ) (A X₀ : R) (k : ℕ) :
    1 - A * iter p A X₀ k = (1 - A * X₀) ^ p ^ k := by
  induction k with
  | zero => simp [iter]
  | succ k ih => rw [iter, residual_step, ih, ← pow_mul, pow_succ]

/-- If `B A = 1`, the error is `B - Xₖ = B (1 - A Xₖ)`. -/
lemma sub_eq {A B : R} (hB : B * A = 1) (X : R) : B - X = B * (1 - A * X) := by
  rw [mul_sub, mul_one, ← mul_assoc, hB, one_mul]

variable {S : Type*} [NormedRing S] [NormOneClass S]

/-- **Order-`p` convergence**: `‖1 - A Xₖ‖ ≤ ‖1 - A X₀‖^{p^k}`. -/
theorem norm_residual_le (p : ℕ) (A X₀ : S) (k : ℕ) :
    ‖1 - A * iter p A X₀ k‖ ≤ ‖1 - A * X₀‖ ^ p ^ k := by
  rw [residual_iter]; exact norm_pow_le _ _

/-- One step contracts the residual: `‖1 - A X'‖ ≤ ‖1 - A X‖^p`. -/
theorem norm_residual_step_le (p : ℕ) (A X : S) :
    ‖1 - A * step p A X‖ ≤ ‖1 - A * X‖ ^ p := by
  rw [residual_step]; exact norm_pow_le _ _

/-- **Error bound**: if `B A = 1` then `‖B - Xₖ‖ ≤ ‖B‖ ‖1 - A X₀‖^{p^k}`. -/
theorem norm_sub_le (p : ℕ) {A B : S} (hB : B * A = 1) (X₀ : S) (k : ℕ) :
    ‖B - iter p A X₀ k‖ ≤ ‖B‖ * ‖1 - A * X₀‖ ^ p ^ k := by
  rw [sub_eq hB]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_residual_le p A X₀ k)
    (norm_nonneg _))

/-- **Newton–Schulz converges quadratically**: with `q = ‖1 - A X₀‖`,
`‖B - Xₖ‖ ≤ ‖B‖ q^{2^k}` for the iteration `X ↦ X (2 - A X)`. -/
theorem newton_schulz {A B : S} (hB : B * A = 1) (X₀ : S) (k : ℕ) :
    ‖B - iter 2 A X₀ k‖ ≤ ‖B‖ * ‖1 - A * X₀‖ ^ 2 ^ k :=
  norm_sub_le 2 hB X₀ k

end NewtonSchulz
