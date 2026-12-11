/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Firmly nonexpansive operators and their fixed-point iteration

A map `T` on a real inner product space is *firmly nonexpansive* if
`‖T x - T y‖² ≤ ⟨x - y, T x - T y⟩`. Proximal maps, projections onto convex sets, resolvents of
monotone operators and the Douglas–Rachford operator are all firmly nonexpansive; the
proximal point method, Douglas–Rachford splitting and ADMM are fixed-point iterations of such
maps.

* `FNE.firmly_iff`: `T` is firmly nonexpansive iff
  `‖T x - T y‖² + ‖(x - T x) - (y - T y)‖² ≤ ‖x - y‖²`.
* `FNE.nonexpansive`: firmly nonexpansive maps are `1`-Lipschitz.
* `FNE.firmly_half` (**averaging**): if `R` is nonexpansive, then `(I + R)/2` is firmly
  nonexpansive. With `R = R_A R_B` a product of reflections this is the Douglas–Rachford
  operator.
* `FNE.fejer`: the iterates `x_{k+1} = T x_k` are Fejér monotone with respect to every fixed
  point `p`: `‖x_{k+1} - p‖² + ‖x_k - x_{k+1}‖² ≤ ‖x_k - p‖²`.
* `FNE.sum_residual_le`: `∑_{k < K} ‖x_k - T x_k‖² ≤ ‖x₀ - p‖²`.
* `FNE.residual_anti`: the residual `‖x_k - T x_k‖` is nonincreasing; hence
  `FNE.last_residual_le`: `K ‖x_{K-1} - T x_{K-1}‖² ≤ ‖x₀ - p‖²`, an `O(1/√K)` last-iterate rate.

## References

* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), §4 and §5.
* J. Eckstein, D. P. Bertsekas, *On the Douglas–Rachford splitting method and the proximal point
  algorithm for maximal monotone operators*, Math. Program. 55 (1992).
-/

open Finset

namespace FNE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Firm nonexpansiveness. -/
def Firmly (T : E → E) : Prop := ∀ x y, ‖T x - T y‖ ^ 2 ≤ inner ℝ (x - y) (T x - T y)

theorem firmly_iff (T : E → E) :
    Firmly T ↔ ∀ x y, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have e : ∀ x y, ‖(x - T x) - (y - T y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) (T x - T y) + ‖T x - T y‖ ^ 2 := by
    intro x y
    rw [show (x - T x) - (y - T y) = (x - y) - (T x - T y) by abel, @norm_sub_sq_real]
  constructor
  · intro h x y; rw [e]; linarith [h x y]
  · intro h x y; have := h x y; rw [e] at this; linarith

theorem nonexpansive {T : E → E} (hT : Firmly T) (x y : E) : ‖T x - T y‖ ≤ ‖x - y‖ := by
  have h := (firmly_iff T).1 hT x y
  have : ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg ‖(x - T x) - (y - T y)‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Averaging a nonexpansive map gives a firmly nonexpansive one.** -/
theorem firmly_half {R : E → E} (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) :
    Firmly (fun x => (1 / 2 : ℝ) • (x + R x)) := by
  rw [firmly_iff]
  intro x y
  have e1 : (1 / 2 : ℝ) • (x + R x) - (1 / 2 : ℝ) • (y + R y) =
      (1 / 2 : ℝ) • ((x - y) + (R x - R y)) := by
    rw [← smul_sub]; congr 1; abel
  have e2 : (x - (1 / 2 : ℝ) • (x + R x)) - (y - (1 / 2 : ℝ) • (y + R y)) =
      (1 / 2 : ℝ) • ((x - y) - (R x - R y)) := by module
  rw [e1, e2]
  have h2 : ‖R x - R y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR x y) 2
  generalize x - y = a at h2 ⊢
  generalize R x - R y = b at h2 ⊢
  rw [norm_smul, norm_smul, mul_pow, mul_pow, @norm_add_sq_real, @norm_sub_sq_real]
  norm_num
  nlinarith

/-- The fixed-point iterates. -/
def iter (T : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => T (iter T x₀ k)

variable {T : E → E} {p : E}

/-- **Fejér monotonicity.** -/
theorem fejer (hT : Firmly T) (hp : T p = p) (x : E) :
    ‖T x - p‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
  have h := (firmly_iff T).1 hT x p
  rw [hp, sub_self, sub_zero] at h
  exact h

/-- **Summable residuals.** -/
theorem sum_residual_le (hT : Firmly T) (hp : T p = p) (x₀ : E) (K : ℕ) :
    ∑ k ∈ range K, ‖iter T x₀ k - T (iter T x₀ k)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 := by
  have key : ∀ K, ∑ k ∈ range K, ‖iter T x₀ k - T (iter T x₀ k)‖ ^ 2 ≤
      ‖x₀ - p‖ ^ 2 - ‖iter T x₀ K - p‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ]
      have := fejer hT hp (iter T x₀ K)
      simp only [iter] at this ⊢
      linarith
  linarith [key K, sq_nonneg ‖iter T x₀ K - p‖]

/-- **The residual is nonincreasing.** -/
theorem residual_anti (hT : Firmly T) (x₀ : E) (k : ℕ) :
    ‖iter T x₀ (k + 1) - T (iter T x₀ (k + 1))‖ ≤ ‖iter T x₀ k - T (iter T x₀ k)‖ := by
  have := nonexpansive hT (iter T x₀ k) (iter T x₀ (k + 1))
  simp only [iter] at this ⊢
  exact this

theorem residual_anti' (hT : Firmly T) (x₀ : E) {j k : ℕ} (hjk : j ≤ k) :
    ‖iter T x₀ k - T (iter T x₀ k)‖ ≤ ‖iter T x₀ j - T (iter T x₀ j)‖ := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (residual_anti hT x₀ _).trans ih

/-- **Last-iterate rate.** -/
theorem last_residual_le (hT : Firmly T) (hp : T p = p) (x₀ : E) (K : ℕ) :
    (K + 1 : ℝ) * ‖iter T x₀ K - T (iter T x₀ K)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 := by
  have hsum := sum_residual_le hT hp x₀ (K + 1)
  have hle : ∑ _k ∈ range (K + 1), ‖iter T x₀ K - T (iter T x₀ K)‖ ^ 2 ≤
      ∑ k ∈ range (K + 1), ‖iter T x₀ k - T (iter T x₀ k)‖ ^ 2 :=
    sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _)
      (residual_anti' hT x₀ (Nat.lt_succ_iff.1 (mem_range.1 hk))) 2
  rw [sum_const, card_range, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

end FNE
