/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoreauDecomposition

/-!
# Alternating projections onto two sets

Given projection maps `P_A`, `P_B` onto sets `A`, `B` with a common point `p ∈ A ∩ B`, the
method of alternating projections iterates `x_{k+1} = P_B (P_A x_k)`.

* `AltProj.fejer_proj`: for a projection `P` onto `C` and `p ∈ C`,
  `‖P x - p‖² + ‖x - P x‖² ≤ ‖x - p‖²`.
* `AltProj.step`: one round decreases `‖x - p‖²` by at least the two squared step lengths
  `‖x - P_A x‖² + ‖P_A x - P_B P_A x‖²`.
* `AltProj.sum_steps_le`: the squared step lengths are summable, with total at most
  `‖x₀ - p‖²`, so the distances `‖x_k - P_A x_k‖` from the iterates (which lie in `B`) to `A`
  tend to zero.
* `AltProj.exists_close`: for every `K`, some iterate `k < K` is within
  `‖x₀ - p‖ / √K` (in squared form) of its projection onto `A`.
* `AltProj.dist_anti`: the distance to every common point is nonincreasing.

## References

* L. M. Bregman, *The method of successive projection for finding a common point of convex
  sets*, Soviet Math. Dokl. 6 (1965).
* L. G. Gubin, B. T. Polyak, E. V. Raik, *The method of projections for finding the common
  point of convex sets*, USSR Comput. Math. Math. Phys. 7 (1967).
-/

open Finset

namespace AltProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Proj

theorem fejer_proj {C : Set E} {P : E → E} (hP : ∀ x, IsProj C x (P x)) {p : E} (hp : p ∈ C)
    (x : E) : ‖P x - p‖ ^ 2 + ‖x - P x‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
  FNE.fejer (firmly hP) (unique (hP p) ⟨hp, fun k _ => by simp⟩) x

variable {A B : Set E} {PA PB : E → E} {p : E}

/-- The alternating projection iterates. -/
def iter (PA PB : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => PB (PA (iter PA PB x₀ k))

/-- **One round.** -/
theorem step (hA : ∀ x, IsProj A x (PA x)) (hB : ∀ x, IsProj B x (PB x)) (hpA : p ∈ A)
    (hpB : p ∈ B) (x : E) :
    ‖PB (PA x) - p‖ ^ 2 + (‖x - PA x‖ ^ 2 + ‖PA x - PB (PA x)‖ ^ 2) ≤ ‖x - p‖ ^ 2 := by
  have h1 := fejer_proj hA hpA x
  have h2 := fejer_proj hB hpB (PA x)
  linarith

theorem dist_anti (hA : ∀ x, IsProj A x (PA x)) (hB : ∀ x, IsProj B x (PB x)) (hpA : p ∈ A)
    (hpB : p ∈ B) (x₀ : E) (k : ℕ) :
    ‖iter PA PB x₀ (k + 1) - p‖ ≤ ‖iter PA PB x₀ k - p‖ := by
  have h := step hA hB hpA hpB (iter PA PB x₀ k)
  have : ‖iter PA PB x₀ (k + 1) - p‖ ^ 2 ≤ ‖iter PA PB x₀ k - p‖ ^ 2 := by
    simp only [iter]
    nlinarith [sq_nonneg ‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖,
      sq_nonneg ‖PA (iter PA PB x₀ k) - PB (PA (iter PA PB x₀ k))‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Summable step lengths.** -/
theorem sum_steps_le (hA : ∀ x, IsProj A x (PA x)) (hB : ∀ x, IsProj B x (PB x))
    (hpA : p ∈ A) (hpB : p ∈ B) (x₀ : E) (K : ℕ) :
    ∑ k ∈ range K, (‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖ ^ 2 +
      ‖PA (iter PA PB x₀ k) - iter PA PB x₀ (k + 1)‖ ^ 2) ≤ ‖x₀ - p‖ ^ 2 := by
  have key : ∀ K, ∑ k ∈ range K, (‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖ ^ 2 +
      ‖PA (iter PA PB x₀ k) - iter PA PB x₀ (k + 1)‖ ^ 2) ≤
      ‖x₀ - p‖ ^ 2 - ‖iter PA PB x₀ K - p‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ]
      have : ‖iter PA PB x₀ (K + 1) - p‖ ^ 2 + (‖iter PA PB x₀ K - PA (iter PA PB x₀ K)‖ ^ 2 +
          ‖PA (iter PA PB x₀ K) - iter PA PB x₀ (K + 1)‖ ^ 2) ≤ ‖iter PA PB x₀ K - p‖ ^ 2 :=
        step hA hB hpA hpB (iter PA PB x₀ K)
      linarith
  linarith [key K, sq_nonneg ‖iter PA PB x₀ K - p‖]

/-- **Some early iterate is close to `A`.** -/
theorem exists_close (hA : ∀ x, IsProj A x (PA x)) (hB : ∀ x, IsProj B x (PB x))
    (hpA : p ∈ A) (hpB : p ∈ B) (x₀ : E) {K : ℕ} (hK : 0 < K) :
    ∃ k < K, (K : ℝ) * ‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 := by
  by_contra hc
  push Not at hc
  have hlt : ∑ _k ∈ range K, ‖x₀ - p‖ ^ 2 <
      ∑ k ∈ range K, (K : ℝ) * ‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖ ^ 2 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hK.ne') fun k hk => hc k (mem_range.1 hk)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hlt
  have hs := sum_steps_le hA hB hpA hpB x₀ K
  have hs' : ∑ k ∈ range K, ‖iter PA PB x₀ k - PA (iter PA PB x₀ k)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 :=
    (sum_le_sum fun k _ => le_add_of_nonneg_right (sq_nonneg _)).trans hs
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  nlinarith

end AltProj
