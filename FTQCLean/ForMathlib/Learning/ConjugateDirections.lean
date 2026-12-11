/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The conjugate directions method

Let `A` be a symmetric positive semidefinite operator on a real inner product space and consider
the quadratic `f x = ½⟨A x, x⟩ - ⟨b, x⟩`, whose minimisers solve `A x = b`. Given directions
`d₀, d₁, …` that are `A`-conjugate (`⟨A dᵢ, dⱼ⟩ = 0` for `i ≠ j`), the conjugate directions
method performs exact line search along each in turn:
`x_{k+1} = x_k + α_k d_k`, `α_k = ⟨r_k, d_k⟩ / ⟨A d_k, d_k⟩`, `r_k = b - A x_k`.
The conjugate gradient method is the special case where the `d_k` are built from the residuals.

* `ConjDir.resid_orth` (**expanding subspace theorem**): `⟨r_k, d_j⟩ = 0` for all `j < k`.
* `ConjDir.min_subspace`: `x_k` minimises `f` over `x_k + span{d₀, …, d_{k-1}}`, which equals
  `x₀ + span{d₀, …, d_{k-1}}` (`ConjDir.iter_eq`).
* `ConjDir.finite_termination`: if `d₀, …, d_{n-1}` span (their orthogonal complement is zero),
  then `A x_n = b`: the method terminates in `n` steps.
* `ConjDir.quad_add`: `f (x + w) = f x - ⟨b - A x, w⟩ + ½⟨A w, w⟩`.

## References

* M. R. Hestenes, E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Res. Nat. Bur. Standards 49 (1952).
* J. Nocedal, S. J. Wright, *Numerical Optimization*, 2nd ed., Springer (2006), Theorems 5.1
  and 5.2.
-/

open Finset

namespace ConjDir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (A : E →ₗ[ℝ] E) (b : E) (d : ℕ → E)

/-- The quadratic objective. -/
noncomputable def f (x : E) : ℝ := inner ℝ (A x) x / 2 - inner ℝ b x

/-- The residual. -/
def resid (x : E) : E := b - A x

/-- The exact line-search step length. -/
noncomputable def α (x : E) (k : ℕ) : ℝ := inner ℝ (resid A b x) (d k) / inner ℝ (A (d k)) (d k)

/-- The iterates. -/
noncomputable def iter (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => iter x₀ k + α A b d (iter x₀ k) k • d k

variable {A b d}

theorem iter_eq (x₀ : E) (k : ℕ) :
    iter A b d x₀ k = x₀ + ∑ j ∈ range k, α A b d (iter A b d x₀ j) j • d j := by
  induction k with
  | zero => simp [iter]
  | succ k ih => rw [sum_range_succ, ← add_assoc, ← ih]; rfl

theorem resid_succ (x₀ : E) (k : ℕ) :
    resid A b (iter A b d x₀ (k + 1)) =
      resid A b (iter A b d x₀ k) - α A b d (iter A b d x₀ k) k • A (d k) := by
  simp only [resid, iter, map_add, map_smul]
  abel

/-- **Expanding subspace theorem.** -/
theorem resid_orth (hconj : ∀ i j, i ≠ j → inner ℝ (A (d i)) (d j) = 0)
    (hd : ∀ k, inner ℝ (A (d k)) (d k) ≠ 0) (x₀ : E) :
    ∀ k, ∀ j < k, inner ℝ (resid A b (iter A b d x₀ k)) (d j) = 0 := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    rw [resid_succ, inner_sub_left, real_inner_smul_left]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
    · rw [ih j hlt, hconj k j (Nat.ne_of_gt hlt), mul_zero, sub_zero]
    · unfold α
      rw [div_mul_cancel₀ _ (hd j), sub_self]

theorem quad_add (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (x w : E) :
    f A b (x + w) = f A b x - inner ℝ (resid A b x) w + inner ℝ (A w) w / 2 := by
  unfold f resid
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left]
  rw [hsymm w x, real_inner_comm (A x) w]
  ring

/-- **`x_k` minimises `f` over the expanding subspace.** -/
theorem min_subspace (hsymm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (hpos : ∀ x, 0 ≤ inner ℝ (A x) x)
    (hconj : ∀ i j, i ≠ j → inner ℝ (A (d i)) (d j) = 0)
    (hd : ∀ k, inner ℝ (A (d k)) (d k) ≠ 0) (x₀ : E) (k : ℕ) (c : ℕ → ℝ) :
    f A b (iter A b d x₀ k) ≤ f A b (iter A b d x₀ k + ∑ j ∈ range k, c j • d j) := by
  rw [quad_add hsymm, inner_sum]
  have h0 : ∑ j ∈ range k, inner ℝ (resid A b (iter A b d x₀ k)) (c j • d j) = 0 :=
    sum_eq_zero fun j hj => by
      rw [real_inner_smul_right, resid_orth hconj hd x₀ k j (mem_range.1 hj), mul_zero]
  rw [h0]
  have := hpos (∑ j ∈ range k, c j • d j)
  linarith

/-- **Finite termination.** -/
theorem finite_termination (hconj : ∀ i j, i ≠ j → inner ℝ (A (d i)) (d j) = 0)
    (hd : ∀ k, inner ℝ (A (d k)) (d k) ≠ 0) {n : ℕ}
    (hspan : ∀ v : E, (∀ j < n, inner ℝ v (d j) = 0) → v = 0) (x₀ : E) :
    A (iter A b d x₀ n) = b := by
  have := hspan _ (resid_orth (b := b) hconj hd x₀ n)
  unfold resid at this
  exact (sub_eq_zero.1 this).symm

end ConjDir
