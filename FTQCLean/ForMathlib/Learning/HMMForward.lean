/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The forward algorithm for hidden Markov models

A hidden Markov model has initial weights `π(s)`, transition weights `T(s, s')` and emission
weights `bₜ(s)` (the likelihood of the `t`-th observation in state `s`). A hidden path
`s₀, …, sₙ` has weight
`w(s) = π(s₀) b₀(s₀) ∏_{t<n} T(sₜ, sₜ₊₁) bₜ₊₁(sₜ₊₁)`, and the likelihood of the observations
is the sum of `w` over all `|S|^{n+1}` paths.

The **forward algorithm** computes it with `O(n |S|²)` operations through
`α₀(s) = π(s) b₀(s)` and `αₜ₊₁(s) = (∑_{s'} αₜ(s') T(s', s)) bₜ₊₁(s)`.

* `HMMForward.alpha_eq`: `αₙ(s)` is the total weight of the paths ending in `s`.
* `HMMForward.likelihood_eq`: the likelihood is `∑ₛ αₙ(s)`.

Everything is stated over an arbitrary commutative semiring: over `(ℝ, +, ×)` this is the
forward algorithm, while over the tropical (max-plus) semiring the same recursion is the Viterbi
algorithm, and over the Boolean semiring it decides whether the observations are possible.

## References

* L. E. Baum, J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes*, Bull. AMS 73 (1967), 360–363.
* L. R. Rabiner, *A tutorial on hidden Markov models and selected applications in speech
  recognition*, Proc. IEEE 77 (1989), 257–286.
-/

open Finset

namespace HMMForward

variable {R S : Type*} [CommSemiring R] [Fintype S]
variable (init : S → R) (T : S → S → R) (b : ℕ → S → R)

/-- The weight of a hidden path `s₀, …, sₙ`. -/
def weight (n : ℕ) (p : Fin (n + 1) → S) : R :=
  init (p 0) * b 0 (p 0) * ∏ t : Fin n, (T (p t.castSucc) (p t.succ) * b (t + 1) (p t.succ))

/-- The forward variables. -/
def alpha : ℕ → S → R
  | 0, s => init s * b 0 s
  | n + 1, s => (∑ s', alpha n s' * T s' s) * b (n + 1) s

omit [Fintype S] in
theorem weight_snoc (n : ℕ) (q : Fin (n + 1) → S) (a : S) :
    weight init T b (n + 1) (Fin.snoc q a) =
      weight init T b n q * (T (q (Fin.last n)) a * b (n + 1) a) := by
  simp only [weight, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  have h0 : (Fin.snoc q a : Fin (n + 2) → S) 0 = q 0 := by
    simp
  have hc : ∀ t : Fin n, (Fin.snoc q a : Fin (n + 2) → S) t.castSucc.castSucc = q t.castSucc :=
    fun t => by simp
  have hs : ∀ t : Fin n, (Fin.snoc q a : Fin (n + 2) → S) t.castSucc.succ = q t.succ := by
    intro t
    rw [show t.castSucc.succ = t.succ.castSucc from Fin.ext (by simp)]
    exact Fin.snoc_castSucc (α := fun _ => S) a q t.succ
  have hl : (Fin.snoc q a : Fin (n + 2) → S) (Fin.last n).castSucc = q (Fin.last n) :=
    by simp
  have hl' : (Fin.snoc q a : Fin (n + 2) → S) (Fin.last n).succ = a := by
    rw [Fin.succ_last]; simp
  simp only [h0, hc, hs, hl, hl']
  ring

/-- **The forward variables are path sums.** -/
theorem alpha_eq [DecidableEq S] (n : ℕ) (s : S) :
    alpha init T b n s =
      ∑ p : Fin (n + 1) → S, if p (Fin.last n) = s then weight init T b n p else 0 := by
  induction n generalizing s with
  | zero =>
    rw [alpha, Fintype.sum_eq_single (fun _ => s)]
    · simp [weight]
    · intro p hp
      have : p 0 ≠ s := by
        intro h; apply hp; funext i; rw [Fin.fin_one_eq_zero i, h]
      simp [this]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.snoc_last, weight_snoc]
    rw [Fintype.sum_eq_single s (fun a ha => by simp [ha]), alpha]
    simp only [↓reduceIte]
    simp only [ih, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single (q (Fin.last n)) (fun a ha => by simp [Ne.symm ha])]
    simp only [↓reduceIte]
    ring

/-- **The forward algorithm computes the likelihood.** -/
theorem likelihood_eq (n : ℕ) :
    ∑ p : Fin (n + 1) → S, weight init T b n p = ∑ s, alpha init T b n s := by
  classical
  simp only [alpha_eq, Finset.sum_comm (γ := S)]
  exact sum_congr rfl fun p _ => by simp

end HMMForward
