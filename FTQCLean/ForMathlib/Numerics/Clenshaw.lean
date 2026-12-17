/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Clenshaw's algorithm

Let `φ₀, φ₁, …` satisfy a three-term recurrence `φ_{k+2} = α φ_{k+1} + β φ_k` in a commutative
ring. To evaluate `∑_{k ≤ N} c_k φ_k`, Clenshaw's algorithm runs the recurrence backwards on the
coefficients:
`b_k = c_k + α b_{k+1} + β b_{k+2}`, `b_{N+1} = b_{N+2} = 0`, and returns
`φ₀ b₀ + (φ₁ - α φ₀) b₁`.

* `sum_eq_boundary`: summation by parts, for any sequence `b`;
* `clenshaw_sum`: correctness of the backward recurrence;
* `clenshaw_correct`: the list-based implementation `run` computes `∑ c_k φ_k`;
* `clenshaw_chebyshev`: for Chebyshev polynomials (`α = 2x`, `β = -1`, `φ₀ = 1`, `φ₁ = x`) the
  sum `∑ c_k T_k(x)` equals `b₀ - x b₁`.

Clenshaw's algorithm uses `O(N)` operations and never forms the `φ_k` themselves; it is the
standard way to evaluate Chebyshev expansions, e.g. those produced by
`ChebyshevInterpolation`.

## References

* C. W. Clenshaw, *A note on the summation of Chebyshev series*, Math. Tables Aids Comput. 9
  (1955).
-/

open Finset

namespace Clenshaw

variable {R : Type*} [CommRing R]

/-- **Summation by parts** against a three-term recurrence. -/
theorem sum_eq_boundary (φ b : ℕ → R) (α β : R)
    (hφ : ∀ k, φ (k + 2) = α * φ (k + 1) + β * φ k) (M : ℕ) :
    ∑ k ∈ range (M + 1), (b k - α * b (k + 1) - β * b (k + 2)) * φ k =
      φ 0 * b 0 + (φ 1 - α * φ 0) * b 1 - φ (M + 1) * b (M + 1) - β * φ M * b (M + 2) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [sum_range_succ, ih, hφ M]
    ring

/-- **Correctness of Clenshaw's recurrence.** -/
theorem clenshaw_sum (φ b c : ℕ → R) (α β : R) (hφ : ∀ k, φ (k + 2) = α * φ (k + 1) + β * φ k)
    (N : ℕ) (hb : ∀ k ≤ N, b k = c k + α * b (k + 1) + β * b (k + 2)) (hN1 : b (N + 1) = 0)
    (hN2 : b (N + 2) = 0) :
    ∑ k ∈ range (N + 1), c k * φ k = φ 0 * b 0 + (φ 1 - α * φ 0) * b 1 := by
  have h := sum_eq_boundary φ b α β hφ N
  rw [hN1, hN2, mul_zero, mul_zero, sub_zero, sub_zero] at h
  rw [← h]
  refine sum_congr rfl fun k hk => ?_
  rw [hb k (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  ring

/-- One backward step on the state `(b_{k+1}, b_{k+2})`. -/
def stepB (α β : R) (c : R) (s : R × R) : R × R := (c + α * s.1 + β * s.2, s.1)

/-- Clenshaw's algorithm on the coefficient list `[c₀, c₁, …, c_N]`: returns `(b₀, b₁)`. -/
def run (α β : R) (cs : List R) : R × R := cs.foldr (stepB α β) (0, 0)

/-- The coefficients of a list, extended by zero. -/
def coeff (cs : List R) (k : ℕ) : R := cs.getD k 0

/-- The full backward sequence produced by the algorithm. -/
def bseq (α β : R) (cs : List R) (k : ℕ) : R := (run α β (cs.drop k)).1

lemma run_cons (α β : R) (c : R) (cs : List R) :
    run α β (c :: cs) = (c + α * (run α β cs).1 + β * (run α β cs).2, (run α β cs).1) := rfl

lemma run_snd (α β : R) (cs : List R) (k : ℕ) :
    (run α β (cs.drop k)).2 = bseq α β cs (k + 1) := by
  induction cs generalizing k with
  | nil => simp [run, bseq]
  | cons c cs ih =>
    cases k with
    | zero => simp [bseq, run_cons]
    | succ k =>
      simp only [List.drop_succ_cons, bseq]
      exact ih k

lemma bseq_eq (α β : R) (cs : List R) (k : ℕ) (hk : k < cs.length) :
    bseq α β cs k = coeff cs k + α * bseq α β cs (k + 1) + β * bseq α β cs (k + 2) := by
  have hd : cs.drop k = cs[k] :: cs.drop (k + 1) := List.drop_eq_getElem_cons hk
  have h1 : bseq α β cs k = cs[k] + α * (run α β (cs.drop (k + 1))).1 +
      β * (run α β (cs.drop (k + 1))).2 := by
    simp only [bseq, hd, run_cons]
  rw [h1, run_snd]
  simp only [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
    bseq]

lemma bseq_of_le (α β : R) (cs : List R) (k : ℕ) (hk : cs.length ≤ k) : bseq α β cs k = 0 := by
  simp [bseq, List.drop_eq_nil_of_le hk, run]

/-- **Clenshaw's algorithm is correct**: for `cs = [c₀, …, c_N]`, with `(b₀, b₁) = run α β cs`,
`∑ c_k φ_k = φ₀ b₀ + (φ₁ - α φ₀) b₁`. -/
theorem clenshaw_correct (φ : ℕ → R) (α β : R) (hφ : ∀ k, φ (k + 2) = α * φ (k + 1) + β * φ k)
    (cs : List R) :
    ∑ k ∈ range cs.length, coeff cs k * φ k =
      φ 0 * (run α β cs).1 + (φ 1 - α * φ 0) * (run α β cs).2 := by
  rcases Nat.eq_zero_or_pos cs.length with h0 | hpos
  · rw [List.length_eq_zero_iff.1 h0]; simp [run]
  · obtain ⟨N, hN⟩ : ∃ N, cs.length = N + 1 := ⟨cs.length - 1, by omega⟩
    have h := clenshaw_sum φ (bseq α β cs) (coeff cs) α β hφ N
      (fun k hk => bseq_eq α β cs k (by omega)) (bseq_of_le α β cs _ (by omega))
      (bseq_of_le α β cs _ (by omega))
    rw [hN, h]
    have e0 : bseq α β cs 0 = (run α β cs).1 := by simp [bseq]
    have e1 : bseq α β cs 1 = (run α β cs).2 := by
      rw [← run_snd α β cs 0]; simp
    rw [e0, e1]

/-- **Clenshaw for Chebyshev series**: `∑ c_k T_k(x) = b₀ - x b₁` with `α = 2x`, `β = -1`. -/
theorem clenshaw_chebyshev (x : R) (cs : List R) :
    ∑ k ∈ range cs.length, coeff cs k * (Polynomial.Chebyshev.T R k).eval x =
      (run (2 * x) (-1) cs).1 - x * (run (2 * x) (-1) cs).2 := by
  have hφ : ∀ k : ℕ, (Polynomial.Chebyshev.T R ((k + 2 : ℕ) : ℤ)).eval x =
      2 * x * (Polynomial.Chebyshev.T R ((k + 1 : ℕ) : ℤ)).eval x +
        -1 * (Polynomial.Chebyshev.T R (k : ℤ)).eval x := fun k => by
    push_cast
    rw [Polynomial.Chebyshev.T_add_two]
    simp; ring
  rw [clenshaw_correct (fun k => (Polynomial.Chebyshev.T R (k : ℤ)).eval x) (2 * x) (-1) hφ cs]
  simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
  ring

end Clenshaw
