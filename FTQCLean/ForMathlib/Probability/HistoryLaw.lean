/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.StatDist
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Laws of sequences of outcomes that depend on the history

An experiment has a sequence of steps, and the step `k` is chosen by the outcomes `h : Fin k → O`
of the earlier steps. If `K k h` is the law of the outcome of step `k` after the history `h`, the
joint law of the first `N` outcomes is `∏ k < N, K k (x|_k) (x k)`. If for every step and every
history the law `K k h` is within `ε k` of a law `M k h` in statistical distance, the joint laws of
the first `N` outcomes are within `∑ k < N, ε k`.

## Main definitions

* `historyLaw K N`: the joint law of the first `N` outcomes.

## Main statements

* `isProbDist_historyLaw`: it is a probability distribution.
* `sum_historyLaw_snoc`: the law of the first `N` outcomes is the marginal of the law of the first
  `N + 1` outcomes.
* `statDist_historyLaw_le`: the errors of the steps add up.
-/

open Finset

variable {O : Type*}

/-- **The joint law of the first `N` outcomes**, where `K k h` is the law of the outcome of step `k`
after the history `h`. -/
noncomputable def historyLaw (K : ∀ k : ℕ, (Fin k → O) → O → ℝ) : ∀ N : ℕ, (Fin N → O) → ℝ
  | 0 => fun _ => 1
  | N + 1 => fun x => historyLaw K N (Fin.init x) * K N (Fin.init x) (x (Fin.last N))

/-- One more step multiplies by the law of the last outcome. -/
theorem historyLaw_snoc (K : ∀ k : ℕ, (Fin k → O) → O → ℝ) (N : ℕ) (h : Fin N → O) (o : O) :
    historyLaw K (N + 1) (Fin.snoc h o) = historyLaw K N h * K N h o := by
  simp [historyLaw, Fin.init_snoc, Fin.snoc_last]

/-- If the laws do not depend on the history, the joint law is the product. -/
theorem historyLaw_const (K : ℕ → O → ℝ) : ∀ (N : ℕ) (x : Fin N → O),
    historyLaw (fun k _ => K k) N x = ∏ k : Fin N, K k (x k)
  | 0, _ => by simp [historyLaw]
  | N + 1, x => by
    change historyLaw (fun k _ => K k) N (Fin.init x) * K N (x (Fin.last N)) = _
    rw [historyLaw_const K N, Fin.prod_univ_castSucc]
    rfl

variable [Fintype O]

theorem sum_snoc {M : Type*} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → O) → M) :
    ∑ x, f x = ∑ h : Fin N → O, ∑ o, f (Fin.snoc h o) := by
  rw [← Fintype.sum_prod_type',
    ← ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ : Fin (N + 1) => O)).sum_comp]
  rfl

/-- **The law of the first outcomes does not depend on the later steps.** -/
theorem sum_historyLaw_snoc {K : ∀ k : ℕ, (Fin k → O) → O → ℝ} (N : ℕ)
    (hK : ∀ h, IsProbDist (K N h)) (h : Fin N → O) :
    ∑ o, historyLaw K (N + 1) (Fin.snoc h o) = historyLaw K N h := by
  simp only [historyLaw_snoc, ← mul_sum, (hK h).sum_eq_one, mul_one]

/-- The joint law is a probability distribution. -/
theorem isProbDist_historyLaw {K : ∀ k : ℕ, (Fin k → O) → O → ℝ}
    (hK : ∀ k h, IsProbDist (K k h)) : ∀ N, IsProbDist (historyLaw K N)
  | 0 => ⟨fun _ => zero_le_one, by simp [historyLaw]⟩
  | N + 1 => by
    have ih := isProbDist_historyLaw hK N
    refine ⟨fun x => mul_nonneg (ih.nonneg _) ((hK _ _).nonneg _), ?_⟩
    simp only [sum_snoc, sum_historyLaw_snoc N (hK N)]
    exact ih.sum_eq_one

/-- **The errors of the steps add up.** If for every step `k` and every history the laws `K` and `M`
of the outcome are within `ε k`, the joint laws of the first `N` outcomes are within
`∑ k < N, ε k`. -/
theorem statDist_historyLaw_le {K M : ∀ k : ℕ, (Fin k → O) → O → ℝ}
    (hK : ∀ k h, IsProbDist (K k h)) (hM : ∀ k h, IsProbDist (M k h)) {ε : ℕ → ℝ}
    (hε : ∀ k h, statDist (K k h) (M k h) ≤ ε k) :
    ∀ N, statDist (historyLaw K N) (historyLaw M N) ≤ ∑ k ∈ range N, ε k
  | 0 => by
    have : historyLaw K 0 = historyLaw M 0 := rfl
    simp [this]
  | N + 1 => by
    have ih := statDist_historyLaw_le hK hM hε N
    have hM0 := isProbDist_historyLaw hM N
    have h1 : ∀ h : Fin N → O,
        ∑ o, |historyLaw K (N + 1) (Fin.snoc h o) - historyLaw M (N + 1) (Fin.snoc h o)| ≤
          |historyLaw K N h - historyLaw M N h| + historyLaw M N h * (2 * ε N) := by
      intro h
      calc ∑ o, |historyLaw K (N + 1) (Fin.snoc h o) - historyLaw M (N + 1) (Fin.snoc h o)|
          ≤ ∑ o, (|historyLaw K N h - historyLaw M N h| * K N h o +
              historyLaw M N h * |K N h o - M N h o|) := by
            refine sum_le_sum fun o _ => ?_
            rw [historyLaw_snoc, historyLaw_snoc,
              show historyLaw K N h * K N h o - historyLaw M N h * M N h o =
                (historyLaw K N h - historyLaw M N h) * K N h o +
                  historyLaw M N h * (K N h o - M N h o) by ring]
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ((hK N h).nonneg o), abs_of_nonneg (hM0.nonneg h)]
        _ = |historyLaw K N h - historyLaw M N h| +
              historyLaw M N h * ∑ o, |K N h o - M N h o| := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hK N h).sum_eq_one, mul_one]
        _ ≤ _ := by
            have h2 := hε N h
            rw [statDist] at h2
            have := hM0.nonneg h
            gcongr
            linarith
    have h2 := sum_le_sum fun h (_ : h ∈ univ) => h1 h
    rw [sum_add_distrib, ← sum_mul, hM0.sum_eq_one, one_mul,
      ← sum_snoc fun x => |historyLaw K (N + 1) x - historyLaw M (N + 1) x|] at h2
    rw [sum_range_succ]
    rw [statDist] at ih ⊢
    linarith
