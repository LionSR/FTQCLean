/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Clusters
import FTQCLean.ForMathlib.Combinatorics.Renewal.Exchange

/-!
# A renewal induction allowing exchanges

For a score z and its scores F after a first cycle, keep track of
both z and z minus the contribution S F of one reserved share. If
G denotes the scores after two cycles, expanding the second quantity
leaves three terms, the residual single-cycle weights, the exchange
with S S G, and one S times the shortened induction hypothesis.
No disjoint partition into pairs is needed.
-/

open Finset

namespace Renewal

variable {w n : ℕ} {t D : ℝ} {z : ℝ}

private theorem decomposition (w : ℕ) (t D : ℝ) (n : ℕ)
    (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    cycles w t n F - reserved w t D n F =
      (∑ r ∈ range (n + 1), ∑ i ∈ range (r - w), rest w t D r i * F r i) +
      ((∑ r ∈ range (n + 1), ∑ i ∈ range (r - w), exchange w t D r i * F r i) +
        reserved w t D n (fun k i => reserved w t D (n - k) (G k i))) +
      reserved w t D n (fun k i => F k i - reserved w t D (n - k) (G k i)) := by
  have he (X Y : ℕ → ℕ → ℝ) : reserved w t D n (fun k i => X k i - Y k i) =
      reserved w t D n X - reserved w t D n Y := by
    simp only [reserved, mul_sub, sum_sub_distrib]
  rw [he]
  have hr (r i) : rest w t D r i * F r i =
      t * count w t i * F r i - 2 * (reserve w t D r i * F r i) -
        exchange w t D r i * F r i := by unfold rest; ring
  simp only [hr, sum_sub_distrib, ← mul_sum, reserved, cycles]
  ring

/-- The two induction conclusions follow from the single-cycle,
reserved, and three-way comparisons on strictly shorter words. -/
theorem compensate (hw : 0 < w) (ht : 0 ≤ t)
    (F : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hz : z ≤ cycles w t n F)
    (hR : ∀ r ≤ n, ∑ i ∈ range (r - w), rest w t D r i * F r i ≤ 0)
    (hS : ∀ k ≤ n, ∀ i < k - w, reserve w t D k i ≠ 0 →
      F k i ≤ 0 ∧ F k i - reserved w t D (n - k) (G k i) ≤ 0)
    (h₀ : ∀ r ≤ n, ∀ k ≤ r, ∀ i < k - w, ∀ j < r - k - w,
      reserve w t D k i ≠ 0 → reserve w t D (r - k) j ≠ 0 → G k i (r - k) j ≤ 0)
    (h₃ : ∀ r ≤ n, ∀ k ≤ r, exchange w t D r k ≠ 0 →
      ∀ i < k - w, ∀ j < r - k - w, reserve w t D k i ≠ 0 →
      reserve w t D (r - k) j ≠ 0 → F r k + G k i (r - k) j + G (r - k) j k i ≤ 0) :
    z ≤ 0 ∧ z - reserved w t D n F ≤ 0 := by
  suffices hy : z - reserved w t D n F ≤ 0 by
    have hs : reserved w t D n F ≤ 0 :=
      reserved_nonpos ht fun k hk i hi hs => (hS k hk i hi hs).1
    exact ⟨(sub_nonpos.1 hy).trans hs, hy⟩
  refine le_trans (sub_le_sub hz le_rfl) ?_
  rw [decomposition w t D n F G, reserved_twice, ← sum_add_distrib]
  refine add_nonpos (add_nonpos (sum_nonpos fun r hr =>
    hR r (Nat.le_of_lt_succ (mem_range.1 hr))) ?_)
    (reserved_nonpos ht fun k hk i hi hs => (hS k hk i hi hs).2)
  refine sum_nonpos fun r hr => ?_
  have hr' := Nat.le_of_lt_succ (mem_range.1 hr)
  refine exchange_le hw ht (F r) (fun k i j => G k i (r - k) j) (h₀ r hr') ?_
  intro k hk he i hi j hj ha hb
  rw [Nat.sub_sub_self hk]
  exact h₃ r hr' k hk he i hi j hj ha hb

end Renewal
