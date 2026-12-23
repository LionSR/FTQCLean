/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.DepthSeparation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Shallow ReLU networks are piecewise-linear interpolants

With breakpoints `b 0 < b 1 < ⋯` and slopes `s 0, s 1, …`, the width-`m` one-hidden-layer ReLU
network

  `net y₀ b s m x = y₀ + s₀ (x - b₀) + ∑_{j < m} (s_{j+1} - s_j) relu (x - b_{j+1})`

is the continuous piecewise-linear function with slope `s k` on `[b k, b (k+1)]`:

* `ReLUInterpolation.net_eq`: for `b k ≤ x ≤ b (k+1)`,
  `net x = y₀ + ∑_{j < k} s_j (b_{j+1} - b_j) + s_k (x - b_k)`.
* `ReLUInterpolation.interpolate` (**memorization**): any `m + 2` data points
  `(b k, y k)` with distinct abscissae are fitted exactly by a ReLU network of width `m`.

Together with `DepthSeparation.alternations_le` (a width-`m` network alternates at most
`2m + 1` times), this pins the oscillation capacity of width-`m` shallow networks to within a
factor of two.

## References

* R. Arora, A. Basu, P. Mianjy, A. Mukherjee, *Understanding deep neural networks with
  rectified linear units*, ICLR 2018.
* C. Zhang, S. Bengio, M. Hardt, B. Recht, O. Vinyals, *Understanding deep learning requires
  rethinking generalization*, ICLR 2017 (finite-sample expressivity).
-/

open Finset DepthSeparation

namespace ReLUInterpolation

/-- The shallow ReLU network with breakpoints `b` and slopes `s`. -/
noncomputable def net (y₀ : ℝ) (b s : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  y₀ + s 0 * (x - b 0) + ∑ j ∈ range m, (s (j + 1) - s j) * relu (x - b (j + 1))

/-- The telescoping identity behind the piecewise-linear form. -/
theorem telescope (y₀ : ℝ) (b s : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    y₀ + s 0 * (x - b 0) + ∑ j ∈ range k, (s (j + 1) - s j) * (x - b (j + 1)) =
      y₀ + ∑ j ∈ range k, s j * (b (j + 1) - b j) + s k * (x - b k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ih, sum_range_succ]
    ring

/-- **The network is piecewise linear** with slope `s k` on `[b k, b (k+1)]`. -/
theorem net_eq (y₀ : ℝ) {b : ℕ → ℝ} (hb : Monotone b) (s : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m)
    {x : ℝ} (hx0 : b k ≤ x) (hx1 : k < m → x ≤ b (k + 1)) :
    net y₀ b s m x = y₀ + ∑ j ∈ range k, s j * (b (j + 1) - b j) + s k * (x - b k) := by
  rw [← telescope, net, ← sum_range_add_sum_Ico _ hk]
  have h1 : ∀ j ∈ range k, (s (j + 1) - s j) * relu (x - b (j + 1)) =
      (s (j + 1) - s j) * (x - b (j + 1)) := fun j hj => by
    have : b (j + 1) ≤ x := (hb (Nat.succ_le_of_lt (mem_range.1 hj))).trans hx0
    rw [relu, max_eq_left (by linarith)]
  have h2 : ∀ j ∈ Ico k m, (s (j + 1) - s j) * relu (x - b (j + 1)) = 0 := fun j hj => by
    rw [mem_Ico] at hj
    have : x ≤ b (j + 1) := (hx1 (by omega)).trans (hb (by omega))
    rw [relu, max_eq_right (by linarith), mul_zero]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const_zero, add_zero]

/-- **Memorization**: `m + 2` points with increasing abscissae are interpolated exactly by a
shallow ReLU network of width `m`. -/
theorem interpolate {b : ℕ → ℝ} (hb : StrictMono b) (y : ℕ → ℝ) (m : ℕ) :
    ∀ k ≤ m + 1, net (y 0) b (fun j => (y (j + 1) - y j) / (b (j + 1) - b j)) m (b k) = y k := by
  set s : ℕ → ℝ := fun j => (y (j + 1) - y j) / (b (j + 1) - b j)
  have hs : ∀ j, s j * (b (j + 1) - b j) = y (j + 1) - y j := fun j => by
    simp only [s]
    exact div_mul_cancel₀ _ (sub_pos.2 (hb (Nat.lt_succ_self j))).ne'
  have htel : ∀ k, y 0 + ∑ j ∈ range k, s j * (b (j + 1) - b j) = y k := fun k => by
    simp only [hs]
    rw [sum_range_sub]
    ring
  intro k hk
  rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
  · rw [net_eq (y 0) hb.monotone s (by omega) le_rfl fun _ => hb.monotone (Nat.le_succ k),
      sub_self, mul_zero, add_zero, htel]
  · have hkm : k = m + 1 := by omega
    subst hkm
    rw [net_eq (y 0) hb.monotone s le_rfl (hb.monotone (Nat.le_succ m)) fun h => absurd h
      (lt_irrefl m), hs, htel]
    ring

end ReLUInterpolation
