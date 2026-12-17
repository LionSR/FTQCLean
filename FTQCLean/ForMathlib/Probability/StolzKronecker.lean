/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Stolz–Cesàro theorem and Kronecker's lemma

* `stolz_cesaro` (**Stolz–Cesàro, `∞/∞` case**): if `b` is strictly increasing and unbounded
  and `(a (n+1) - a n) / (b (n+1) - b n) → L`, then `a n / b n → L`;
* `sum_mul_sub_eq` (**Abel summation**):
  `∑_{k<n} b k (s (k+1) - s k) = b n s n - b 0 s 0 - ∑_{k<n} (b (k+1) - b k) s (k+1)`;
* `kronecker` (**Kronecker's lemma**): if `b` is positive, strictly increasing and unbounded,
  and `∑ x k / b k` converges, then `(1 / b n) ∑_{k<n} x k → 0`.

Kronecker's lemma turns convergence of a random series into a law of large numbers: with
`b n = n` and independent centred `X k` of bounded variance, `∑ X k / k` converges a.s.
(Kolmogorov's two-series theorem), hence `(1/n) ∑_{k<n} X k → 0` a.s.

## References

* O. Stolz, *Vorlesungen über allgemeine Arithmetik* (1885).
* A. N. Shiryaev, *Probability*, Ch. IV §3, Lemma 2.
-/

open Filter Topology Finset

namespace StolzKronecker

/-- **The Stolz–Cesàro theorem**. -/
theorem stolz_cesaro {a b : ℕ → ℝ} (hb : StrictMono b) (hbt : Tendsto b atTop atTop) {L : ℝ}
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 h (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (tendsto_atTop.1 hbt 1)
  set N := max N₁ N₂
  have hbN : 1 ≤ b N := hN₂ N (le_max_right _ _)
  have tele : ∀ n, N ≤ n → |a n - a N - L * (b n - b N)| ≤ ε / 2 * (b n - b N) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hd : 0 < b (n + 1) - b n := sub_pos.mpr (hb (Nat.lt_succ_self n))
      have hq := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq] at hq
      have h1 : |(a (n + 1) - a n) - L * (b (n + 1) - b n)| ≤ ε / 2 * (b (n + 1) - b n) := by
        have e : (a (n + 1) - a n) - L * (b (n + 1) - b n) =
            ((a (n + 1) - a n) / (b (n + 1) - b n) - L) * (b (n + 1) - b n) := by
          field_simp
        rw [e, abs_mul, abs_of_pos hd]
        exact mul_le_mul_of_nonneg_right hq.le hd.le
      calc |a (n + 1) - a N - L * (b (n + 1) - b N)|
          = |(a n - a N - L * (b n - b N)) + ((a (n + 1) - a n) - L * (b (n + 1) - b n))| := by
            ring_nf
        _ ≤ |a n - a N - L * (b n - b N)| + |(a (n + 1) - a n) - L * (b (n + 1) - b n)| :=
            abs_add_le _ _
        _ ≤ ε / 2 * (b n - b N) + ε / 2 * (b (n + 1) - b n) := add_le_add ih h1
        _ = _ := by ring
  set C := |a N - L * b N|
  obtain ⟨M, hM⟩ := eventually_atTop.1 (tendsto_atTop.1 hbt (2 * C / ε + 1))
  refine ⟨max N M, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbn : 2 * C / ε + 1 ≤ b n := hM n (le_trans (le_max_right _ _) hn)
  have hbNn : b N ≤ b n := hb.monotone hnN
  have hbpos : 0 < b n := by linarith
  have hC : C / b n < ε / 2 := by
    rw [div_lt_iff₀ hbpos]
    have : 2 * C / ε < b n := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  rw [Real.dist_eq]
  have e : a n / b n - L = ((a N - L * b N) + (a n - a N - L * (b n - b N))) / b n := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hbpos]
  calc |(a N - L * b N) + (a n - a N - L * (b n - b N))| / b n
      ≤ (C + ε / 2 * (b n - b N)) / b n :=
        div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl (tele n hnN)))
          hbpos.le
    _ = C / b n + ε / 2 * ((b n - b N) / b n) := by ring
    _ ≤ C / b n + ε / 2 * 1 := by
        gcongr
        rw [div_le_one hbpos]; linarith
    _ < ε := by linarith

/-- **Abel summation**. -/
theorem sum_mul_sub_eq (b s : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, b k * (s (k + 1) - s k) =
      b n * s n - b 0 * s 0 - ∑ k ∈ range n, (b (k + 1) - b k) * s (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- **Kronecker's lemma**. -/
theorem kronecker {x b : ℕ → ℝ} (hb0 : ∀ n, 0 < b n) (hb : StrictMono b)
    (hbt : Tendsto b atTop atTop) {S : ℝ}
    (hS : Tendsto (fun n => ∑ k ∈ range n, x k / b k) atTop (𝓝 S)) :
    Tendsto (fun n => (∑ k ∈ range n, x k) / b n) atTop (𝓝 0) := by
  set s : ℕ → ℝ := fun n => ∑ k ∈ range n, x k / b k
  have hx : ∀ n, ∑ k ∈ range n, x k =
      b n * s n - ∑ k ∈ range n, (b (k + 1) - b k) * s (k + 1) := by
    intro n
    have := sum_mul_sub_eq b s n
    simp only [s, sum_range_succ_sub_sum, sum_range_zero, mul_zero, sub_zero] at this
    rw [← this]
    exact sum_congr rfl fun k _ => by field_simp [(hb0 k).ne']
  have hA : Tendsto (fun n => (∑ k ∈ range n, (b (k + 1) - b k) * s (k + 1)) / b n) atTop
      (𝓝 S) := by
    refine stolz_cesaro hb hbt ?_
    have : (fun n => (∑ k ∈ range (n + 1), (b (k + 1) - b k) * s (k + 1) -
        ∑ k ∈ range n, (b (k + 1) - b k) * s (k + 1)) / (b (n + 1) - b n)) =
        fun n => s (n + 1) := by
      funext n
      rw [sum_range_succ, add_sub_cancel_left, mul_div_cancel_left₀ _
        (sub_pos.mpr (hb (Nat.lt_succ_self n))).ne']
    rw [this]
    exact hS.comp (tendsto_add_atTop_nat 1)
  have e : (fun n => (∑ k ∈ range n, x k) / b n) =
      fun n => s n - (∑ k ∈ range n, (b (k + 1) - b k) * s (k + 1)) / b n := by
    funext n
    rw [hx n, sub_div, mul_div_cancel_left₀ _ (hb0 n).ne']
  rw [e, show (0 : ℝ) = S - S by ring]
  exact hS.sub hA

end StolzKronecker
