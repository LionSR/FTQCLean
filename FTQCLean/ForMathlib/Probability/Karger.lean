/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Karger's randomized min-cut algorithm: the counting core

Karger's algorithm contracts uniformly random edges of a multigraph until two vertices remain.
Fix a minimum cut `C` of size `c`. Contracting never decreases the minimum cut, so while `j`
vertices remain every vertex has degree `≥ c`, the multigraph has `≥ j c / 2` edges, and the
next contracted edge lies in `C` with probability `≤ 2 / j` (`Karger.step_bound`). Hence `C`
survives all `n - 2` contractions with probability at least
`∏_{j=3}^{n} (1 - 2 / j) = 2 / (n (n - 1))` (`Karger.prod_Icc`, `Karger.survive_ge`).

Consequences:

* `Karger.card_le`: disjoint events of probability `≥ q > 0` number at most `1 / q`; in
  particular a graph on `n` vertices has at most `n (n - 1) / 2` minimum cuts
  (`Karger.card_minCuts_le`);
* `Karger.amplify`: `t` independent repetitions with `p t ≥ log n` all fail with probability
  `≤ 1 / n`.

## References

* D. R. Karger, *Global min-cuts in RNC, and other ramifications of a simple min-cut
  algorithm*, SODA 1993.
-/

open Finset Real

namespace Karger

/-- **One contraction step.** If the `j` remaining vertices all have degree `≥ c` (degree sum
`2 m`), a uniformly random edge lies in a fixed cut of size `c` with probability `≤ 2 / j`. -/
theorem step_bound {j c m : ℕ} (deg : Fin j → ℕ) (hsum : ∑ v, deg v = 2 * m)
    (hdeg : ∀ v, c ≤ deg v) (hj : 0 < j) (hm : 0 < m) : (c : ℝ) / m ≤ 2 / j := by
  have h : j * c ≤ 2 * m := by
    calc j * c = ∑ _v : Fin j, c := by simp
      _ ≤ ∑ v, deg v := sum_le_sum fun v _ => hdeg v
      _ = 2 * m := hsum
  rw [div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hj)]
  have : (j : ℝ) * c ≤ 2 * m := by exact_mod_cast h
  linarith

/-- The survival product telescopes: `∏_{j=3}^{n} (1 - 2 / j) = 2 / (n (n - 1))`. -/
theorem prod_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∏ j ∈ Icc 3 n, (1 - 2 / (j : ℝ)) = 2 / (n * (n - 1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ n + 1), ih]
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (1 : ℝ) - 2 / ((n : ℝ) + 1) = ((n : ℝ) - 1) / ((n : ℝ) + 1) by
      field_simp; ring]
    rw [div_mul_div_comm, add_sub_cancel_right, div_eq_div_iff (by positivity)
      (mul_ne_zero h3 h1)]
    ring

/-- **Karger's bound.** If the `j`-th survival probability (for `j` remaining vertices) is
`≥ 1 - 2 / j`, a fixed minimum cut survives with probability `≥ 2 / (n (n - 1))`. -/
theorem survive_ge {n : ℕ} (hn : 2 ≤ n) (q : ℕ → ℝ) (hq : ∀ j ∈ Icc 3 n, 1 - 2 / (j : ℝ) ≤ q j) :
    2 / (n * (n - 1) : ℝ) ≤ ∏ j ∈ Icc 3 n, q j := by
  rw [← prod_Icc hn]
  refine prod_le_prod₀ (fun j hj => ?_) hq
  have : (3 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  rw [sub_nonneg, div_le_one (by linarith)]
  linarith

/-- Pairwise disjoint events of probability `≥ q` each number at most `1 / q`. -/
theorem card_le {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (S : Finset ι) (A : ι → Finset Ω)
    (hdisj : (S : Set ι).PairwiseDisjoint A) {q : ℝ} (hA : ∀ i ∈ S, q ≤ ∑ ω ∈ A i, w ω) :
    S.card * q ≤ 1 := by
  classical
  calc S.card * q = ∑ _i ∈ S, q := by simp
    _ ≤ ∑ i ∈ S, ∑ ω ∈ A i, w ω := sum_le_sum hA
    _ = ∑ ω ∈ S.biUnion A, w ω := (sum_biUnion hdisj).symm
    _ ≤ ∑ ω, w ω := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => hw ω
    _ = 1 := hw1

/-- **At most `n (n - 1) / 2` minimum cuts**: the events "Karger's algorithm outputs the cut
`C`" are disjoint and each has probability `≥ 2 / (n (n - 1))`. -/
theorem card_minCuts_le {Ω ι : Type*} [Fintype Ω] {n : ℕ} (hn : 2 ≤ n) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (S : Finset ι) (A : ι → Finset Ω)
    (hdisj : (S : Set ι).PairwiseDisjoint A)
    (hA : ∀ i ∈ S, 2 / (n * (n - 1) : ℝ) ≤ ∑ ω ∈ A i, w ω) :
    (S.card : ℝ) ≤ n * (n - 1) / 2 := by
  have h := card_le w hw hw1 S A hdisj hA
  have hpos : (0 : ℝ) < n * (n - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [le_div_iff₀ (by norm_num)]
  rw [mul_div_assoc', div_le_one hpos] at h
  linarith

/-- **Amplification.** `t` independent runs, each succeeding with probability `≥ p`, all fail
with probability `≤ 1 / n` once `p t ≥ log n`. -/
theorem amplify {p : ℝ} {t n : ℕ} (hp1 : p ≤ 1) (hn : 0 < n)
    (ht : log n ≤ p * t) : (1 - p) ^ t ≤ 1 / n := by
  have h1 : 1 - p ≤ exp (-p) := by linarith [add_one_le_exp (-p)]
  calc (1 - p) ^ t ≤ exp (-p) ^ t := pow_le_pow_left₀ (by linarith) h1 t
    _ = exp (-(p * t)) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (-log n) := exp_le_exp.2 (by linarith)
    _ = 1 / n := by rw [exp_neg, exp_log (by exact_mod_cast hn), one_div]

end Karger
