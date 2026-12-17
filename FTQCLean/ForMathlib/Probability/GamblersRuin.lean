/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Gambler's ruin

A gambler with fortune `i ∈ {0, …, N}` wins one unit with probability `p ∈ (0, 1)` and loses
one with probability `q = 1 - p`, until reaching `0` (ruin) or `N`. Let `r = q / p` and
`u i = 1 + r + ⋯ + r^{i-1}`.

* `GamblersRuin.harmonic_unique`: a function on `{0, …, N}` with the one-step averaging
  property `g i = p g(i+1) + q g(i-1)` (`0 < i < N`) and `g 0 = g N = 0` vanishes.
* `GamblersRuin.ruin`: `ruin i = 1 - u i / u N` is the unique solution with `ruin 0 = 1`,
  `ruin N = 0` (`ruin_unique`).
* `GamblersRuin.ruin_fair`: for `p = 1/2`, `ruin i = 1 - i / N`;
  `GamblersRuin.ruin_unfair`: for `p ≠ 1/2`, `ruin i = (r^i - r^N) / (1 - r^N)`.
* `GamblersRuin.P n i`, the probability of ruin within `n` steps, computed by the one-step
  recursion of the chain, increases to `ruin i` (`GamblersRuin.tendsto_P`).
* `GamblersRuin.duration_fair`: for `p = 1/2` the expected duration `D i = i (N - i)` is the
  unique solution of `D i = 1 + (D(i+1) + D(i-1))/2`, `D 0 = D N = 0`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications I*, Ch. XIV.
-/

namespace GamblersRuin

open Finset Filter Topology

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)

/-- The odds ratio `r = q / p`. -/
noncomputable def r (p : ℝ) : ℝ := (1 - p) / p

/-- `u i = 1 + r + ⋯ + r^{i-1}`. -/
noncomputable def u (p : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, r p ^ j

include hp0 hp1

theorem r_pos : 0 < r p := div_pos (by linarith) hp0

theorem u_rec (i : ℕ) : u p (i + 1) = p * u p (i + 2) + (1 - p) * u p i := by
  have hr : p * r p = 1 - p := by unfold r; field_simp
  simp only [u, sum_range_succ]
  have : p * r p ^ (i + 1) = (1 - p) * r p ^ i := by rw [pow_succ, ← mul_assoc, mul_comm p,
    mul_assoc, hr, mul_comm]
  linear_combination (-1 : ℝ) * this

theorem u_pos {N : ℕ} (hN : 1 ≤ N) : 0 < u p N := by
  unfold u
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ']
  have := r_pos hp0 hp1
  have : 0 ≤ ∑ j ∈ range M, r p ^ (j + 1) := sum_nonneg fun j _ => by positivity
  simp only [pow_zero]; linarith

/-- **Uniqueness of harmonic functions with zero boundary values.** -/
theorem harmonic_unique {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) (h0 : g 0 = 0) (hgN : g N = 0)
    (hrec : ∀ i, 0 < i → i < N → g i = p * g (i + 1) + (1 - p) * g (i - 1)) :
    ∀ i ≤ N, g i = 0 := by
  have hlin : ∀ i ≤ N, g i = g 1 * u p i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with _ | _ | i
      · simp [h0, u]
      · simp [u]
      · have h1 := hrec (i + 1) (by omega) (by omega)
        have h2 := u_rec hp0 hp1 i
        rw [ih (i + 1) (by omega) (by omega), show i + 1 - 1 = i by omega,
          ih i (by omega) (by omega)] at h1
        have : p * (g (i + 2) - g 1 * u p (i + 2)) = 0 := by linear_combination -h1 + g 1 * h2
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
  have hg1 : g 1 = 0 := by
    have := hlin N le_rfl
    rw [hgN] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact h
    · exact absurd h (u_pos hp0 hp1 hN).ne'
  intro i hi
  rw [hlin i hi, hg1, zero_mul]

omit hp0 hp1 in
/-- The ruin probability. -/
noncomputable def ruin (p : ℝ) (N i : ℕ) : ℝ := 1 - u p i / u p N

omit hp0 hp1 in
theorem ruin_zero (N : ℕ) : ruin p N 0 = 1 := by simp [ruin, u]

theorem ruin_N {N : ℕ} (hN : 1 ≤ N) : ruin p N N = 0 := by
  simp [ruin, div_self (u_pos hp0 hp1 hN).ne']

theorem ruin_rec {N : ℕ} (hN : 1 ≤ N) (i : ℕ) (hi : 0 < i) :
    ruin p N i = p * ruin p N (i + 1) + (1 - p) * ruin p N (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h := u_rec hp0 hp1 j
  have hu := (u_pos hp0 hp1 hN).ne'
  simp only [ruin, show j + 1 + 1 = j + 2 by omega, Nat.add_sub_cancel]
  field_simp
  linear_combination -h

/-- **The ruin probability is the unique solution of the boundary value problem.** -/
theorem ruin_unique {N : ℕ} (hN : 1 ≤ N) (h : ℕ → ℝ) (h0 : h 0 = 1) (hhN : h N = 0)
    (hrec : ∀ i, 0 < i → i < N → h i = p * h (i + 1) + (1 - p) * h (i - 1)) :
    ∀ i ≤ N, h i = ruin p N i := by
  intro i hi
  have := harmonic_unique hp0 hp1 hN (fun i => h i - ruin p N i)
    (by simp [h0, ruin_zero]) (by simp [hhN, ruin_N hp0 hp1 hN])
    (fun i hi0 hiN => by
      rw [hrec i hi0 hiN, ruin_rec hp0 hp1 hN i hi0]; ring) i hi
  linarith

omit hp0 hp1 in
/-- Fair game: `ruin i = 1 - i / N`. -/
theorem ruin_fair (N i : ℕ) : ruin (1 / 2) N i = 1 - i / N := by
  have : r (2⁻¹ : ℝ) = 1 := by unfold r; norm_num
  simp [ruin, u, this]

/-- Unfair game: `ruin i = (r^i - r^N) / (1 - r^N)`. -/
theorem ruin_unfair (hp : p ≠ 1 / 2) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    ruin p N i = (r p ^ i - r p ^ N) / (1 - r p ^ N) := by
  have hr1 : r p ≠ 1 := by
    unfold r
    intro h
    rw [div_eq_one_iff_eq hp0.ne'] at h
    exact hp (by linarith)
  have hrN : 1 - r p ^ N ≠ 0 := by
    intro h
    have : r p ^ N = 1 := by linarith
    exact hr1 ((pow_eq_one_iff_of_nonneg (r_pos hp0 hp1).le (by omega)).1 this)
  have hsub : r p - 1 ≠ 0 := sub_ne_zero.2 hr1
  have hN' : r p ^ N - 1 ≠ 0 := fun h => hrN (by linarith)
  simp only [ruin, u, geom_sum_eq hr1]
  rw [div_div_div_cancel_right₀ hsub, eq_div_iff hrN]
  field_simp
  ring

omit hp0 hp1 in
/-- The probability of ruin within `n` steps, starting from `i`, by the one-step recursion. -/
noncomputable def P (p : ℝ) (N : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => if i = 0 then 1 else if i < N then p * P p N n (i + 1) + (1 - p) * P p N n (i - 1)
      else 0

theorem P_mem (N : ℕ) : ∀ n i, 0 ≤ P p N n i ∧ P p N n i ≤ 1
  | 0, i => by rw [P]; split_ifs <;> norm_num
  | n + 1, i => by
    have h1 := P_mem N n (i + 1)
    have h2 := P_mem N n (i - 1)
    rw [P]
    split_ifs
    · norm_num
    · constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    · norm_num

theorem P_mono (N : ℕ) : ∀ n i, P p N n i ≤ P p N (n + 1) i
  | 0, i => by
    have h1 := P_mem hp0 hp1 N 0 (i + 1)
    have h2 := P_mem hp0 hp1 N 0 (i - 1)
    rw [P, P]
    split_ifs <;> nlinarith [h1.1, h2.1]
  | n + 1, i => by
    rw [P, P]
    split_ifs
    · exact le_rfl
    · have h1 := P_mono N n (i + 1)
      have h2 := P_mono N n (i - 1)
      nlinarith
    · exact le_rfl

/-- **Ruin within `n` steps increases to the ruin probability.** -/
theorem tendsto_P {N : ℕ} (hN : 1 ≤ N) (i : ℕ) (hi : i ≤ N) :
    Tendsto (fun n => P p N n i) atTop (𝓝 (ruin p N i)) := by
  have hmono : ∀ i, Monotone fun n => P p N n i := fun i =>
    monotone_nat_of_le_succ fun n => P_mono hp0 hp1 N n i
  have hbdd : ∀ i, BddAbove (Set.range fun n => P p N n i) := fun i =>
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (P_mem hp0 hp1 N n i).2⟩
  set L : ℕ → ℝ := fun i => ⨆ n, P p N n i
  have hL : ∀ i, Tendsto (fun n => P p N n i) atTop (𝓝 (L i)) := fun i =>
    tendsto_atTop_ciSup (hmono i) (hbdd i)
  have hL0 : L 0 = 1 := by
    refine tendsto_nhds_unique (hL 0) ?_
    have : (fun n => P p N n 0) = fun _ => 1 := by
      funext n; cases n <;> simp [P]
    rw [this]; exact tendsto_const_nhds
  have hLN : L N = 0 := by
    refine tendsto_nhds_unique (hL N) ?_
    have : (fun n => P p N n N) = fun _ => 0 := by
      funext n; cases n <;> simp [P, show N ≠ 0 by omega]
    rw [this]; exact tendsto_const_nhds
  have hLrec : ∀ i, 0 < i → i < N → L i = p * L (i + 1) + (1 - p) * L (i - 1) := by
    intro i hi0 hiN
    have h1 : Tendsto (fun n => P p N (n + 1) i) atTop (𝓝 (L i)) :=
      (hL i).comp (tendsto_add_atTop_nat 1)
    have h2 : (fun n => P p N (n + 1) i) =
        fun n => p * P p N n (i + 1) + (1 - p) * P p N n (i - 1) := by
      funext n; simp [P, show i ≠ 0 by omega, hiN]
    rw [h2] at h1
    exact tendsto_nhds_unique h1
      (((hL (i + 1)).const_mul p).add ((hL (i - 1)).const_mul (1 - p)))
  rw [← ruin_unique hp0 hp1 hN L hL0 hLN hLrec i hi]
  exact hL i

omit hp0 hp1 in
/-- **Expected duration of a fair game.** `D i = i (N - i)` solves the duration equations,
and is their unique solution. -/
theorem duration_fair {N : ℕ} (hN : 1 ≤ N) (D : ℕ → ℝ) (h0 : D 0 = 0) (hDN : D N = 0)
    (hrec : ∀ i, 0 < i → i < N → D i = 1 + (D (i + 1) + D (i - 1)) / 2) :
    ∀ i ≤ N, D i = i * (N - i) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  intro i hi
  have := harmonic_unique hp0 hp1 hN (fun i => D i - i * (N - i)) (by simp [h0])
    (by simp [hDN]) (fun j hj0 hjN => by
      rw [hrec j hj0 hjN, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ j),
        Nat.cast_one]
      ring) i hi
  linarith

end GamblersRuin
