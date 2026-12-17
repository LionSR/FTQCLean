/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The Robbins–Siegmund lemma (deterministic form) and the discrete Grönwall inequality

Many convergence proofs in optimisation and stochastic approximation end with a nonnegative
sequence obeying the almost-supermartingale recursion
`a_{k+1} ≤ (1 + b_k) a_k - c_k + d_k` with `b, c, d ≥ 0`.

* `RS.main`: with `P_k = ∏_{j<k} (1 + b_j)`,
  `a_K / P_K + ∑_{k<K} c_k / P_{k+1} ≤ a_0 + ∑_{k<K} d_k / P_{k+1}`.
* `RS.bound` (**discrete Grönwall / Robbins–Siegmund bound**):
  `a_K + ∑_{k<K} c_k ≤ exp(∑_{k<K} b_k) (a_0 + ∑_{k<K} d_k)`.
* `RS.converges` (**Robbins–Siegmund**): if `∑ b_k < ∞` and `∑ d_k < ∞`, then `∑ c_k < ∞` and
  `a_k` converges.

## References

* H. Robbins, D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, in Optimizing Methods in Statistics, Academic Press (1971).
* B. T. Polyak, *Introduction to Optimization*, Optimization Software (1987), §2.2, Lemma 2.
-/

open Finset Filter Topology Real

namespace RS

variable {a b c d : ℕ → ℝ}

/-- The product `∏_{j<k} (1 + b_j)`. -/
noncomputable def P (b : ℕ → ℝ) (k : ℕ) : ℝ := ∏ j ∈ range k, (1 + b j)

theorem one_le_P (hb : ∀ k, 0 ≤ b k) (k : ℕ) : 1 ≤ P b k := by
  unfold P
  exact one_le_prod₀ fun j _ => by linarith [hb j]

theorem P_pos (hb : ∀ k, 0 ≤ b k) (k : ℕ) : 0 < P b k := lt_of_lt_of_le one_pos (one_le_P hb k)

theorem P_succ (k : ℕ) : P b (k + 1) = P b k * (1 + b k) := prod_range_succ _ _

theorem P_mono (hb : ∀ k, 0 ≤ b k) : Monotone (P b) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [P_succ]
  have := P_pos hb k
  nlinarith [hb k]

theorem P_le_exp (hb : ∀ k, 0 ≤ b k) (k : ℕ) : P b k ≤ exp (∑ j ∈ range k, b j) := by
  unfold P
  rw [exp_sum]
  exact prod_le_prod₀ (fun j _ => by linarith [hb j]) fun j _ => by
    linarith [add_one_le_exp (b j)]

variable (hb : ∀ k, 0 ≤ b k) (hrec : ∀ k, a (k + 1) ≤ (1 + b k) * a k - c k + d k)
include hb hrec

theorem step_div (k : ℕ) :
    a (k + 1) / P b (k + 1) ≤ a k / P b k - c k / P b (k + 1) + d k / P b (k + 1) := by
  have hP := P_pos hb k
  have hb1 : 0 < 1 + b k := by linarith [hb k]
  have e : (1 + b k) * a k / P b (k + 1) = a k / P b k := by
    rw [P_succ]; field_simp
  rw [← e, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (hrec k) (P_pos hb _).le

theorem main (K : ℕ) :
    a K / P b K + ∑ k ∈ range K, c k / P b (k + 1) ≤
      a 0 + ∑ k ∈ range K, d k / P b (k + 1) := by
  induction K with
  | zero => simp [P]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    have := step_div hb hrec K
    linarith

/-- **Robbins–Siegmund bound.** -/
theorem bound (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k) (K : ℕ) :
    a K + ∑ k ∈ range K, c k ≤ exp (∑ k ∈ range K, b k) * (a 0 + ∑ k ∈ range K, d k) := by
  have hM := P_pos hb K
  have h1 := main hb hrec K
  have hd' : ∑ k ∈ range K, d k / P b (k + 1) ≤ ∑ k ∈ range K, d k :=
    sum_le_sum fun k _ => div_le_self (hd k) (one_le_P hb _)
  have hc' : ∑ k ∈ range K, c k / P b K ≤ ∑ k ∈ range K, c k / P b (k + 1) :=
    sum_le_sum fun k hk => div_le_div_of_nonneg_left (hc k) (P_pos hb _)
      (P_mono hb (Nat.succ_le_of_lt (mem_range.1 hk)))
  have h2 : (a K + ∑ k ∈ range K, c k) / P b K ≤ a 0 + ∑ k ∈ range K, d k := by
    rw [add_div, Finset.sum_div]; linarith
  rw [div_le_iff₀ hM] at h2
  have h0 : 0 ≤ a 0 + ∑ k ∈ range K, d k := add_nonneg (ha 0) (sum_nonneg fun k _ => hd k)
  calc _ ≤ (a 0 + ∑ k ∈ range K, d k) * P b K := h2
    _ ≤ (a 0 + ∑ k ∈ range K, d k) * exp (∑ k ∈ range K, b k) :=
        mul_le_mul_of_nonneg_left (P_le_exp hb K) h0
    _ = _ := mul_comm _ _

/-- **Robbins–Siegmund convergence theorem.** -/
theorem converges (ha : ∀ k, 0 ≤ a k) (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k)
    (hbs : Summable b) (hds : Summable d) :
    Summable c ∧ ∃ L, Tendsto a atTop (𝓝 L) := by
  -- summability of `c`
  have hcs : Summable c := by
    refine summable_of_sum_range_le hc (c := exp (∑' k, b k) * (a 0 + ∑' k, d k)) fun K => ?_
    have h := bound hb hrec ha hc hd K
    have hbK : ∑ k ∈ range K, b k ≤ ∑' k, b k := hbs.sum_le_tsum _ fun k _ => hb k
    have hdK : ∑ k ∈ range K, d k ≤ ∑' k, d k := hds.sum_le_tsum _ fun k _ => hd k
    have : exp (∑ k ∈ range K, b k) * (a 0 + ∑ k ∈ range K, d k) ≤
        exp (∑' k, b k) * (a 0 + ∑' k, d k) :=
      mul_le_mul (exp_le_exp.2 hbK) (by linarith) (add_nonneg (ha 0)
        (sum_nonneg fun k _ => hd k)) (exp_pos _).le
    linarith [ha K]
  refine ⟨hcs, ?_⟩
  -- the corrected sequence `w` is antitone and bounded below
  set e : ℕ → ℝ := fun j => (c j - d j) / P b (j + 1)
  set w : ℕ → ℝ := fun k => a k / P b k + ∑ j ∈ range k, e j
  have hw_anti : Antitone w := by
    refine antitone_nat_of_succ_le fun k => ?_
    simp only [w, e, sum_range_succ]
    have := step_div hb hrec k
    rw [sub_div]
    linarith
  have hes : Summable e := by
    refine Summable.of_norm_bounded (g := fun j => c j + d j) (hcs.add hds) fun j => ?_
    simp only [e, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (P_pos hb _)]
    calc |c j - d j| / P b (j + 1) ≤ |c j - d j| := div_le_self (abs_nonneg _) (one_le_P hb _)
      _ ≤ c j + d j := by rw [abs_le]; constructor <;> linarith [hc j, hd j]
  have hw_bdd : BddBelow (Set.range w) := by
    refine ⟨-(∑' j, d j), ?_⟩
    rintro _ ⟨k, rfl⟩
    have h1 : ∀ j, -d j ≤ e j := fun j => by
      simp only [e]
      rw [sub_div]
      have := div_le_self (hd j) (one_le_P hb (j + 1))
      have := div_nonneg (hc j) (P_pos hb (j + 1)).le
      linarith
    have h2 : -(∑' j, d j) ≤ ∑ j ∈ range k, e j := by
      have := hds.sum_le_tsum (range k) fun j _ => hd j
      have h3 : ∑ j ∈ range k, -d j ≤ ∑ j ∈ range k, e j := sum_le_sum fun j _ => h1 j
      rw [sum_neg_distrib] at h3
      linarith
    have := div_nonneg (ha k) (P_pos hb k).le
    simp only [w]
    linarith
  obtain ⟨W, hW⟩ : ∃ W, Tendsto w atTop (𝓝 W) := ⟨_, tendsto_atTop_ciInf hw_anti hw_bdd⟩
  have hS : Tendsto (fun k => ∑ j ∈ range k, e j) atTop (𝓝 (∑' j, e j)) :=
    hes.hasSum.tendsto_sum_nat
  have hPb : BddAbove (Set.range (P b)) := by
    refine ⟨exp (∑' k, b k), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (P_le_exp hb k).trans (exp_le_exp.2 (hbs.sum_le_tsum _ fun j _ => hb j))
  have hP : Tendsto (P b) atTop (𝓝 (⨆ k, P b k)) := tendsto_atTop_ciSup (P_mono hb) hPb
  refine ⟨(⨆ k, P b k) * (W - ∑' j, e j), ?_⟩
  have heq : a = fun k => P b k * (w k - ∑ j ∈ range k, e j) := by
    funext k
    simp only [w, add_sub_cancel_right]
    field_simp [(P_pos hb k).ne']
  rw [heq]
  exact hP.mul (hW.sub hS)

end RS
