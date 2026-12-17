/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bayesian persuasion

A sender commits to a *signal* — a Markov kernel `π ω m` from states `ω` to messages `m` — and
a receiver updates the prior `μ` by Bayes' rule (Kamenica–Gentzkow).

* `BayesianPersuasion.bayes_plausible`: the posteriors average back to the prior,
  `∑ₘ P(m) · post(m)(ω) = μ ω` (the *splitting lemma*, necessity direction).
* `BayesianPersuasion.prob_act_le`: in the binary prosecutor game, where the receiver takes the
  sender's preferred action iff the posterior of the good state is at least `t`, no signal makes
  the receiver act with probability more than `μ / t`;
* `BayesianPersuasion.optimal`: and when `μ < t < 1` the two-message signal that pools all of the
  good state with just enough of the bad one attains exactly `μ / t`; with `t = 1/2` this is the
  prosecutor who convicts with probability `2μ` although the judge knows the prior `μ`.
-/

open Finset

namespace BayesianPersuasion

variable {Ω M : Type*} [Fintype Ω] [Fintype M]

/-- Probability of message `m`. -/
def prob (μ : Ω → ℝ) (π : Ω → M → ℝ) (m : M) : ℝ := ∑ ω, μ ω * π ω m

/-- The posterior after message `m` (arbitrary, namely `0`, for null messages). -/
noncomputable def post (μ : Ω → ℝ) (π : Ω → M → ℝ) (m : M) (ω : Ω) : ℝ :=
  μ ω * π ω m / prob μ π m

theorem sum_prob (μ : Ω → ℝ) (π : Ω → M → ℝ) (hπ : ∀ ω, ∑ m, π ω m = 1) (hμ : ∑ ω, μ ω = 1) :
    ∑ m, prob μ π m = 1 := by
  simp only [prob]
  rw [sum_comm]
  simp only [← mul_sum, hπ, mul_one, hμ]

omit [Fintype M] in
theorem sum_post {μ : Ω → ℝ} {π : Ω → M → ℝ} {m : M} (h : prob μ π m ≠ 0) :
    ∑ ω, post μ π m ω = 1 := by
  simp only [post, ← sum_div]
  exact div_self h

/-- **Bayes plausibility**: the expected posterior is the prior. -/
theorem bayes_plausible {μ : Ω → ℝ} {π : Ω → M → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (hπ0 : ∀ ω m, 0 ≤ π ω m) (hπ : ∀ ω, ∑ m, π ω m = 1) (ω : Ω) :
    ∑ m, prob μ π m * post μ π m ω = μ ω := by
  have : ∀ m, prob μ π m * post μ π m ω = μ ω * π ω m := fun m => by
    by_cases h : prob μ π m = 0
    · have hz : μ ω * π ω m = 0 := by
        have hle : μ ω * π ω m ≤ prob μ π m :=
          single_le_sum (f := fun ω => μ ω * π ω m) (fun ω _ => mul_nonneg (hμ ω) (hπ0 ω m))
            (mem_univ ω)
        linarith [mul_nonneg (hμ ω) (hπ0 ω m)]
      rw [h, hz, zero_mul]
    · rw [post, mul_div_cancel₀ _ h]
  simp only [this, ← mul_sum, hπ, mul_one]

/-! ### The binary prosecutor game -/

/-- Binary state (`true` = guilty) and a receiver who acts iff `P(guilty | m) ≥ t`, stated without
division: `t · P(m) ≤ μ · π_G(m)`. -/
def Acts (μ t : ℝ) (πG πI : M → ℝ) (m : M) : Prop := t * (μ * πG m + (1 - μ) * πI m) ≤ μ * πG m

/-- Probability that the receiver acts. -/
noncomputable def probAct (μ t : ℝ) (πG πI : M → ℝ) : ℝ := by
  classical
  exact ∑ m ∈ univ.filter (Acts μ t πG πI), (μ * πG m + (1 - μ) * πI m)

/-- **Persuasion bound**: whatever the signal, the receiver acts with probability `≤ μ / t`. -/
theorem prob_act_le {μ t : ℝ} {πG πI : M → ℝ} (ht : 0 < t) (hμ : 0 ≤ μ)
    (hG0 : ∀ m, 0 ≤ πG m) (hG : ∑ m, πG m = 1) : probAct μ t πG πI ≤ μ / t := by
  classical
  simp only [probAct]
  calc ∑ m ∈ univ.filter (Acts μ t πG πI), (μ * πG m + (1 - μ) * πI m)
      ≤ ∑ m ∈ univ.filter (Acts μ t πG πI), μ * πG m / t := by
        refine sum_le_sum fun m hm => ?_
        rw [le_div_iff₀ ht, mul_comm]
        exact (mem_filter.mp hm).2
    _ ≤ ∑ m, μ * πG m / t :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
          div_nonneg (mul_nonneg hμ (hG0 m)) ht.le
    _ = μ / t := by rw [← sum_div, ← mul_sum, hG, mul_one]

/-- The optimal signal: always say `true` when guilty, and say `true` when innocent with the
probability that makes the posterior exactly `t`. -/
noncomputable def optG : Bool → ℝ := fun b => if b then 1 else 0

/-- See `optG`. -/
noncomputable def optI (μ t : ℝ) : Bool → ℝ := fun b =>
  if b then μ * (1 - t) / (t * (1 - μ)) else 1 - μ * (1 - t) / (t * (1 - μ))

/-- **The optimal signal attains `μ / t`** when `0 < μ < t < 1`. -/
theorem optimal {μ t : ℝ} (hμ0 : 0 < μ) (hμt : μ < t) (ht1 : t < 1) :
    probAct μ t optG (optI μ t) = μ / t ∧ ∑ b, optG b = 1 ∧ ∑ b, optI μ t b = 1 ∧
      (∀ b, 0 ≤ optI μ t b) := by
  classical
  have ht0 : 0 < t := by linarith
  have h1μ : 0 < 1 - μ := by linarith
  have hq0 : 0 ≤ μ * (1 - t) / (t * (1 - μ)) :=
    div_nonneg (mul_nonneg hμ0.le (by linarith)) (mul_nonneg ht0.le h1μ.le)
  have hq1 : μ * (1 - t) / (t * (1 - μ)) ≤ 1 := by
    rw [div_le_one (mul_pos ht0 h1μ)]; nlinarith
  have htrue : (1 - μ) * (μ * (1 - t) / (t * (1 - μ))) = μ * (1 - t) / t := by
    field_simp
  refine ⟨?_, by simp [optG], by simp [optI], fun b => ?_⟩
  · have hT : Acts μ t optG (optI μ t) true := by
      simp only [Acts, optG, optI, ↓reduceIte, mul_one, htrue]
      rw [mul_add, mul_div_cancel₀ _ ht0.ne']
      linarith
    have hF : ¬ Acts μ t optG (optI μ t) false := by
      simp only [Acts, optG, optI, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
      intro h
      have : 0 < (1 - μ) * (1 - μ * (1 - t) / (t * (1 - μ))) := by
        refine mul_pos h1μ (sub_pos.mpr ?_)
        rw [div_lt_one (mul_pos ht0 h1μ)]; nlinarith
      nlinarith
    have : univ.filter (Acts μ t optG (optI μ t)) = {true} := by
      ext b; cases b <;> simp [hT, hF]
    simp only [probAct, this, sum_singleton, optG, optI, ↓reduceIte, mul_one, htrue]
    field_simp
    ring
  · cases b
    · simp only [optI, Bool.false_eq_true, ↓reduceIte]; linarith
    · simpa [optI] using hq0

/-- With no information the receiver acts for sure once `μ ≥ t`. -/
theorem uninformative {μ t : ℝ} (hμt : t ≤ μ) :
    probAct μ t (fun _ : Unit => 1) (fun _ => 1) = 1 := by
  classical
  have : Acts μ t (fun _ : Unit => 1) (fun _ => 1) () := by
    simp only [Acts, mul_one]; linarith
  simp [probAct, this]

end BayesianPersuasion
