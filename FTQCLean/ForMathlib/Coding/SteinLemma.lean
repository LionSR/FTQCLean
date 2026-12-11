/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding

/-!
# Typical sets, fixed-length source coding and Stein's lemma

Let `x = (x₁, …, xₙ)` be drawn i.i.d. from `P`. Chebyshev's inequality for the i.i.d. sum
`∑ᵢ f(xᵢ)` gives, with explicit error terms of order `1 / n`:

**Fixed-length source coding.** The set of `x` with `Pⁿ(x) ≥ e^{-n(H + δ)}` has at most
`e^{n(H + δ)}` elements and probability at least `1 - V / (n δ²)`, where `V` is the variance of
`-log P`. Conversely, any set with at most `e^{n(H - 2δ)}` elements has probability at most
`V / (n δ²) + e^{-n δ}`. So `H(P)` nats per symbol are necessary and sufficient.

**Stein's lemma.** For a second distribution `Q > 0`, let `D = D(P ‖ Q)`. The test accepting `x`
when `Pⁿ(x) ≥ e^{n(D - δ)} Qⁿ(x)` has `Qⁿ`-probability at most `e^{-n(D - δ)}` and misses
`Pⁿ`-probability at most `V / (n δ²)`, now with `V` the variance of `log (P / Q)`. Conversely,
every set `A` has `Qⁿ(A) ≥ e^{-n(D + δ)} (Pⁿ(A) - V / (n δ²))`. So the best type-II error
exponent at fixed type-I error is `D(P ‖ Q)`.

## Main results

* `DiscreteEntropy.iid_tail`: the lower tail of an i.i.d. sum.
* `DiscreteEntropy.card_typical_le`, `DiscreteEntropy.pr_typical_ge`: source coding.
* `DiscreteEntropy.pr_le_of_card_le`: the source coding converse.
* `DiscreteEntropy.stein_achievability`, `DiscreteEntropy.stein_converse`: Stein's lemma.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948).
* H. Chernoff, *Large-sample theory: parametric case*, Ann. Math. Stat. 27 (1956).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §3 and §11.8.
-/

open Finset Real

namespace DiscreteEntropy

variable {α ι : Type*} [Fintype α] [Fintype ι] {P : α → ℝ}

/-- The lower tail of an i.i.d. sum: `∑ⱼ f(c j)` falls `n δ` below its mean `n μ` with
probability at most `Var(f) / (n δ²)`. -/
theorem iid_tail [DecidableEq ι] (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (f : α → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) :
    ∑ c : ι → α, iid P c *
        (if ∑ j, f (c j) ≤ Fintype.card ι * (∑ a, P a * f a) - Fintype.card ι * δ then 1 else 0)
      ≤ (∑ a, P a * (f a - ∑ a, P a * f a) ^ 2) / (Fintype.card ι * δ ^ 2) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  refine (iid_chebyshev hP0 hP1 f (mul_pos hn0 hδ)).trans (le_of_eq ?_)
  field_simp

omit [Fintype α] in
/-- On the support of `Pⁿ`, `log Pⁿ(x) = ∑ᵢ log P(xᵢ)`. -/
theorem log_iid {x : ι → α} (hP0 : ∀ a, 0 ≤ P a) (hx : 0 < iid P x) :
    (∀ i, 0 < P (x i)) ∧ log (iid P x) = ∑ i, log (P (x i)) := by
  have hpos : ∀ i, 0 < P (x i) := by
    intro i
    rcases (hP0 (x i)).eq_or_lt with h | h
    · have : iid P x = 0 := prod_eq_zero (mem_univ i) h.symm
      linarith
    · exact h
  exact ⟨hpos, log_prod (fun i _ => (hpos i).ne')⟩

/-- The entropy is the mean of `-log P`. -/
theorem sum_mul_neg_log (P : α → ℝ) : ∑ a, P a * -log (P a) = H P :=
  (H_eq_sum_mul_neg_log P).symm

section SourceCoding

variable (P) in
/-- The variance of `-log P` under `P`. -/
noncomputable def varLog : ℝ := ∑ a, P a * (-log (P a) - H P) ^ 2

/-- The high-probability sequences: `Pⁿ(x) ≥ e^{-n(H + δ)}`. -/
noncomputable def typical [DecidableEq ι] (P : α → ℝ) (δ : ℝ) : Finset (ι → α) :=
  univ.filter fun x => exp (-(Fintype.card ι * (H P + δ))) ≤ iid P x

/-- There are at most `e^{n(H + δ)}` high-probability sequences. -/
theorem card_typical_le (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (δ : ℝ) [DecidableEq ι] :
    ((typical (ι := ι) P δ).card : ℝ) ≤ exp (Fintype.card ι * (H P + δ)) := by
  have h : (typical (ι := ι) P δ).card * exp (-(Fintype.card ι * (H P + δ))) ≤ 1 := by
    calc (typical (ι := ι) P δ).card * exp (-(Fintype.card ι * (H P + δ)))
        = ∑ _x ∈ typical (ι := ι) P δ, exp (-(Fintype.card ι * (H P + δ))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ typical (ι := ι) P δ, iid P x := sum_le_sum fun x hx => (mem_filter.1 hx).2
      _ ≤ ∑ x, iid P x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun x _ _ => iid_nonneg hP0 x
      _ = 1 := sum_iid hP1
  rw [exp_neg] at h
  rwa [← div_eq_mul_inv, div_le_one (exp_pos _)] at h

/-- The high-probability sequences carry probability at least `1 - V / (n δ²)`. -/
theorem pr_typical_ge [DecidableEq ι] (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) :
    1 - varLog P / (Fintype.card ι * δ ^ 2) ≤ ∑ x ∈ typical (ι := ι) P δ, iid P x := by
  classical
  have htail := iid_tail (ι := ι) hP0 hP1 (fun a => log (P a)) hδ hn
  have hmean : ∑ a, P a * log (P a) = -H P := by
    rw [← sum_mul_neg_log]
    simp only [mul_neg, sum_neg_distrib, neg_neg]
  have hvar : ∑ a, P a * (log (P a) - ∑ a, P a * log (P a)) ^ 2 = varLog P := by
    rw [hmean, varLog]
    exact sum_congr rfl fun a _ => by ring
  rw [hvar, hmean] at htail
  -- the complement of the typical set lies in the lower tail
  have hcompl : ∑ x ∈ univ.filter (fun x => x ∉ typical (ι := ι) P δ), iid P x ≤
      ∑ c : ι → α, iid P c * (if ∑ j, log (P (c j)) ≤
        Fintype.card ι * -H P - Fintype.card ι * δ then 1 else 0) := by
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    have hI : 0 ≤ (if ∑ j, log (P (x j)) ≤ Fintype.card ι * -H P - Fintype.card ι * δ
        then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    by_cases h1 : x ∈ typical (ι := ι) P δ
    · simp only [h1, not_true_eq_false, ↓reduceIte]
      exact mul_nonneg (iid_nonneg hP0 x) hI
    · simp only [h1, not_false_eq_true, ↓reduceIte]
      rcases (iid_nonneg hP0 x).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · obtain ⟨-, hlog⟩ := log_iid hP0 h0
        simp only [typical, mem_filter, mem_univ, true_and, not_le] at h1
        have := log_lt_log h0 h1
        rw [log_exp, hlog] at this
        have h2 : ∑ j, log (P (x j)) ≤ Fintype.card ι * -H P - Fintype.card ι * δ := by
          linarith
        simp only [h2, ↓reduceIte, mul_one, le_refl]
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => x ∈ typical (ι := ι) P δ)
    (fun x => iid P x)
  rw [sum_iid hP1, filter_mem_eq_inter, univ_inter] at hsplit
  linarith

/-- **Fixed-length source coding converse.** A set of at most `e^{n(H - 2δ)}` sequences has
probability at most `V / (n δ²) + e^{-n δ}`. -/
theorem pr_le_of_card_le (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) (S : Finset (ι → α))
    (hS : (S.card : ℝ) ≤ exp (Fintype.card ι * (H P - 2 * δ))) :
    ∑ x ∈ S, iid P x ≤ varLog P / (Fintype.card ι * δ ^ 2) + exp (-(Fintype.card ι * δ)) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  set τ := exp (-(n * (H P - δ)))
  have htail := iid_tail (ι := ι) hP0 hP1 (fun a => -log (P a)) hδ hn
  rw [sum_mul_neg_log] at htail
  have hvar : ∑ a, P a * (-log (P a) - H P) ^ 2 = varLog P := rfl
  rw [hvar] at htail
  -- split `S` by whether `Pⁿ(x) ≤ τ`
  have h1 : ∑ x ∈ S, iid P x ≤ ∑ x ∈ S, τ +
      ∑ c : ι → α, iid P c * (if ∑ j, -log (P (c j)) ≤ n * H P - n * δ then 1 else 0) := by
    calc ∑ x ∈ S, iid P x
        ≤ ∑ x ∈ S, (τ + iid P x * (if ∑ j, -log (P (x j)) ≤ n * H P - n * δ then 1 else 0)) := by
          refine sum_le_sum fun x _ => ?_
          by_cases hx : iid P x ≤ τ
          · have : 0 ≤ iid P x * (if ∑ j, -log (P (x j)) ≤ n * H P - n * δ then 1 else 0) :=
              mul_nonneg (iid_nonneg hP0 x) (by split_ifs <;> norm_num)
            linarith
          · push Not at hx
            have h0 : 0 < iid P x := (exp_pos _).trans hx
            obtain ⟨-, hlog⟩ := log_iid hP0 h0
            have := log_lt_log (exp_pos _) hx
            rw [log_exp, hlog] at this
            have hle : ∑ j, -log (P (x j)) ≤ n * H P - n * δ := by
              rw [sum_neg_distrib]
              linarith
            simp only [hle, ↓reduceIte, mul_one]
            linarith [(exp_pos (-(n * (H P - δ)))).le]
      _ ≤ ∑ x ∈ S, τ + ∑ c : ι → α, iid P c *
            (if ∑ j, -log (P (c j)) ≤ n * H P - n * δ then 1 else 0) := by
          rw [sum_add_distrib]
          refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
          exact fun x _ _ => mul_nonneg (iid_nonneg hP0 x) (by split_ifs <;> norm_num)
  have h2 : ∑ _x ∈ S, τ ≤ exp (-(n * δ)) := by
    rw [sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * τ ≤ exp (n * (H P - 2 * δ)) * τ :=
          mul_le_mul_of_nonneg_right hS (exp_pos _).le
      _ = exp (-(n * δ)) := by
          rw [← exp_add]
          congr 1
          ring
  linarith

end SourceCoding

section Stein

variable {Q : α → ℝ}

variable (P Q) in
/-- The relative entropy `D(P ‖ Q) = ∑ P log (P / Q)`. -/
noncomputable def relEnt : ℝ := ∑ a, P a * (log (P a) - log (Q a))

variable (P Q) in
/-- The variance of the log-likelihood ratio under `P`. -/
noncomputable def varLLR : ℝ := ∑ a, P a * (log (P a) - log (Q a) - relEnt P Q) ^ 2

/-- **Stein's lemma, achievability.** The test `Pⁿ(x) ≥ e^{n(D - δ)} Qⁿ(x)` has
`Qⁿ`-probability at most `e^{-n(D - δ)}` and misses `Pⁿ`-probability at most `V / (n δ²)`. -/
theorem stein_achievability (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hQ : ∀ a, 0 < Q a)
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) :
    ∃ A : Finset (ι → α),
      ∑ x ∈ A, iid Q x ≤ exp (-(Fintype.card ι * (relEnt P Q - δ))) ∧
      1 - varLLR P Q / (Fintype.card ι * δ ^ 2) ≤ ∑ x ∈ A, iid P x := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  set κ := exp (n * (relEnt P Q - δ))
  refine ⟨univ.filter fun x : ι → α => κ * iid Q x ≤ iid P x, ?_, ?_⟩
  · have : κ * ∑ x ∈ univ.filter (fun x : ι → α => κ * iid Q x ≤ iid P x), iid Q x ≤ 1 := by
      rw [mul_sum]
      calc ∑ x ∈ univ.filter (fun x : ι → α => κ * iid Q x ≤ iid P x), κ * iid Q x
          ≤ ∑ x ∈ univ.filter (fun x : ι → α => κ * iid Q x ≤ iid P x), iid P x :=
            sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x, iid P x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun x _ _ => iid_nonneg hP0 x
        _ = 1 := sum_iid hP1
    have hk : 0 < κ := exp_pos _
    rw [exp_neg]
    calc _ = κ⁻¹ * (κ * ∑ x ∈ univ.filter (fun x : ι → α => κ * iid Q x ≤ iid P x), iid Q x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
      _ ≤ κ⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hk.le)
      _ = _ := mul_one _
  · have htail := iid_tail (ι := ι) hP0 hP1 (fun a => log (P a) - log (Q a)) hδ hn
    have hvar : ∑ a, P a * (log (P a) - log (Q a) - ∑ a, P a * (log (P a) - log (Q a))) ^ 2 =
        varLLR P Q := rfl
    rw [hvar] at htail
    have hcompl : ∑ x ∈ univ.filter (fun x : ι → α => ¬κ * iid Q x ≤ iid P x), iid P x ≤
        ∑ c : ι → α, iid P c * (if ∑ j, (log (P (c j)) - log (Q (c j))) ≤
          n * relEnt P Q - n * δ then 1 else 0) := by
      rw [sum_filter]
      refine sum_le_sum fun x _ => ?_
      have hI : 0 ≤ (if ∑ j, (log (P (x j)) - log (Q (x j))) ≤ n * relEnt P Q - n * δ
          then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      by_cases h1 : κ * iid Q x ≤ iid P x
      · simp only [h1, not_true_eq_false, ↓reduceIte]
        exact mul_nonneg (iid_nonneg hP0 x) hI
      · simp only [h1, not_false_eq_true, ↓reduceIte]
        rcases (iid_nonneg hP0 x).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · obtain ⟨-, hlog⟩ := log_iid hP0 h0
          have hq : 0 < iid Q x := prod_pos fun i _ => hQ _
          push Not at h1
          have := log_lt_log h0 h1
          rw [log_mul (exp_pos _).ne' hq.ne', log_exp, hlog, iid,
            log_prod (fun i _ => (hQ _).ne')] at this
          have h2 : ∑ j, (log (P (x j)) - log (Q (x j))) ≤ n * relEnt P Q - n * δ := by
            rw [sum_sub_distrib]
            linarith
          simp only [h2, ↓reduceIte, mul_one, le_refl]
    have hsplit := sum_filter_add_sum_filter_not univ (fun x : ι → α => κ * iid Q x ≤ iid P x)
      (fun x => iid P x)
    rw [sum_iid hP1] at hsplit
    have : ∑ a, P a * (log (P a) - log (Q a)) = relEnt P Q := rfl
    rw [this] at htail
    linarith

/-- **Stein's lemma, converse.** Every set `A` has
`Qⁿ(A) ≥ e^{-n(D + δ)} (Pⁿ(A) - V / (n δ²))`. -/
theorem stein_converse (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hQ : ∀ a, 0 < Q a)
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) (A : Finset (ι → α)) :
    exp (-(Fintype.card ι * (relEnt P Q + δ))) *
        (∑ x ∈ A, iid P x - varLLR P Q / (Fintype.card ι * δ ^ 2)) ≤ ∑ x ∈ A, iid Q x := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ)
  set κ := exp (n * (relEnt P Q + δ))
  have htail := iid_tail (ι := ι) hP0 hP1 (fun a => -(log (P a) - log (Q a))) hδ hn
  have hmean : ∑ a, P a * -(log (P a) - log (Q a)) = -relEnt P Q := by
    simp only [relEnt, mul_neg, sum_neg_distrib]
  have hvar : ∑ a, P a * (-(log (P a) - log (Q a)) - ∑ a, P a * -(log (P a) - log (Q a))) ^ 2 =
      varLLR P Q := by
    rw [hmean, varLLR]
    exact sum_congr rfl fun a _ => by ring
  rw [hvar, hmean] at htail
  have h1 : ∑ x ∈ A, iid P x ≤ κ * ∑ x ∈ A, iid Q x + ∑ c : ι → α, iid P c *
      (if ∑ j, -(log (P (c j)) - log (Q (c j))) ≤ n * -relEnt P Q - n * δ then 1 else 0) := by
    calc ∑ x ∈ A, iid P x
        ≤ ∑ x ∈ A, (κ * iid Q x + iid P x * (if ∑ j, -(log (P (x j)) - log (Q (x j))) ≤
            n * -relEnt P Q - n * δ then 1 else 0)) := by
          refine sum_le_sum fun x _ => ?_
          have hq : 0 < iid Q x := prod_pos fun i _ => hQ _
          by_cases hx : iid P x ≤ κ * iid Q x
          · have : 0 ≤ iid P x * (if ∑ j, -(log (P (x j)) - log (Q (x j))) ≤
                n * -relEnt P Q - n * δ then 1 else 0) :=
              mul_nonneg (iid_nonneg hP0 x) (by split_ifs <;> norm_num)
            linarith
          · push Not at hx
            have h0 : 0 < iid P x := (mul_pos (exp_pos _) hq).trans hx
            obtain ⟨-, hlog⟩ := log_iid hP0 h0
            have := log_lt_log (mul_pos (exp_pos _) hq) hx
            rw [log_mul (exp_pos _).ne' hq.ne', log_exp, hlog, iid,
              log_prod (fun i _ => (hQ _).ne')] at this
            have hle : ∑ j, -(log (P (x j)) - log (Q (x j))) ≤ n * -relEnt P Q - n * δ := by
              rw [sum_neg_distrib, sum_sub_distrib]
              linarith
            simp only [hle, ↓reduceIte, mul_one]
            linarith [mul_pos (exp_pos (n * (relEnt P Q + δ))) hq]
      _ ≤ κ * ∑ x ∈ A, iid Q x + ∑ c : ι → α, iid P c *
            (if ∑ j, -(log (P (c j)) - log (Q (c j))) ≤ n * -relEnt P Q - n * δ then 1 else 0) := by
          rw [sum_add_distrib, mul_sum]
          refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
          exact fun x _ _ => mul_nonneg (iid_nonneg hP0 x) (by split_ifs <;> norm_num)
  have hκ : exp (-(n * (relEnt P Q + δ))) * κ = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hle : ∑ x ∈ A, iid P x - varLLR P Q / (n * δ ^ 2) ≤ κ * ∑ x ∈ A, iid Q x := by linarith
  calc exp (-(n * (relEnt P Q + δ))) * (∑ x ∈ A, iid P x - varLLR P Q / (n * δ ^ 2))
      ≤ exp (-(n * (relEnt P Q + δ))) * (κ * ∑ x ∈ A, iid Q x) :=
        mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = ∑ x ∈ A, iid Q x := by rw [← mul_assoc, hκ, one_mul]

end Stein

end DiscreteEntropy
