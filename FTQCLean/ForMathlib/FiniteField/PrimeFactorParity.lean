/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.LiouvilleSumLittleO
import FTQCLean.ForMathlib.FiniteField.SquarefreeDensity

/-!
# Parity of the number of prime factors

Two consequences of the prime number theorem, in its forms `L(x) = o(x)` and `M(x) = o(x)`:

* half of all integers have an even number of prime factors (counted with multiplicity);
* squarefree integers with an even number of prime factors have density `3/π²`, half of the
  density `6/π²` of all squarefree integers.

## Main results

* `ElementaryPNT.sum_liouville_eq`: `L(N) = 2 #{n ≤ N : Ω(n) even} - N`.
* `ElementaryPNT.tendsto_card_even_cardFactors_div`: `#{n ≤ N : Ω(n) even} / N → 1/2`.
* `ElementaryPNT.sum_moebius_eq`: `M(N) = 2 #{n ≤ N squarefree, Ω(n) even} - #{n ≤ N squarefree}`.
* `ElementaryPNT.tendsto_card_squarefree_div`: `#{n ≤ N squarefree} / N → 6/π²`.
* `ElementaryPNT.tendsto_card_squarefree_even_div`: `#{n ≤ N squarefree, Ω(n) even} / N → 3/π²`.
-/

open Finset Real Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega

namespace ElementaryPNT

/-- `∑ (±1) = 2 #(even part) - #s`. -/
lemma sum_sign (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ n ∈ s, (if P n then (1 : ℝ) else -1) = 2 * #{n ∈ s | P n} - #s := by
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := card_filter_add_card_filter_not (s := s) (p := P)
  have h' : ((#{n ∈ s | P n} : ℕ) : ℝ) + #{n ∈ s | ¬ P n} = #s := by exact_mod_cast h
  linarith

lemma sum_liouville_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (liouville n : ℝ) = 2 * #{n ∈ Ioc 0 N | Even (Ω n)} - N := by
  have h : ∀ n ∈ Ioc 0 N, (liouville n : ℝ) = if Even (Ω n) then 1 else -1 := by
    intro n hn
    rw [liouville_apply (mem_Ioc.mp hn).1.ne']
    push_cast
    split_ifs with he
    · exact he.neg_one_pow
    · exact (Nat.not_even_iff_odd.1 he).neg_one_pow
  rw [sum_congr rfl h, sum_sign, Nat.card_Ioc, Nat.sub_zero]

/-- **Even and odd `Ω` are equally frequent**: `#{n ≤ N : Ω(n) even} / N → 1/2`. -/
theorem tendsto_card_even_cardFactors_div :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | Even (Ω n)} : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  have h := (tendsto_sum_liouville_div.div_const 2).const_add (1 / 2)
  rw [zero_div, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_liouville_eq]
  field_simp
  ring

lemma sum_moebius_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (μ n : ℝ) =
      2 * #{n ∈ Ioc 0 N | Squarefree n ∧ Even (Ω n)} - #{n ∈ Ioc 0 N | Squarefree n} := by
  rw [← sum_filter_of_ne (p := Squarefree) (fun n _ h => ?_)]
  · have h : ∀ n ∈ {n ∈ Ioc 0 N | Squarefree n}, (μ n : ℝ) = if Even (Ω n) then 1 else -1 := by
      intro n hn
      rw [moebius_apply_of_squarefree (mem_filter.mp hn).2]
      push_cast
      split_ifs with he
      · exact he.neg_one_pow
      · exact (Nat.not_even_iff_odd.1 he).neg_one_pow
    rw [sum_congr rfl h, sum_sign, filter_filter]
  · by_contra hs
    exact h (by exact_mod_cast moebius_eq_zero_of_not_squarefree hs)

lemma tendsto_card_squarefree_div :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | Squarefree n} : ℝ) / N) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have hs : Tendsto (fun N : ℕ => 3 * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul 3
    rwa [mul_zero] at this
  have h0 : Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | Squarefree n} : ℝ) / N - 6 / Real.pi ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hs
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h := SquarefreeDensity.abs_card_squarefree_sub_le N hN
    have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
    rw [Real.norm_eq_abs]
    have e : (#{n ∈ Ioc 0 N | Squarefree n} : ℝ) / N - 6 / Real.pi ^ 2 =
        ((#{n ∈ Ioc 0 N | Squarefree n} : ℝ) - 6 * N / Real.pi ^ 2) / N := by
      field_simp
    rw [e, abs_div, abs_of_pos hN0, div_le_iff₀ hN0]
    have : 3 * (Real.sqrt N)⁻¹ * N = 3 * Real.sqrt N := by
      rw [mul_assoc, (inv_mul_eq_iff_eq_mul₀ hs0.ne').2 hss.symm]
    linarith
  have := h0.add_const (6 / Real.pi ^ 2)
  rw [zero_add] at this
  refine this.congr fun N => ?_
  ring

/-- **Squarefree numbers with an even number of prime factors** have density `3/π²`. -/
theorem tendsto_card_squarefree_even_div :
    Tendsto (fun N : ℕ => (#{n ∈ Ioc 0 N | Squarefree n ∧ Even (Ω n)} : ℝ) / N) atTop
      (𝓝 (3 / Real.pi ^ 2)) := by
  have h := (tendsto_card_squarefree_div.add tendsto_sum_moebius_div).div_const 2
  rw [add_zero] at h
  have e : 6 / Real.pi ^ 2 / 2 = 3 / Real.pi ^ 2 := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_moebius_eq]
  field_simp
  ring

end ElementaryPNT
