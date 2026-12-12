/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensInterval
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates

/-!
# The Meissel–Mertens constant and Mertens' product theorem

By Mertens' theorem on intervals (`Mertens.abs_P_sub_le`), `u(N) = ∑_{p ≤ N} 1/p - log log N`
is a Cauchy sequence. Its limit `B` is the Meissel–Mertens constant, and
`|u(N) - B| ≤ 10 / log N`. Together with the convergent series
`∑_p (-log(1 - 1/p) - 1/p)`, whose terms lie in `[0, 1/(p(p-1))]`, this shows that
`log N · ∏_{p ≤ N} (1 - 1/p)` converges to a positive constant `C`. (In fact `C = e^{-γ}`;
that identification is not proved here.)

## Main results

* `Mertens.exists_meissel_mertens`: `∑_{p ≤ N} 1/p = log log N + B + O(1/log N)`.
* `Mertens.tendsto_T`: convergence of `∑_{p ≤ N} (-log(1 - 1/p) - 1/p)`.
* `Mertens.log_mul_prod_eq`: `log N ∏_{p ≤ N} (1 - 1/p) = exp(-u(N) - T(N))`.
* `Mertens.exists_tendsto_log_mul_prod`: `log N ∏_{p ≤ N} (1 - 1/p) → C > 0`.
-/

open Finset Real Filter Topology

namespace Mertens

/-- `u(N) = ∑_{p ≤ N} 1/p - log log N`. -/
noncomputable def u (N : ℕ) : ℝ := P N - Real.log (Real.log N)

lemma abs_u_sub_le {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) : |u N - u M| ≤ 10 / Real.log M := by
  have h := abs_P_sub_le hM hMN
  have e : u N - u M = P N - P M - (Real.log (Real.log N) - Real.log (Real.log M)) := by
    simp only [u]; ring
  rw [e]
  exact h

lemma tendsto_ten_div_log : Tendsto (fun N : ℕ => 10 / Real.log N) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).const_mul 10
  rw [mul_zero] at this
  exact this

/-- **The Meissel–Mertens constant**: `∑_{p ≤ N} 1/p - log log N → B`, with
`|∑_{p ≤ N} 1/p - log log N - B| ≤ 10 / log N` for `N ≥ 2`. -/
theorem exists_meissel_mertens : ∃ B : ℝ, Tendsto u atTop (𝓝 B) ∧
    ∀ N : ℕ, 2 ≤ N → |u N - B| ≤ 10 / Real.log N := by
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_ten_div_log.eventually
      (gt_mem_nhds hε)).and (eventually_ge_atTop 2))
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N₀ le_rfl
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_u_sub_le h2 hn) h1
  obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨B, hB, fun N hN => ?_⟩
  have hlim : Tendsto (fun n => |u n - u N|) atTop (𝓝 |B - u N|) :=
    ((hB.sub_const (u N)).abs)
  have hle := le_of_tendsto hlim ((eventually_ge_atTop N).mono fun n hn => abs_u_sub_le hN hn)
  rwa [abs_sub_comm] at hle

/-- `T(N) = ∑_{p ≤ N} (-log(1 - 1/p) - 1/p)`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ p ∈ Nat.primesLE N, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p)

lemma term_nonneg {N p : ℕ} (hp : p ∈ Nat.primesLE N) :
    0 ≤ -Real.log (1 - 1 / (p : ℝ)) - 1 / p := by
  rw [Nat.mem_primesLE] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  have := (ElementaryEstimates.neg_log_one_sub_bounds h2).1
  linarith

lemma T_mono : Monotone T := by
  intro M N hMN
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p hp _ => term_nonneg hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans hMN, hp.2⟩

lemma T_le_one (N : ℕ) : T N ≤ 1 := by
  refine le_trans (sum_le_sum fun p hp => ?_) (ElementaryEstimates.sum_inv_mul_pred_le N)
  rw [Nat.mem_primesLE] at hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
  have := (ElementaryEstimates.neg_log_one_sub_bounds h2).2
  linarith

lemma tendsto_T : Tendsto T atTop (𝓝 (⨆ N, T N)) :=
  tendsto_atTop_ciSup T_mono ⟨1, by rintro _ ⟨N, rfl⟩; exact T_le_one N⟩

lemma log_mul_prod_eq {N : ℕ} (hN : 2 ≤ N) :
    Real.log N * ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) = Real.exp (-u N - T N) := by
  have hpos : ∀ p ∈ Nat.primesLE N, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    linarith
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hprod : 0 < ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) := prod_pos hpos
  rw [← Real.exp_log (mul_pos hlN hprod), Real.log_mul hlN.ne' hprod.ne',
    Real.log_prod (fun p hp => (hpos p hp).ne')]
  congr 1
  simp only [u, T, P, sum_sub_distrib, sum_neg_distrib]
  ring

/-- **Mertens' third theorem** with a constant: `log N · ∏_{p ≤ N} (1 - 1/p) → C` for some
`C > 0` (in fact `C = e^{-γ}`). -/
theorem exists_tendsto_log_mul_prod : ∃ C : ℝ, 0 < C ∧
    Tendsto (fun N : ℕ => Real.log N * ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ))) atTop
      (𝓝 C) := by
  obtain ⟨B, hB, -⟩ := exists_meissel_mertens
  refine ⟨Real.exp (-B - ⨆ N, T N), Real.exp_pos _, ?_⟩
  have h := (Real.continuous_exp.tendsto _).comp (hB.neg.sub tendsto_T)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [log_mul_prod_eq hN]
  rfl

end Mertens
