/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WintnerMean
import FTQCLean.ForMathlib.FiniteField.SquarefreeDensity
import FTQCLean.ForMathlib.FiniteField.HardyRamanujan
import FTQCLean.ForMathlib.Probability.StolzKronecker

/-!
# `∑ μ(d)²/d ~ (6/π²) log N` and the mean of `2^ω(n)`

* `SquarefreeLog.tendsto_A_div_log`: a logarithmic Abelian theorem: if `∑_{d ≤ D} a(d) ~ c D`
  then `∑_{d ≤ N} a(d)/d ~ c log N` (Abel summation, then Stolz–Cesàro against harmonic numbers);
* `SquarefreeLog.tendsto_sum_squarefree_inv_div_log`: `∑_{d ≤ N, d squarefree} 1/d ~ (6/π²) log N`;
* `SquarefreeLog.card_squarefree_divisors`: `n` has `2^ω(n)` squarefree divisors;
* `SquarefreeLog.tendsto_sum_two_pow_ω`: `∑_{n ≤ N} 2^ω(n) ~ (6/π²) N log N`.
-/

open Finset Filter Topology

namespace SquarefreeLog

variable (a : ℕ → ℝ)

/-- `Q(D) = ∑_{d ≤ D} a(d)`. -/
noncomputable def Q (D : ℕ) : ℝ := ∑ d ∈ Ioc 0 D, a d

/-- `A(N) = ∑_{d ≤ N} a(d)/d`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ d ∈ Ioc 0 N, a d / d

/-- `B(M) = ∑_{d < M} Q(d+1)/((d+1)(d+2))`. -/
noncomputable def B (M : ℕ) : ℝ := ∑ d ∈ range M, Q a (d + 1) / (((d : ℝ) + 1) * ((d : ℝ) + 2))

/-- The harmonic number `H_{M+1}`. -/
noncomputable def b (M : ℕ) : ℝ := ∑ k ∈ Ioc 0 (M + 1), 1 / (k : ℝ)

/-- **Abel summation**: `A(M+1) = Q(M+1)/(M+1) + B(M)`. -/
lemma A_eq (M : ℕ) : A a (M + 1) = Q a (M + 1) / ((M : ℝ) + 1) + B a M := by
  induction M with
  | zero => simp [A, Q, B]
  | succ M ih =>
    have hA : A a (M + 1 + 1) = A a (M + 1) + a (M + 1 + 1) / ((M : ℝ) + 2) := by
      rw [A, A, sum_Ioc_succ_top (by omega)]
      push_cast
      ring_nf
    have hQ : Q a (M + 1 + 1) = Q a (M + 1) + a (M + 1 + 1) := by
      rw [Q, Q, sum_Ioc_succ_top (by omega)]
    have hB : B a (M + 1) = B a M + Q a (M + 1) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
      rw [B, B, sum_range_succ]
    rw [hA, ih, hQ, hB]
    push_cast
    have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

lemma b_succ (M : ℕ) : b (M + 1) = b M + 1 / ((M : ℝ) + 2) := by
  rw [b, sum_Ioc_succ_top (by omega), ← b]
  push_cast
  ring

lemma b_bounds (M : ℕ) :
    Real.log ((M : ℝ) + 1) ≤ b M ∧ b M ≤ 1 + Real.log ((M : ℝ) + 1) := by
  have h := ElementaryEstimates.harmonic_eq (M + 1)
  rw [← b] at h
  rw [← h]
  constructor
  · have := log_add_one_le_harmonic (M + 1)
    have h2 : Real.log ((M : ℝ) + 1) ≤ Real.log ((M + 1 + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith
  · have := harmonic_le_one_add_log (M + 1)
    push_cast at this
    exact this

lemma tendsto_b_div_log :
    Tendsto (fun M : ℕ => b M / Real.log ((M : ℝ) + 1)) atTop (𝓝 1) := by
  have hL : Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hu : Tendsto (fun M : ℕ => 1 + 1 / Real.log ((M : ℝ) + 1)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL)
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0] with M hM
    rw [le_div_iff₀ hM, one_mul]; exact (b_bounds M).1
  · filter_upwards [hL.eventually_gt_atTop 0] with M hM
    rw [div_le_iff₀ hM, add_mul, one_div_mul_cancel hM.ne', add_comm]
    have := (b_bounds M).2
    linarith

/-- **A logarithmic Abelian theorem**: if `Q(D)/D → c`, then `(∑_{d ≤ N} a(d)/d) / log N → c`. -/
theorem tendsto_A_div_log {c : ℝ} (hQ : Tendsto (fun D : ℕ => Q a D / D) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => A a N / Real.log N) atTop (𝓝 c) := by
  have hL : Tendsto (fun M : ℕ => Real.log ((M : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hQ1 : Tendsto (fun M : ℕ => Q a (M + 1) / ((M : ℝ) + 1)) atTop (𝓝 c) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 hQ).congr fun M => ?_
    push_cast; rfl
  have hstolz : Tendsto (fun M => B a M / b M) atTop (𝓝 c) := by
    refine StolzKronecker.stolz_cesaro (strictMono_nat_of_lt_succ fun M => ?_) ?_ ?_
    · rw [b_succ]
      have : (0 : ℝ) < 1 / ((M : ℝ) + 2) := by positivity
      linarith
    · exact tendsto_atTop_mono (fun M => (b_bounds M).1) hL
    · refine hQ1.congr fun M => ?_
      rw [b_succ, B, sum_range_succ, ← B]
      have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
      have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
  have hB : Tendsto (fun M : ℕ => B a M / Real.log ((M : ℝ) + 1)) atTop (𝓝 c) := by
    have := hstolz.mul tendsto_b_div_log
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hb : 0 < b M := lt_of_lt_of_le (Real.log_pos (by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith)) (b_bounds M).1
    field_simp
  have hQ2 : Tendsto (fun M : ℕ => Q a (M + 1) / ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) atTop
      (𝓝 0) := by
    have := hQ1.mul (tendsto_inv_atTop_zero.comp hL)
    rw [mul_zero] at this
    exact this.congr fun M => by simp [div_eq_mul_inv]
  have hA : Tendsto (fun M : ℕ => A a (M + 1) / Real.log ((M + 1 : ℕ) : ℝ)) atTop (𝓝 c) := by
    have := hQ2.add hB
    rw [zero_add] at this
    refine this.congr fun M => ?_
    rw [A_eq, add_div]
    push_cast
    rfl
  exact (tendsto_add_atTop_iff_nat 1).1 hA

/-- The indicator of squarefree numbers. -/
noncomputable def sqf (d : ℕ) : ℝ := if Squarefree d then 1 else 0

lemma Q_sq (D : ℕ) : Q sqf D = (#{d ∈ Ioc 0 D | Squarefree d} : ℝ) := by
  simp only [Q, sqf]
  rw [sum_boole]

lemma tendsto_Q_sq : Tendsto (fun D : ℕ => Q sqf D / D) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hb : Tendsto (fun D : ℕ => 3 / Real.sqrt D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with D hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have h := SquarefreeDensity.abs_card_squarefree_sub_le D hD
  rw [Q_sq, Real.norm_eq_abs]
  have e : (#{d ∈ Ioc 0 D | Squarefree d} : ℝ) / D - 6 / Real.pi ^ 2 =
      ((#{d ∈ Ioc 0 D | Squarefree d} : ℝ) - 6 * D / Real.pi ^ 2) / D := by
    field_simp
  rw [e, abs_div, abs_of_pos hD0, div_le_div_iff₀ hD0 (Real.sqrt_pos.2 hD0)]
  have hs : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD0.le
  have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (D : ℝ))
  nlinarith

/-- `∑_{d ≤ N} μ(d)²/d ~ (6/π²) log N`. -/
theorem tendsto_sum_squarefree_inv_div_log :
    Tendsto (fun N : ℕ => (∑ d ∈ Ioc 0 N, sqf d / d) / Real.log N) atTop
      (𝓝 (6 / Real.pi ^ 2)) :=
  tendsto_A_div_log sqf tendsto_Q_sq

/-- `2^ω(n)` counts the squarefree divisors of `n`. -/
lemma card_squarefree_divisors {n : ℕ} (hn : n ≠ 0) :
    #{d ∈ n.divisors | Squarefree d} = 2 ^ HardyRamanujan.ω n := by
  rw [card_eq_sum_ones, Nat.sum_divisors_filter_squarefree hn, ← card_eq_sum_ones,
    card_powerset, Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  rfl

/-- **The mean of `2^ω(n)`**: `∑_{n ≤ N} 2^ω(n) ~ (6/π²) N log N`. -/
theorem tendsto_sum_two_pow_ω :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (2 : ℝ) ^ HardyRamanujan.ω n) / (N * Real.log N))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_sum_squarefree_inv_div_log
  have h2 : Tendsto (fun N : ℕ => (∑ d ∈ Ioc 0 N, sqf d / d) / Real.log N - 1 / Real.log N)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have := h1.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL)
    rwa [sub_zero] at this
  have key : ∀ N : ℕ, ∑ n ∈ Ioc 0 N, (2 : ℝ) ^ HardyRamanujan.ω n =
      ∑ d ∈ Ioc 0 N, sqf d * ((N / d : ℕ) : ℝ) := by
    intro N
    rw [← WintnerMean.sum_sum_divisors]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := (mem_Ioc.1 hn).1.ne'
    simp only [sqf]
    rw [sum_boole, card_squarefree_divisors hn0]
    push_cast
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [key, ← sub_div, div_le_div_iff₀ hl (mul_pos hN0 hl)]
    have hre : ((∑ d ∈ Ioc 0 N, sqf d / d) - 1) * (N * Real.log N) =
        (∑ d ∈ Ioc 0 N, (N : ℝ) * (sqf d / d) - N) * Real.log N := by
      rw [← mul_sum]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    have hc : ∑ d ∈ Ioc 0 N, sqf d ≤ N := by
      calc ∑ d ∈ Ioc 0 N, sqf d ≤ ∑ _d ∈ Ioc 0 N, (1 : ℝ) :=
            sum_le_sum fun d _ => by unfold sqf; split_ifs <;> norm_num
        _ = N := by simp
    have : ∑ d ∈ Ioc 0 N, (N : ℝ) * (sqf d / d) - ∑ d ∈ Ioc 0 N, sqf d ≤
        ∑ d ∈ Ioc 0 N, sqf d * ((N / d : ℕ) : ℝ) := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun d hd => ?_
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
      have hs0 : 0 ≤ sqf d := by unfold sqf; split_ifs <;> norm_num
      have hfl : (N : ℝ) / d - 1 ≤ ((N / d : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (a := N) (b := d) (mem_Ioc.1 hd).1
        have h' : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
        rw [div_sub_one hd0.ne', div_le_iff₀ hd0]
        linarith
      have : (N : ℝ) * (sqf d / d) - sqf d = sqf d * ((N : ℝ) / d - 1) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hfl hs0
    linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [key, div_le_div_iff₀ (mul_pos hN0 hl) hl]
    have hre : (∑ d ∈ Ioc 0 N, sqf d / d) * (N * Real.log N) =
        (∑ d ∈ Ioc 0 N, (N : ℝ) * (sqf d / d)) * Real.log N := by
      rw [← mul_sum]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_right ?_ hl.le
    refine sum_le_sum fun d hd => ?_
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
    have hs0 : 0 ≤ sqf d := by unfold sqf; split_ifs <;> norm_num
    have : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
    calc sqf d * ((N / d : ℕ) : ℝ) ≤ sqf d * (N / d) := mul_le_mul_of_nonneg_left this hs0
      _ = N * (sqf d / d) := by ring

end SquarefreeLog
