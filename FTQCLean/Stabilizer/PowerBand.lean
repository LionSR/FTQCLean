/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The open polynomial regimes for one-error overhead

The step `s` is determined by `r^(s-1) ≪ n ≪ r^s`. The check
budget need not be an exact power or monotone. In particular an
arbitrarily small positive proportion of the rows eventually has
enough `s`-sets to pack any fixed multiple of the length.
-/

open Filter Real Topology

namespace StabCode

/-- Between successive critical powers of redundancy. -/
structure PowerBand {α : Type*} (l : Filter α) (N R : α → ℕ) (s : ℕ) : Prop where
  step : 2 ≤ s
  blocks : Tendsto N l atTop
  rows : Tendsto R l atTop
  scarce : Tendsto (fun i => (R i : ℝ) ^ (s - 1) / N i) l (𝓝 0)
  ample : Tendsto (fun i => (N i : ℝ) / (R i : ℝ) ^ s) l (𝓝 0)

namespace PowerBand

variable {α : Type*} {l : Filter α} {N R : α → ℕ} {s : ℕ}

theorem sites (h : PowerBand l N R s) : Tendsto (fun i => (N i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.blocks

theorem checks (h : PowerBand l N R s) : Tendsto (fun i => (R i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.rows

theorem negligible (h : PowerBand l N R s) :
    Tendsto (fun i => (R i : ℝ) / N i) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.scarce
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun i => ?_)
  have := h.step
  have hh := Nat.le_self_pow (show s - 1 ≠ 0 by omega) (R i)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

/-- For example, a limiting exponent strictly between `1/s` and
`1/(s-1)` is sufficient. -/
theorem of_exponent {p : ℝ} (hs : 2 ≤ s) (hn : Tendsto N l atTop)
    (hp : 1 < s * p) (hp' : ((s - 1 : ℕ) : ℝ) * p < 1)
    (he : Tendsto (fun i => log (R i) / log (N i)) l (𝓝 p)) : PowerBand l N R s := by
  have hp₀ : 0 < p := pos_of_mul_pos_right (zero_lt_one.trans hp) (Nat.cast_nonneg _)
  have hN : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hb : Tendsto (fun i => log (N i)) l atTop := tendsto_log_atTop.comp hN
  have hr : Tendsto (fun i => log (R i)) l atTop := by
    refine (he.pos_mul_atTop hp₀ hb).congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
    rw [div_mul_cancel₀ _ hi.ne']
  have hR : Tendsto (fun i => (R i : ℝ)) l atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [hr.eventually (eventually_ge_atTop (max 1 (log x)))] with i hi
    have hz : 0 < (R i : ℝ) := (Nat.cast_nonneg _).lt_of_ne fun h => by
      rw [← h, log_zero] at hi
      have := le_max_left (1 : ℝ) (log x)
      linarith
    rcases le_or_gt x 0 with hx | hx
    · exact hx.trans hz.le
    exact (log_le_log_iff hx hz).mp ((le_max_right _ _).trans hi)
  refine ⟨hs, hn, tendsto_natCast_atTop_iff.mp hR, ?_, ?_⟩
  · have ht := ((he.const_mul ((s - 1 : ℕ) : ℝ)).const_sub 1).pos_mul_atTop
      (sub_pos.mpr hp') hb
    refine (tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
    filter_upwards [hR.eventually (eventually_gt_atTop 0), hN.eventually (eventually_gt_atTop 0),
      hb.eventually (eventually_gt_atTop 0)] with i hr hn hx
    change exp (-((1 - _ * (_ / _)) * _)) = _
    rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx.ne', neg_sub, ← log_pow,
      exp_sub, exp_log (by positivity), exp_log hn]
  have ht := ((he.const_mul (s : ℝ)).sub_const 1).pos_mul_atTop (sub_pos.mpr hp) hb
  refine (tendsto_exp_neg_atTop_nhds_zero.comp ht).congr' ?_
  filter_upwards [hR.eventually (eventually_gt_atTop 0), hN.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_gt_atTop 0)] with i hr hn hx
  change exp (-((_ * (_ / _) - 1) * _)) = _
  rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hx.ne', neg_sub, ← log_pow,
    exp_sub, exp_log hn, exp_log (by positivity)]

/-- **Reserve lemma.** Any prescribed positive fraction suffices
even after charging the full union bound on forbidden columns. -/
theorem reserve (h : PowerBand l N R s) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (C m : ℕ) : ∀ᶠ i in l, ∃ q : ℕ, m ≤ q ∧ q ≤ R i ∧ (q : ℝ) ≤ δ * R i ∧
      C * N i ≤ q.choose s := by
  have he := h.ample.const_mul (s.factorial * (C : ℝ))
  rw [mul_zero] at he
  have hf : 0 < (δ / 2) ^ s := by positivity
  filter_upwards [he.eventually (gt_mem_nhds hf),
    h.checks.eventually (eventually_gt_atTop 0),
    (h.checks.const_mul_atTop hδ).eventually (eventually_ge_atTop (m : ℝ)),
    (h.checks.const_mul_atTop (half_pos hδ)).eventually
      (eventually_ge_atTop (s : ℝ))] with i hi hr hm hs
  let q := ⌊δ * R i⌋₊
  have hl : (q : ℝ) ≤ δ * R i := Nat.floor_le (by positivity)
  have hu : δ * R i < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv : (q : ℝ) ≤ R i := hl.trans (mul_le_of_le_one_left hr.le hδ'.le)
  refine ⟨q, Nat.le_floor hm, by exact_mod_cast hv, hl, ?_⟩
  have hh : (δ / 2) * (R i : ℝ) ≤ ((q + 1 - s : ℕ) : ℝ) := by
    have hs' : s ≤ q + 1 := by exact_mod_cast (show (s : ℝ) ≤ (q : ℝ) + 1 by linarith)
    rw [Nat.cast_sub hs', Nat.cast_add, Nat.cast_one]
    linarith
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), ← mul_pow] at hi
  have hx := hi.le.trans (pow_le_pow_left₀ (by positivity) hh s)
  have hx' : s.factorial * (C * N i) ≤ (q + 1 - s) ^ s := by
    rw [← mul_assoc]
    exact_mod_cast hx
  have ht := hx'.trans (Nat.pow_sub_le_descFactorial q s)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at ht
  exact Nat.le_of_mul_le_mul_left ht (Nat.factorial_pos _)

end PowerBand
end StabCode
