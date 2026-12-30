/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.RedundancyBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Scaling of quantum block redundancy

New consequences of the all-code packing bound and projective existence
test. At fixed local dimension and vanishing positive relative radius,
the normalized lower and upper budgets tend to 1 and 2. Even allowing
the prime-power dimension to vary, the optimal rate tends to one if
and only if the relative radius tends to zero.
-/

open Filter Topology Real

namespace QCode.Redundancy

variable {q n t : ℕ}

private theorem sandwich (hq : IsPrimePow q) (ht : t ≤ n) :
    t ≤ optimal q n t ∧ (optimal q n t : ℝ) ≤ 2 * location q n t + 10 * t := by
  have hl := lower hq.one_lt n t
  refine ⟨by omega,?_⟩
  by_cases h0 : t = 0
  · simp [h0,optimal_zero,location]
  by_cases hn : 2 * t ≤ n
  · exact (optimal_location hq (by omega) hn).2
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hx : 1 ≤ (n : ℝ) / t := (one_le_div ht').mpr (by exact_mod_cast ht)
  have hx' : 0 ≤ location q n t := mul_nonneg ht'.le (logb_nonneg hq' hx)
  have hu : optimal q n t ≤ n := Nat.sub_le _ _
  have he : (optimal q n t : ℝ) ≤ 2 * t := by
    exact_mod_cast (by omega : optimal q n t ≤ 2 * t)
  linarith

private theorem fraction (hq : IsPrimePow q) (ht : t ≤ n) :
    (optimal q n t : ℝ) / n ≤ 4 * negMulLog ((t : ℝ) / n) + 10 * (t / (n : ℝ)) := by
  have h := div_le_div_of_nonneg_right (sandwich hq ht).2 (Nat.cast_nonneg (α := ℝ) n)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq.one_lt
  have hl : 1 / 2 ≤ log (q : ℝ) := by
    have h1 := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)
    rw [log_inv] at h1
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hq']
  have he : location q n t / n = negMulLog ((t : ℝ) / n) / log q := by
    rw [location,logb,negMulLog,← inv_div (t : ℝ) n,log_inv]
    ring
  have hm : 0 ≤ negMulLog ((t : ℝ) / n) := by
    rw [negMulLog]
    exact mul_nonneg_of_nonpos_of_nonpos (by exact neg_nonpos.mpr (by positivity))
      (log_nonpos (by positivity) (div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)))
  have hf : location q n t / n ≤ 2 * negMulLog ((t : ℝ) / n) := by
    rw [he,div_le_iff₀ (by linarith : 0 < log (q : ℝ))]
    linarith only [mul_le_mul_of_nonneg_right hl hm]
  rw [add_div,mul_div_assoc,mul_div_assoc] at h
  linarith only [h,hf]

variable {α : Type*} {l : Filter α} {N T Q : α → ℕ}

/-- **Vanishing redundancy fraction** is equivalent to correcting
a vanishing fraction of errors, even for varying prime-power alphabets. -/
theorem fraction_iff (hq : ∀ᶠ i in l, IsPrimePow (Q i)) (ht : ∀ᶠ i in l, T i ≤ N i) :
    Tendsto (fun i => (optimal (Q i) (N i) (T i) : ℝ) / N i) l (𝓝 0) ↔
      Tendsto (fun i => (T i : ℝ) / N i) l (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hq,ht] with i hqi hti
    exact div_le_div_of_nonneg_right (by exact_mod_cast (sandwich hqi hti).1) (by positivity)
  · intro h
    have hu : Tendsto (fun i => 4 * negMulLog ((T i : ℝ) / N i) + 10 * (T i / (N i : ℝ))) l
        (𝓝 0) := by
      simpa using ((continuous_negMulLog.tendsto 0 |>.comp h).const_mul 4).add (h.const_mul 10)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hq,ht] with i hqi hti using fraction hqi hti

/-- **Optimal rate one** exactly in the sparse regime. -/
theorem rate_one_iff (hq : ∀ᶠ i in l, IsPrimePow (Q i))
    (hn : ∀ᶠ i in l, 0 < N i) (ht : ∀ᶠ i in l, T i ≤ N i) :
    Tendsto (fun i => (logical (Q i) (N i) (T i) : ℝ) / N i) l (𝓝 1) ↔
      Tendsto (fun i => (T i : ℝ) / N i) l (𝓝 0) := by
  rw [← fraction_iff hq ht]
  have he : ∀ᶠ i in l, (logical (Q i) (N i) (T i) : ℝ) / N i +
      (optimal (Q i) (N i) (T i) : ℝ) / N i = 1 := by
    filter_upwards [hn] with i hi
    rw [← add_div,optimal,Nat.cast_sub (logical_le _ _ _),add_sub_cancel,
      div_self (by positivity)]
  constructor
  · intro h
    have h' := h.const_sub 1
    rw [sub_self] at h'
    exact h'.congr' (he.mono fun i hi => by dsimp; linarith)
  · intro h
    have h' := h.const_sub 1
    rw [sub_zero] at h'
    exact h'.congr' (he.mono fun i hi => by dsimp; linarith)

theorem eventually_positive_radius (hs : Tendsto (fun i => (N i : ℝ) / T i) l atTop) :
    ∀ᶠ i in l, 1 ≤ T i ∧ 2 * T i ≤ N i := by
  filter_upwards [hs.eventually (eventually_ge_atTop 2)] with i hi
  have ht : 0 < T i := Nat.pos_of_ne_zero fun he => by norm_num [he] at hi
  exact ⟨ht,by exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < T i)).mp hi⟩

/-- Leading constants of the two explicit budgets. Both limits allow
the radius to grow arbitrarily, provided `n/t → ∞`. -/
theorem sparse_costs (hq : 2 ≤ q) (hs : Tendsto (fun i => (N i : ℝ) / T i) l atTop) :
    Tendsto (fun i => (packing q (N i) (T i) : ℝ) / location q (N i) (T i)) l (𝓝 1) ∧
    Tendsto (fun i => (sufficient q (N i) (T i) : ℝ) / location q (N i) (T i)) l (𝓝 2) := by
  let x := fun i => logb q ((N i : ℝ) / T i)
  have hx : Tendsto x l atTop := (tendsto_logb_atTop
    (by exact_mod_cast (by omega : 1 < q) : 1 < (q : ℝ))).comp hs
  have hb : ∀ᶠ i in l, 1 ≤ (packing q (N i) (T i) : ℝ) / location q (N i) (T i) ∧
      (packing q (N i) (T i) : ℝ) / location q (N i) (T i) ≤ 1 + 5 / x i ∧
      2 - 1 / x i ≤ (sufficient q (N i) (T i) : ℝ) / location q (N i) (T i) ∧
      (sufficient q (N i) (T i) : ℝ) / location q (N i) (T i) ≤ 2 + 10 / x i := by
    filter_upwards [eventually_positive_radius hs,hx.eventually (eventually_gt_atTop 0)]
      with i hi hv
    have ht : (1 : ℝ) ≤ T i := by exact_mod_cast hi.1
    have ht0 : (0 : ℝ) < T i := by linarith
    have hL : 0 < location q (N i) (T i) := mul_pos ht0 hv
    have h1 := packing_location hq hi.1 (by have := hi.2; omega : T i ≤ N i)
    have h2 := sufficient_location hq hi.1 hi.2
    refine ⟨(one_le_div hL).mpr h1.1,(div_le_iff₀ hL).mpr ?_,(le_div_iff₀ hL).mpr ?_,
      (div_le_iff₀ hL).mpr ?_⟩
    · exact h1.2.trans (le_of_eq (by
        change T i * x i + 5 * T i = (1 + 5 / x i) * (T i * x i)
        field_simp))
    · refine le_trans ?_ h2.1
      change (2 - 1 / x i) * (T i * x i) ≤ 2 * (T i * x i) - 1
      rw [sub_mul,mul_left_comm (1 / x i),one_div,inv_mul_cancel₀ hv.ne',mul_one]
      linarith
    · exact h2.2.trans (le_of_eq (by
        change 2 * (T i * x i) + 10 * T i = (2 + 10 / x i) * (T i * x i)
        field_simp))
  have h1 : Tendsto (fun i => 1 + 5 / x i) l (𝓝 1) := by
    simpa using (hx.const_div_atTop 5).const_add 1
  have h2 : Tendsto (fun i => 2 - 1 / x i) l (𝓝 2) := by
    simpa using (hx.const_div_atTop 1).const_sub 2
  have h3 : Tendsto (fun i => 2 + 10 / x i) l (𝓝 2) := by
    simpa using (hx.const_div_atTop 10).const_add 2
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h3
      (hb.mono fun _ h => h.2.2.1) (hb.mono fun _ h => h.2.2.2)⟩

end QCode.Redundancy
