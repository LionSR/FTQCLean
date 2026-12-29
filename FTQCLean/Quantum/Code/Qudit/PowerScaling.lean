/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.PowerEstimate
import FTQCLean.Quantum.Code.Qudit.RedundancyScaling
import FTQCLean.Quantum.Code.Qudit.SingleError

/-!
# Savings from shared power checks

New leading constants for **all lengths**, including a growing
subpolynomial number of errors. We prove the limits of the sufficient
budgets and their ratio, and squeeze the true optimum for one error.
The higher-radius constants describe achievable costs only.
-/

open Real Filter Topology

namespace QCode.PowerChecks

open Redundancy

variable {q t : ℕ} {α : Type*} {l : Filter α} {N T : α → ℕ}

private theorem normalized (hq : 2 ≤ q)
    (hs : Tendsto (fun i => (N i : ℝ) / T i) l atTop)
    (ht : Tendsto (fun i => logb q (T i) / logb q ((N i : ℝ) / T i)) l (𝓝 0)) :
    Tendsto (fun i => (splitCost q (N i) (T i) : ℝ) / location q (N i) (T i) -
      (count q 2 (T i) : ℝ) / T i) l (𝓝 0) := by
  let x := fun i => logb q ((N i : ℝ) / T i)
  have hx : Tendsto x l atTop :=
    (tendsto_logb_atTop (by exact_mod_cast hq : 1 < (q : ℝ))).comp hs
  have herr : Tendsto (fun i =>
      (4 * q + 2) * (logb q (T i) / x i) + (8 * q + 18) / x i) l (𝓝 0) := by
    simpa using (ht.const_mul (4 * q + 2 : ℝ)).add (hx.const_div_atTop (8 * q + 18))
  have h : ∀ᶠ i in l, 0 ≤ (splitCost q (N i) (T i) : ℝ) / location q (N i) (T i) -
      (count q 2 (T i) : ℝ) / T i ∧
      (splitCost q (N i) (T i) : ℝ) / location q (N i) (T i) -
      (count q 2 (T i) : ℝ) / T i ≤
      (4 * q + 2) * (logb q (T i) / x i) + (8 * q + 18) / x i := by
    filter_upwards [eventually_positive_radius hs,hx.eventually (eventually_gt_atTop 0)]
      with i hi hxi
    have ht' : (0 : ℝ) < T i := by exact_mod_cast hi.1
    have hb := splitCost_bounds hq hi.1 (show 1 ≤ N i by omega)
    change (count q 2 (T i) : ℝ) * x i ≤ _ ∧ _ ≤
      (count q 2 (T i) : ℝ) * x i + _ at hb
    have hl : 0 < location q (N i) (T i) := mul_pos ht' hxi
    constructor
    · rw [sub_nonneg,le_div_iff₀ hl]
      exact le_trans (le_of_eq (by rw [location,← mul_assoc,div_mul_cancel₀ _ ht'.ne'])) hb.1
    rw [sub_le_iff_le_add,div_le_iff₀ hl]
    refine hb.2.trans (le_of_eq ?_)
    change _ = _ * ((T i : ℝ) * x i)
    field_simp
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

/-- Paid moments per correctable error for a growing radius. -/
theorem count_limit (hq : 2 ≤ q) (ht : Tendsto T l atTop) :
    Tendsto (fun i => (count q 2 (T i) : ℝ) / T i) l (𝓝 (2 - 2 / (q : ℝ) ^ 2)) := by
  have ht' : Tendsto (fun i => (T i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp ht
  let c := 2 - 2 / (q : ℝ) ^ 2
  have h : ∀ᶠ i in l, c - 1 / T i ≤ (count q 2 (T i) : ℝ) / T i ∧
      (count q 2 (T i) : ℝ) / T i ≤ c := by
    filter_upwards [ht'.eventually (eventually_gt_atTop 0)] with i hi
    obtain ⟨h₁,h₂⟩ := count_bounds hq (T i)
    refine ⟨(le_div_iff₀ hi).mpr ?_,(div_le_iff₀ hi).mpr h₁⟩
    rw [sub_mul,div_mul_cancel₀ _ hi.ne']
    exact sub_le_iff_le_add.mpr h₂
  have hc : Tendsto (fun i => c - 1 / T i) l (𝓝 c) := by
    simpa using (ht'.const_div_atTop 1).const_sub c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

/-- **Growing radii.** If the radius grows but its logarithm is
negligible relative to that of the inverse error fraction, the
power-check cost is asymptotic to `(2 - 2/q²) t log_q(n/t)`.
In particular it is three quarters of the projective cost for qubits. -/
theorem growing (hq : IsPrimePow q) (ht : Tendsto T l atTop)
    (hs : Tendsto (fun i => (N i : ℝ) / T i) l atTop)
    (hl : Tendsto (fun i => logb q (T i) / logb q ((N i : ℝ) / T i)) l (𝓝 0)) :
    Tendsto (fun i => (splitCost q (N i) (T i) : ℝ) / location q (N i) (T i)) l
      (𝓝 (2 - 2 / (q : ℝ) ^ 2)) ∧
    Tendsto (fun i => (splitCost q (N i) (T i) : ℝ) / sufficient q (N i) (T i)) l
      (𝓝 (1 - 1 / (q : ℝ) ^ 2)) := by
  have h := (normalized hq.one_lt hs hl).add (count_limit hq.one_lt ht)
  simp only [sub_add_cancel,zero_add] at h
  refine ⟨h,?_⟩
  have hu := h.div (sparse_costs hq.one_lt hs).2 (by norm_num)
  rw [show (2 - 2 / (q : ℝ) ^ 2) / 2 = 1 - 1 / (q : ℝ) ^ 2 by ring] at hu
  refine hu.congr' ?_
  have hx := (tendsto_logb_atTop
    (by exact_mod_cast hq.one_lt : 1 < (q : ℝ))).comp hs
  filter_upwards [eventually_positive_radius hs,hx.eventually (eventually_gt_atTop 0)]
    with i hi hv
  have hL : 0 < location q (N i) (T i) := mul_pos (by exact_mod_cast hi.1) hv
  exact div_div_div_cancel_right₀ hL.ne' _ _

/-- **Fixed radius.** Each distinct paid power costs one leading
logarithm, including at lengths between powers of the alphabet size. -/
theorem fixed (hq : IsPrimePow q) (ht : 1 ≤ t) :
    Tendsto (fun n : ℕ => (splitCost q n t : ℝ) / location q n t) atTop
      (𝓝 ((count q 2 t : ℝ) / t)) := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ) / t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have hx := (tendsto_logb_atTop
    (by exact_mod_cast hq.one_lt : 1 < (q : ℝ))).comp hs
  have h := normalized (T := fun _ => t) hq.one_lt hs (hx.const_div_atTop (logb q t))
  simpa only [sub_add_cancel,zero_add] using h.add_const ((count q 2 t : ℝ) / t)

end QCode.PowerChecks

namespace QCode.Redundancy

variable {q : ℕ}

/-- **Sharp asymptotic redundancy of the optimal single-error code**,
with no restriction on block length. The leading constant improves
from two in the projective volume certificate to exactly one. -/
theorem single_limit (hq : IsPrimePow q) :
    Tendsto (fun n : ℕ => (optimal q n 1 : ℝ) / logb q n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (optimal q n 1 : ℝ) / sufficient q n 1) atTop (𝓝 (1 / 2)) := by
  have hx := (tendsto_logb_atTop
    (by exact_mod_cast hq.one_lt : 1 < (q : ℝ))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ (optimal q n 1 : ℝ) / logb q n ∧
      (optimal q n 1 : ℝ) / logb q n ≤ 1 + 13 / logb q n := by
    filter_upwards [eventually_gt_atTop 0,hx.eventually (eventually_gt_atTop 0)] with n hn hp
    have hp : 0 < logb q n := hp
    obtain ⟨h₁,h₂⟩ := single_bounds hq hn
    have h₁' : (Nat.clog q n : ℝ) + 1 ≤ optimal q n 1 := by exact_mod_cast h₁
    have h₂' : (optimal q n 1 : ℝ) ≤ Nat.clog q n + (12 : ℝ) := by exact_mod_cast h₂
    have hn' := logb_le_power hq.one_lt (by positivity : (0 : ℝ) < n)
      (by exact_mod_cast Nat.le_pow_clog hq.one_lt n : (n : ℝ) ≤ (q : ℝ) ^ Nat.clog q n)
    rw [one_le_div hp,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    constructor <;> linarith only [hn',h₁',h₂',clog_upper hq.one_lt n]
  have hu : Tendsto (fun n : ℕ => 1 + 13 / logb q n) atTop (𝓝 1) := by
    simpa using (hx.const_div_atTop 13).const_add 1
  have ho := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hl.mono fun _ h => h.1) (hl.mono fun _ h => h.2)
  refine ⟨ho,?_⟩
  have hs : Tendsto (fun n : ℕ => (sufficient q n 1 : ℝ) / logb q n) atTop (𝓝 2) := by
    simpa [location] using (sparse_costs (N := id) (T := fun _ => 1) hq.one_lt
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))).2
  refine (ho.div hs (by norm_num)).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ (show 0 < logb q n from hn).ne' _ _

end QCode.Redundancy
