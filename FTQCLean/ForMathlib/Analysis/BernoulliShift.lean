/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# Changing the rate of independent Bernoulli trials

Bound the likelihood ratio in a band around the tilted mean. Keeping the
factor of two in the quadratic term is important for matching both sides
of a moderate deviation estimate. The bound has no prefactor growing
with the number of trials.
-/

open Real

namespace BernoulliShift

noncomputable section

variable {p q r : ℝ}

/-- Log odds at `q` minus log odds at `p`. -/
def slope (p q : ℝ) := (log q - log p) - (log (1-q) - log (1-p))

/-- Relative entropy of Bernoulli `q` with respect to Bernoulli `p`. -/
def divergence (p q : ℝ) :=
  q * (log q - log p) + (1-q) * (log (1-q) - log (1-p))

theorem slope_nonneg (hp : 0 < p) (hpq : p ≤ q) (hq : q < 1) : 0 ≤ slope p q := by
  have h := log_le_log hp hpq
  have h' := log_le_log (sub_pos.mpr hq) (sub_le_sub_left hpq 1)
  unfold slope
  linarith

private theorem log_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y) / y := by
  rw [← log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem slope_le (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r < 1) :
    slope p q ≤ (q-p) / (p * (1-r)) := by
  have hq := hp.trans_le hpq
  have h₁ := sub_pos.mpr (hqr.trans_lt hr)
  have h₂ := sub_pos.mpr (hpq.trans_lt (hqr.trans_lt hr))
  calc
    _ ≤ (q-p) / p + ((1-p)-(1-q)) / (1-q) := by
      unfold slope
      linarith only [log_ratio hq hp, log_ratio h₂ h₁]
    _ = (q-p) * (1-q+p) / (p * (1-q)) := by field_simp; ring
    _ ≤ (q-p) * 1 / (p * (1-r)) := by
      have := sub_nonneg.mpr hpq
      have := sub_pos.mpr hr
      gcongr
      linarith
    _ = _ := by rw [mul_one]

theorem derivative (p : ℝ) (hq : 0 < q) (hq' : q < 1) :
    HasDerivAt (divergence p) (slope p q) q := by
  have h := hasDerivAt_id' q
  have h' := h.const_sub (1 : ℝ)
  have h₁ := h.fun_mul ((h.log hq.ne').sub_const (log p))
  have h₂ := h'.fun_mul ((h'.log (sub_pos.mpr hq').ne').sub_const (log (1-p)))
  apply HasDerivAt.congr_deriv (h₁.fun_add h₂)
  dsimp [slope]
  have := sub_pos.mpr hq'
  field_simp
  ring

/-- An upper bound sharp to second order as `r` decreases to `p`. -/
theorem divergence_le (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1) :
    divergence p r ≤ (r-p)^2 / (2*p*(1-r)) := by
  let f (q : ℝ) := (q-p)^2 / (2*p*(1-r)) - divergence p q
  let g (q : ℝ) := (q-p) / (p*(1-r)) - slope p q
  have hd (q : ℝ) (hq : q ∈ Set.Icc p r) : HasDerivAt f (g q) q := by
    have h := (((hasDerivAt_id' q).sub_const p).fun_pow 2).div_const (2*p*(1-r))
    apply HasDerivAt.congr_deriv
      (h.fun_sub (derivative p (hp.trans_le hq.1) (hq.2.trans_lt hr)))
    dsimp [g]
    have := sub_pos.mpr hr
    field_simp
  have hh : MonotoneOn f (Set.Icc p r) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hd q (interior_subset hq)).hasDerivWithinAt)
    (fun _ hq => sub_nonneg.mpr <|
      slope_le hp (interior_subset hq).1 (interior_subset hq).2 hr)
  have hf := hh (Set.left_mem_Icc.mpr hpr) (Set.right_mem_Icc.mpr hpr) hpr
  have he : f p = 0 := by simp [f,divergence]
  rw [he] at hf
  exact sub_nonneg.mp hf

/-- Log likelihood budget within `a` counts above the new mean. -/
def cost (n p r a : ℝ) := (n * (r-p)^2 / 2 + a * (r-p)) / (p * (1-r))

/-- Exact change of Bernoulli measure on a word of weight `t`. -/
theorem change_measure {n t : ℕ} (hp : 0 < p) (hp' : p < 1) (hr : 0 < r) (hr' : r < 1)
    (ht : t ≤ n) :
    r^t * (1-r)^(n-t) = exp (n * divergence p r + (t - n * r) * slope p r) *
      (p^t * (1-p)^(n-t)) := by
  have hr₁ := sub_pos.mpr hr'
  have hp₁ := sub_pos.mpr hp'
  refine log_injOn_pos ?_ ?_ ?_
  · rw [Set.mem_Ioi]; positivity
  · rw [Set.mem_Ioi]; positivity
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,Nat.cast_sub ht]
  unfold divergence slope
  ring

theorem likelihood {n t : ℕ} {a : ℝ} (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1)
    (ht : t ≤ n) (ht' : (t : ℝ) ≤ n * r + a) :
    r^t * (1-r)^(n-t) ≤ exp (n * divergence p r + a * slope p r) *
      (p^t * (1-p)^(n-t)) := by
  rw [change_measure hp (hpr.trans_lt hr) (hp.trans_le hpr) hr ht]
  have := slope_nonneg hp hpr hr
  have := sub_pos.mpr (hpr.trans_lt hr)
  gcongr
  linarith

theorem tilt_cost_le {n a : ℝ} (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1)
    (hn : 0 ≤ n) (ha : 0 ≤ a) :
    n * divergence p r + a * slope p r ≤ cost n p r a := by
  have := sub_pos.mpr hr
  calc
    _ ≤ n * ((r-p)^2 / (2*p*(1-r))) + a * ((r-p) / (p*(1-r))) :=
      add_le_add (mul_le_mul_of_nonneg_left (divergence_le hp hpr hr) hn)
        (mul_le_mul_of_nonneg_left (slope_le hp hpr le_rfl hr) ha)
    _ = cost n p r a := by unfold cost; field_simp

/-- **Inverting the likelihood budget.** Shift the expected count by
`√(2np(1-p)x) - a - px` whenever this is positive. -/
theorem affordable {n a x : ℝ} (hn : 0 < n) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hx : 0 < x) :
    ∃ r, p ≤ r ∧ r < 1 ∧ cost n p r a < x ∧
      n * p + √(2 * n * p * (1-p) * x) - a - p*x ≤ n * r ∧
      n * r ≤ n * p + √(2 * n * p * (1-p) * x) := by
  let z := √(2 * n * p * (1-p) * x) - a - p*x
  rcases le_or_gt z 0 with hz|hz
  · refine ⟨p,le_rfl,hp',by simpa [cost] using hx,?_,le_add_of_nonneg_right (sqrt_nonneg _)⟩
    unfold z at hz
    linarith only [hz]
  have he : (z + (a + p*x))^2 = 2 * n * p * (1-p) * x := by
    rw [show z + (a + p*x) = √(2 * n * p * (1-p) * x) by unfold z; ring]
    have := sub_pos.mpr hp'
    exact sq_sqrt (by positivity)
  have ha' : 0 < a + p*x := by positivity
  have hq : z^2 / 2 + a*z < x * p * (n * (1-p) - z) := by
    nlinarith only [he,sq_pos_of_pos ha']
  have hpz := pos_of_mul_pos_right ((show 0 ≤ z^2 / 2 + a*z by positivity).trans_lt hq)
    (by positivity : 0 ≤ x * p)
  let r := p + z/n
  have hr : r < 1 := by
    rw [show r = p + z/n from rfl,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hn]
    linarith only [hpz]
  refine ⟨r,le_add_of_nonneg_right (by positivity),hr,?_,?_⟩
  · have : 0 < 1 - r := sub_pos.mpr hr
    rw [cost,div_lt_iff₀ (by positivity),show r - p = z/n by unfold r; ring]
    unfold r
    field_simp
    linarith only [hq]
  rw [show n * r = n*p + z by unfold r; field_simp]
  unfold z
  constructor <;> linarith only [ha']

end

end BernoulliShift
