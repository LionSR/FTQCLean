/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum

/-!
# The error-rate recursion `q ↦ c * q ^ (t + 1)`

One level of a concatenated fault-tolerant simulation replaces the error rate `q` by at most
`c * q ^ (t + 1)`, where `t` is the number of faults a gadget tolerates and `c` counts the
malignant sets of `t + 1` locations. This file contains the real analysis of the iteration of
that map, with no reference to circuits.

Writing `θ = c * p ^ t` for the normalized rate, the `l`-th iterate is `p * θ ^ G l` with
`G l = ∑ j < l, (t + 1) ^ j`, and the normalized rate of the iterate is `θ ^ ((t + 1) ^ l)`:
below the threshold `θ < 1` the rate decays doubly exponentially in `l` when `t ≥ 1`. For `t = 1`
this is the closed form `p_T * (p / p_T) ^ (2 ^ l)` with `p_T = 1 / c`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3.2
(eqs. (14.54)-(14.58)) and Section 14.2.3 (eq. (14.33)).

## Main statements

* `iterate_mul_pow`: the closed form of the iterates of `q ↦ c * q ^ (t + 1)`.
* `mul_iterate_mul_pow_pow`: the normalized rate is raised to the power `(t + 1) ^ l`.
* `iterate_sq_eq`: the case `t = 1` in the form of Gottesman, eq. (14.57).
* `iterate_le_mul_pow`: the same bound for any map dominated by `c * q ^ (t + 1)` on `[0, p]`.
* `tendsto_pow_sum_range_pow`: decay to zero below the threshold.
* `pow_le_of_log_div_log_le`: the number of levels that reaches a target (eq. (14.58)).
* `sum_range_pow_mul_le`: the geometric-sum bound behind repeated attempts (eq. (14.33)).
* `mul_pow_lt_one_iff_lt_rpow`: the threshold `c * p ^ t < 1` as `p < c ^ (-1 / t)`.
* `pow_natCeil_logb_le`: `B ^ ⌈log_b x⌉ ≤ B * x ^ log_b B`, the polylogarithmic overhead.
-/

open Finset

/-- The exponent `G l = ∑ j < l, (t + 1) ^ j` satisfies `t * G l + 1 = (t + 1) ^ l`. -/
theorem mul_sum_range_pow_add_one (t l : ℕ) :
    t * ∑ j ∈ range l, (t + 1) ^ j + 1 = (t + 1) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The exponent `G l = ∑ j < l, (t + 1) ^ j` is at least `l`. -/
theorem le_sum_range_pow (t l : ℕ) : l ≤ ∑ j ∈ range l, (t + 1) ^ j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    exact Nat.add_le_add ih (Nat.one_le_pow _ _ (Nat.succ_pos t))

/-- The recursion of the exponent: `G (l + 1) = (t + 1) * G l + 1`. -/
theorem sum_range_succ_pow (t l : ℕ) :
    ∑ j ∈ range (l + 1), (t + 1) ^ j = (t + 1) * ∑ j ∈ range l, (t + 1) ^ j + 1 := by
  rw [sum_range_succ', mul_sum]
  simp [pow_succ, mul_comm]

/-- Closed form of the iterates of `q ↦ c * q ^ (t + 1)`: the `l`-th iterate at `p` is
`p * (c * p ^ t) ^ G l` with `G l = ∑ j < l, (t + 1) ^ j` (Gottesman, eqs. (14.55)-(14.57),
p. 271, for general `t`). -/
theorem iterate_mul_pow (c : ℝ) (t : ℕ) (p : ℝ) (l : ℕ) :
    (fun q : ℝ => c * q ^ (t + 1))^[l] p = p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j := by
  induction l generalizing p with
  | zero => simp
  | succ l ih =>
    have h1 : c * (c * p ^ (t + 1)) ^ t = (c * p ^ t) ^ (t + 1) := by ring
    rw [Function.iterate_succ_apply, ih, h1, sum_range_succ_pow, ← pow_mul]
    ring

/-- The normalized rate `c * q ^ t` of the `l`-th iterate of `q ↦ c * q ^ (t + 1)` is the
normalized rate of the starting point raised to the power `(t + 1) ^ l`: doubly exponential
decay below the threshold (Gottesman, eq. (14.57), p. 271, for general `t`). -/
theorem mul_iterate_mul_pow_pow (c : ℝ) (t : ℕ) (p : ℝ) (l : ℕ) :
    c * ((fun q : ℝ => c * q ^ (t + 1))^[l] p) ^ t = (c * p ^ t) ^ ((t + 1) ^ l) := by
  rw [iterate_mul_pow, ← mul_sum_range_pow_add_one t l, mul_pow, ← pow_mul, pow_succ, pow_mul']
  ring

/-- The case `t = 1`: with threshold `p_T = 1 / c` the `l`-th iterate of `q ↦ c * q ^ 2` at `p`
is `p_T * (p / p_T) ^ (2 ^ l)` (Gottesman, eq. (14.57), p. 271). -/
theorem iterate_sq_eq {c : ℝ} (hc : c ≠ 0) (p : ℝ) (l : ℕ) :
    (fun q : ℝ => c * q ^ 2)^[l] p = (c * p) ^ (2 ^ l) / c := by
  have h := mul_iterate_mul_pow_pow c 1 p l
  simp only [pow_one, Nat.reduceAdd] at h
  rw [← h, mul_div_cancel_left₀ _ hc]

/-- A map dominated by `q ↦ c * q ^ (t + 1)` on `[0, p]`, with normalized rate `c * p ^ t ≤ 1`,
has iterates at `p` bounded by the closed form of `iterate_mul_pow`. Only the values of the map
on `[0, p]` matter, so the bound applies to the enumerator of malignant sets of a level
reduction, which is dominated by its leading term only below a fixed rate (Gottesman,
Theorem 14.7, p. 273, in corrected form). -/
theorem iterate_le_mul_pow {f : ℝ → ℝ} {c : ℝ} {t : ℕ} (hc : 0 ≤ c) :
    ∀ (l : ℕ) {p : ℝ}, 0 ≤ p → c * p ^ t ≤ 1 → (∀ q, 0 ≤ q → q ≤ p → 0 ≤ f q) →
      (∀ q, 0 ≤ q → q ≤ p → f q ≤ c * q ^ (t + 1)) →
      0 ≤ f^[l] p ∧ f^[l] p ≤ p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j := by
  intro l
  induction l with
  | zero => intro p hp _ _ _; simp [hp]
  | succ l ih =>
    intro p hp hθ hf0 hf
    have hθ0 : 0 ≤ c * p ^ t := mul_nonneg hc (pow_nonneg hp t)
    have hfp0 : 0 ≤ f p := hf0 p hp le_rfl
    have hfp : f p ≤ p * (c * p ^ t) := (hf p hp le_rfl).trans_eq (by ring)
    have hfp' : f p ≤ p := hfp.trans (mul_le_of_le_one_right hp hθ)
    have hθ' : c * f p ^ t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfp0 hfp' t) hc).trans hθ
    obtain ⟨h0, h1⟩ := ih hfp0 hθ' (fun q hq hq' => hf0 q hq (hq'.trans hfp'))
      (fun q hq hq' => hf q hq (hq'.trans hfp'))
    rw [Function.iterate_succ_apply]
    refine ⟨h0, h1.trans ?_⟩
    have h2 : c * f p ^ t ≤ (c * p ^ t) ^ (t + 1) :=
      calc c * f p ^ t ≤ c * (p * (c * p ^ t)) ^ t :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfp0 hfp t) hc
        _ = (c * p ^ t) ^ (t + 1) := by ring
    calc f p * (c * f p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j
        ≤ p * (c * p ^ t) * ((c * p ^ t) ^ (t + 1)) ^ ∑ j ∈ range l, (t + 1) ^ j := by
          gcongr
      _ = p * (c * p ^ t) ^ ∑ j ∈ range (l + 1), (t + 1) ^ j := by
          rw [sum_range_succ_pow, ← pow_mul]
          ring

/-- Below the threshold the correction factor `θ ^ G l` of the iterated rate tends to zero. -/
theorem tendsto_pow_sum_range_pow {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (t : ℕ) :
    Filter.Tendsto (fun l : ℕ => θ ^ ∑ j ∈ range l, (t + 1) ^ j) Filter.atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
    (Filter.tendsto_atTop_mono (le_sum_range_pow t) Filter.tendsto_id)

/-- The number of steps after which a power of `x ∈ (0, 1)` falls below `δ`: it suffices that
the exponent be at least `log δ / log x` (Gottesman, eq. (14.58), p. 272, where the exponent is
`2 ^ l` and the ratio is written `log (T p_T / ε) / log (p_T / p)`). -/
theorem pow_le_of_log_div_log_le {x δ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) {n : ℕ}
    (h : Real.log δ / Real.log x ≤ n) : x ^ n ≤ δ := by
  have hlog : Real.log x < 0 := Real.log_neg hx0 hx1
  rw [div_le_iff_of_neg hlog] at h
  rw [← Real.log_le_log_iff (pow_pos hx0 n) hδ, Real.log_pow]
  exact h

/-- Geometric-sum bound for repeated attempts: if one attempt fails undetected with weight at
most `P` and is rejected with weight at most `Q < 1`, then the failure of `m` successive
attempts, the first accepted one being used, has weight at most `P / (1 - Q)`
(Gottesman, eq. (14.33), p. 260; the term `Q ^ m` for the rejection of all attempts is to be
added separately). -/
theorem sum_range_pow_mul_le {P Q : ℝ} (hP : 0 ≤ P) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (m : ℕ) :
    ∑ j ∈ range m, Q ^ j * P ≤ P / (1 - Q) := by
  have h1 : 0 < 1 - Q := sub_pos.mpr hQ1
  rw [← sum_mul, le_div_iff₀ h1, mul_right_comm, geom_sum_mul_neg]
  exact mul_le_of_le_one_left hP (sub_le_self 1 (pow_nonneg hQ0 m))

/-- If the number of levels is the least integer above `log_b x`, the overhead `B ^ l` of `l`
levels is at most `B * x ^ log_b B`: polynomial in `x`, hence polylogarithmic in the size of the
computation when `x` is logarithmic in it (Gottesman, Section 14.3.2, p. 272). -/
theorem pow_natCeil_logb_le {b B x : ℝ} (hb : 1 < b) (hB : 1 ≤ B) (hx : 1 ≤ x) :
    B ^ ⌈Real.logb b x⌉₊ ≤ B * x ^ Real.logb b B := by
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hy : 0 ≤ Real.logb b x := Real.logb_nonneg hb hx
  have h1 : (⌈Real.logb b x⌉₊ : ℝ) ≤ Real.logb b x + 1 := (Nat.ceil_lt_add_one hy).le
  calc B ^ ⌈Real.logb b x⌉₊ = B ^ ((⌈Real.logb b x⌉₊ : ℕ) : ℝ) := (Real.rpow_natCast B _).symm
    _ ≤ B ^ (Real.logb b x + 1) := Real.rpow_le_rpow_of_exponent_le hB h1
    _ = B * B ^ Real.logb b x := by rw [Real.rpow_add hB0, Real.rpow_one, mul_comm]
    _ = B * x ^ Real.logb b B := by
        congr 1
        rw [Real.rpow_def_of_pos hB0, Real.rpow_def_of_pos hx0, Real.logb, Real.logb]
        congr 1
        ring

/-- The condition `c * p ^ t < 1` on the normalized rate says that `p` is below the threshold
`c ^ (-1 / t)`; for `t = 1` the threshold is `1 / c` (Gottesman, eq. (14.54), p. 271, and
Section 15.2, eq. (15.93), for general `t`). -/
theorem mul_pow_lt_one_iff_lt_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) {t : ℕ} (ht : t ≠ 0) :
    c * p ^ t < 1 ↔ p < c ^ (-(1 : ℝ) / t) := by
  have hy : 0 < c ^ (-(1 : ℝ) / t) := Real.rpow_pos_of_pos hc _
  have hyt : (c ^ (-(1 : ℝ) / t)) ^ t = c⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht), Real.rpow_neg_one]
  rw [← pow_lt_pow_iff_left₀ hp hy.le ht, hyt, inv_eq_one_div, lt_div_iff₀' hc]

/-- Sharp upper bound `(1 + p) ^ M - 1 ≤ (M * p) / (1 - M * p)` for `0 ≤ p ≤ 1`, `M * p < 1`. -/
theorem one_add_pow_sub_one_le_div {p : ℝ} (M : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hMp : (M : ℝ) * p < 1) :
    (1 + p) ^ M - 1 ≤ ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
  have h1 : (1 + p) ^ M * (1 - p) ^ M ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - (M : ℝ) * p ≤ (1 - p) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) M
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hpos : 0 < 1 - (M : ℝ) * p := by linarith
  have hle : (1 + p) ^ M ≤ 1 / (1 - (M : ℝ) * p) := by
    rw [le_div_iff₀ hpos]
    calc (1 + p) ^ M * (1 - (M : ℝ) * p) ≤ (1 + p) ^ M * (1 - p) ^ M :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := h1
  have hsub : 1 / (1 - (M : ℝ) * p) - 1 = ((M : ℝ) * p) / (1 - (M : ℝ) * p) := by
    field_simp [hpos.ne']
    ring
  linarith
