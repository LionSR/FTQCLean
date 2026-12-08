/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.RateRecursion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted suppression for heterogeneous fault witnesses

Each input has a nonnegative baseline and a natural exponent. A witness consumes the
sum of the exponents of its locations. Thus the relevant lower bound on witness size
is a weighted order, not necessarily its cardinality. A step may use different physical
and logical location types and each level may use different witness families.
-/

open Finset
open scoped BigOperators

namespace FTQCLean

/-- Sum of the monomials associated with a finite family of fault witnesses. -/
def witnessRate {A : Type*} (W : Finset (Finset A)) (p : A → ℝ) : ℝ :=
  ∑ S ∈ W, ∏ a ∈ S, p a

theorem witnessRate_nonneg {A : Type*} (W : Finset (Finset A)) {p : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) : 0 ≤ witnessRate W p :=
  sum_nonneg fun _ _ => prod_nonneg fun a _ => hp a

theorem witnessRate_mono {A : Type*} (W : Finset (Finset A)) {p q : A → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hpq : ∀ a, p a ≤ q a) :
    witnessRate W p ≤ witnessRate W q :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun a _ => hp a) fun a _ => hpq a

private theorem prod_rateProfile {A : Type*} (S : Finset A)
    (base : A → ℝ) (order : A → ℕ) (x : ℝ) (n : ℕ) :
    (∏ a ∈ S, base a * x ^ (order a * n)) =
      (∏ a ∈ S, base a) * x ^ ((∑ a ∈ S, order a) * n) := by
  rw [prod_mul_distrib, Finset.sum_mul, Finset.prod_pow_eq_pow_sum]

/-- Factor the smallest certified order from all the witness monomials.
Order-zero inputs are allowed, but do not help meet the lower bound. -/
theorem witnessRate_le_profile {A : Type*} (W : Finset (Finset A))
    {base p : A → ℝ} (order : A → ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (n d : ℕ) (hbase : ∀ a, 0 ≤ base a) (hp : ∀ a, 0 ≤ p a)
    (hprof : ∀ a, p a ≤ base a * x ^ (order a * n))
    (horder : ∀ S ∈ W, d ≤ ∑ a ∈ S, order a) :
    witnessRate W p ≤ witnessRate W base * x ^ (d * n) := by
  refine (witnessRate_mono W hp hprof).trans ?_
  unfold witnessRate
  rw [sum_mul]
  refine sum_le_sum fun S hS => ?_
  rw [prod_rateProfile]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hx hx₁ (Nat.mul_le_mul_right n (horder S hS)))
    (prod_nonneg fun a _ => hbase a)

/-- Data sufficient for a step from one error-rate profile into another.
The baseline inequality and weighted order can be verified independently.
The structure contains no physical correctness assumption. -/
structure WitnessProfile {A B : Type*} (W : B → Finset (Finset A))
    (baseIn : A → ℝ) (baseOut : B → ℝ) (orderIn : A → ℕ) (orderOut : B → ℕ)
    (growth : ℕ) : Prop where
  baseline : ∀ b, witnessRate (W b) baseIn ≤ baseOut b
  order_le : ∀ b S, S ∈ W b → orderOut b * growth ≤ ∑ a ∈ S, orderIn a

namespace WitnessProfile

/-- A weighted profile certificate turns a witness enumerator bound into
an updated pointwise profile, with no division by small baseline rates. -/
theorem step {A B : Type*} {W : B → Finset (Finset A)}
    {baseIn p : A → ℝ} {baseOut q : B → ℝ}
    {orderIn : A → ℕ} {orderOut : B → ℕ} {growth : ℕ}
    (H : WitnessProfile W baseIn baseOut orderIn orderOut growth)
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ)
    (hbase : ∀ a, 0 ≤ baseIn a) (hp : ∀ a, 0 ≤ p a)
    (hprof : ∀ a, p a ≤ baseIn a * x ^ (orderIn a * n))
    (hstep : ∀ b, q b ≤ witnessRate (W b) p) (b : B) :
    q b ≤ baseOut b * x ^ (orderOut b * (growth * n)) := by
  have he := witnessRate_le_profile (W b) orderIn hx hx₁ n (orderOut b * growth)
    hbase hp hprof (H.order_le b)
  rw [Nat.mul_assoc] at he
  exact (hstep b).trans (he.trans
    (mul_le_mul_of_nonneg_right (H.baseline b) (pow_nonneg hx _)))

/-- Nonstationary rate suppression. Types, baseline profiles, orders and
witnesses can vary with the level. This theorem only needs the rate
inequality at the actual input of each step. -/
theorem levels {A : ℕ → Type*}
    (W : ∀ j, A (j + 1) → Finset (Finset (A j)))
    (base p : ∀ j, A j → ℝ) (order : ∀ j, A j → ℕ)
    (growth : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hbase : ∀ j a, 0 ≤ base j a) (hp : ∀ j a, 0 ≤ p j a)
    (H : ∀ j, WitnessProfile (W j) (base j) (base (j + 1))
      (order j) (order (j + 1)) growth)
    (hzero : ∀ a, p 0 a ≤ base 0 a * x ^ order 0 a)
    (hstep : ∀ j b, p (j + 1) b ≤ witnessRate (W j b) (p j))
    (j : ℕ) (a : A j) : p j a ≤ base j a * x ^ (order j a * growth ^ j) := by
  induction j with
  | zero => simpa using hzero a
  | succ j ih =>
      rw [pow_succ']
      exact (H j).step hx hx₁ (growth ^ j) (hbase j) (hp j) ih (hstep j) a

end WitnessProfile

/-- Only the total baseline of the exposed logical outputs enters the final
union bound, even when their individual rate profiles are different. -/
theorem sum_le_profile {A : Type*} (T : Finset A) {base p : A → ℝ} (order : A → ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (n d : ℕ)
    (hbase : ∀ a ∈ T, 0 ≤ base a)
    (hprof : ∀ a ∈ T, p a ≤ base a * x ^ (order a * n))
    (hd : ∀ a ∈ T, d ≤ order a) :
    ∑ a ∈ T, p a ≤ (∑ a ∈ T, base a) * x ^ (d * n) := by
  rw [sum_mul]
  refine sum_le_sum fun a ha => (hprof a ha).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hx hx₁ (Nat.mul_le_mul_right n (hd a ha))) (hbase a ha)

/-- The ceiling of the base-`b` logarithm is enough for any target at least
one. It also leaves a separate, reusable bound on simulation size. -/
theorem le_pow_natCeil_logb {b z : ℝ} (hb : 1 < b) (hz : 1 ≤ z) :
    z ≤ b ^ ⌈Real.logb b z⌉₊ := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  calc z = b ^ Real.logb b z := (Real.rpow_logb hb₀ hb.ne' hz₀).symm
    _ ≤ b ^ ((⌈Real.logb b z⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
    _ = b ^ ⌈Real.logb b z⌉₊ := Real.rpow_natCast b _

/-- Use a floor of one on the exposure estimate so the depth formula
also handles a circuit with zero total baseline weight. -/
noncomputable def profileDemand (mass x ε : ℝ) : ℝ :=
  max 1 (Real.log (ε / max 1 mass) / Real.log x)

/-- A sufficient accuracy depth for a scaled error profile. -/
theorem mass_mul_pow_le_of_profileDemand {mass x ε : ℝ} {e : ℕ}
    (hx : 0 < x) (hx₁ : x < 1) (hε : 0 < ε)
    (he : profileDemand mass x ε ≤ e) : mass * x ^ e ≤ ε := by
  let M := max 1 mass
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have he' : Real.log (ε / M) / Real.log x ≤ e :=
    (le_max_right _ _).trans he
  have hp := pow_le_of_log_div_log_le hx hx₁ (div_pos hε hM) he'
  calc mass * x ^ e ≤ M * x ^ e :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hx.le _)
    _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hp hM.le
    _ = ε := by field_simp

end FTQCLean
