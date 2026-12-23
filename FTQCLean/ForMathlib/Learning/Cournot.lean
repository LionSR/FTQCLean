/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Cournot oligopoly

`n` firms (indexed by a finite type `ι`) choose quantities `qᵢ ≥ 0` of a homogeneous good with
linear inverse demand `P(Q) = a - b Q` (`b > 0`) and constant marginal cost `c < a`. Firm `i`
earns `(P(Q) - c) qᵢ` where `Q = ∑ qⱼ`.

* `Cournot.isNE_star`: every firm producing `q* = (a - c) / ((n + 1) b)` is a Nash equilibrium.
* `Cournot.eq_star_of_isNE`: it is the **unique** Nash equilibrium. Completing the square shows
  each firm's best response is `max 0 ((a - c - b Q₋ᵢ) / (2 b))`; the producing firms all satisfy
  `b qᵢ = a - c - b Q`, and some firm must produce.
* `Cournot.price_star`: the equilibrium price is `(a + n c) / (n + 1)`.
* `Cournot.tendsto_price`: as `n → ∞` the equilibrium price tends to marginal cost (the
  competitive limit).

## References

* A. A. Cournot, *Recherches sur les principes mathématiques de la théorie des richesses* (1838).
-/

open Finset Filter Topology

namespace Cournot

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ℝ)

/-- Profit of firm `i`. -/
def profit (q : ι → ℝ) (i : ι) : ℝ := (a - b * ∑ j, q j - c) * q i

/-- A Nash equilibrium in nonnegative quantities. -/
def IsNE (q : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ ∀ i x, 0 ≤ x → profit a b c (Function.update q i x) i ≤ profit a b c q i

/-- The equilibrium quantity. -/
noncomputable def qstar : ℝ := (a - c) / ((Fintype.card ι + 1) * b)

omit [Fintype ι] in
theorem sum_update [Fintype ι] (q : ι → ℝ) (i : ι) (x : ℝ) :
    ∑ j, Function.update q i x j = ∑ j, q j - q i + x := by
  rw [sum_update_of_mem (mem_univ i), ← add_sum_erase univ q (mem_univ i), sdiff_singleton_eq_erase]
  ring

theorem profit_update (q : ι → ℝ) (i : ι) (x : ℝ) :
    profit a b c (Function.update q i x) i = (a - c - b * (∑ j, q j - q i) - b * x) * x := by
  simp only [profit, sum_update, Function.update_self]; ring

variable {a b c}

/-- **The symmetric profile `q*` is a Nash equilibrium.** -/
theorem isNE_star (hb : 0 < b) (hc : c < a) : IsNE a b c (fun _ : ι => qstar (ι := ι) a b c) := by
  set q := qstar (ι := ι) a b c
  have hq : q * (((Fintype.card ι : ℝ) + 1) * b) = a - c := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun _ => div_nonneg (by linarith) (by positivity), fun i x _ => ?_⟩
  rw [profit_update]
  simp only [profit, sum_const, card_univ, nsmul_eq_mul]
  have h1 : q * (((Fintype.card ι : ℝ) + 1) * b) * q = (a - c) * q := by rw [hq]
  have h2 : q * (((Fintype.card ι : ℝ) + 1) * b) * x = (a - c) * x := by rw [hq]
  nlinarith [mul_nonneg hb.le (sq_nonneg (x - q))]

/-- **Uniqueness of the Cournot equilibrium.** -/
theorem eq_star_of_isNE [Nonempty ι] (hb : 0 < b) (hc : c < a) {q : ι → ℝ}
    (hq : IsNE a b c q) : q = fun _ : ι => qstar (ι := ι) a b c := by
  obtain ⟨h0, hNE⟩ := hq
  set Q := ∑ j, q j
  set D := a - c - b * Q
  -- each firm either produces `D / b` or produces nothing while `D ≤ 0`
  have key : ∀ i, b * q i = D ∨ (q i = 0 ∧ D ≤ 0) := by
    intro i
    set A := a - c - b * (Q - q i)
    have hAD : A = D + b * q i := by simp only [A, D]; ring
    have hp : profit a b c q i = (A - b * q i) * q i := by simp only [profit, A, Q]; ring
    by_cases hA : 0 < A
    · left
      have := hNE i (A / (2 * b)) (by positivity)
      rw [profit_update, hp] at this
      have e : (A - b * (A / (2 * b))) * (A / (2 * b)) = A ^ 2 / (4 * b) := by field_simp; ring
      change (A - b * (A / (2 * b))) * (A / (2 * b)) ≤ _ at this
      rw [e, div_le_iff₀ (by positivity)] at this
      have hsq : (A - 2 * b * q i) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
      linarith
    · right
      have := hNE i 0 le_rfl
      rw [profit_update, hp] at this
      have hqi : q i = 0 := by
        have : b * q i ^ 2 ≤ 0 := by nlinarith [h0 i]
        have : q i ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rw [hqi, mul_zero, add_zero] at hAD
      exact ⟨hqi, by linarith⟩
  have hD : 0 < D := by
    by_contra hD
    push Not at hD
    have hz : ∀ i, q i = 0 := fun i => by
      rcases key i with h | h
      · have := h0 i; nlinarith
      · exact h.1
    have hQ : Q = 0 := sum_eq_zero fun i _ => hz i
    simp only [D, hQ, mul_zero, sub_zero] at hD
    linarith
  have hall : ∀ i, b * q i = D := fun i => (key i).resolve_right fun h => by linarith [h.2]
  have hQ : b * Q = Fintype.card ι * D := by
    simp only [Q, mul_sum, hall, sum_const, card_univ, nsmul_eq_mul]
  funext i
  simp only [qstar]
  rw [eq_div_iff (by positivity)]
  have := hall i
  simp only [D] at this hQ ⊢
  nlinarith

omit [DecidableEq ι] in
/-- The equilibrium price `a - b n q* = (a + n c) / (n + 1)`. -/
theorem price_star (hb : 0 < b) :
    a - b * (Fintype.card ι * qstar (ι := ι) a b c) = (a + Fintype.card ι * c) /
      (Fintype.card ι + 1) := by
  simp only [qstar]
  field_simp
  ring

/-- **Competitive limit.** As the number of firms grows, the Cournot price tends to the
marginal cost. -/
theorem tendsto_price (a c : ℝ) :
    Tendsto (fun n : ℕ => (a + n * c) / (n + 1)) atTop (𝓝 c) := by
  have h : (fun n : ℕ => (a + n * c) / (n + 1)) = fun n : ℕ => c + (a - c) / (n + 1) := by
    funext n
    field_simp
    ring
  rw [h]
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (a - c)).const_add c
  rw [mul_zero, add_zero] at this
  exact this.congr fun n => by rw [mul_one_div]

end Cournot
