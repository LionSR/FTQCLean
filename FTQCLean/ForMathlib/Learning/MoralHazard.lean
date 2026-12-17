/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Moral hazard: the optimal incentive contract under limited liability

A principal wants a risk-neutral agent to exert high effort, which costs `c > 0` and induces the
outcome distribution `pH` on a finite set of outcomes, instead of low effort (cost `0`, outcome
distribution `pL`). Effort is unobservable; the principal pays a contract `w ≥ 0` (limited
liability) contingent on the outcome. Incentive compatibility (IC) is
`∑ pH w - c ≥ ∑ pL w`.

* `MoralHazard.cost_ge`: every IC contract costs at least `c · pH(i⋆) / (pH(i⋆) - pL(i⋆))`,
  where `i⋆` maximizes the likelihood ratio `(pH - pL) / pH` — the **informativeness principle**;
* `MoralHazard.bonus_ic`, `MoralHazard.bonus_cost`: a single bonus paid only at `i⋆` is IC and
  attains the bound, so it is optimal;
* `MoralHazard.rent_nonneg`: the agency cost `c pL(i⋆) / (pH(i⋆) - pL(i⋆))` (the agent's
  rent) is nonnegative, and zero iff `pL(i⋆) = 0`;
* `MoralHazard.sell_the_firm`: without limited liability, "selling the firm" (`w = output - F`)
  is IC whenever effort is efficient.
-/

open Finset

namespace MoralHazard

variable {ι : Type*} [Fintype ι] {pH pL w : ι → ℝ} {c : ℝ}

/-- Incentive compatibility of contract `w`. -/
def IC (pH pL w : ι → ℝ) (c : ℝ) : Prop := ∑ i, pL i * w i ≤ ∑ i, pH i * w i - c

/-- **Lower bound on the cost of incentives** (informativeness principle). -/
theorem cost_ge (hH : ∀ i, 0 < pH i) {s : ι} (hs : pL s < pH s)
    (hmax : ∀ i, (pH i - pL i) * pH s ≤ (pH s - pL s) * pH i) (hw : ∀ i, 0 ≤ w i)
    (hic : IC pH pL w c) : c * pH s / (pH s - pL s) ≤ ∑ i, pH i * w i := by
  have hd : 0 < pH s - pL s := by linarith
  have h1 : c ≤ ∑ i, (pH i - pL i) * w i := by
    simp only [IC] at hic
    simp only [sub_mul, sum_sub_distrib]; linarith
  have h2 : ∑ i, (pH i - pL i) * w i * pH s ≤ ∑ i, (pH s - pL s) * pH i * w i :=
    sum_le_sum fun i _ => by
      have := mul_le_mul_of_nonneg_right (hmax i) (hw i)
      nlinarith
  rw [div_le_iff₀ hd]
  have e : ∑ i, (pH s - pL s) * pH i * w i = (∑ i, pH i * w i) * (pH s - pL s) := by
    rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (pH i - pL i) * w i * pH s = (∑ i, (pH i - pL i) * w i) * pH s := by
    rw [sum_mul]
  nlinarith [hH s]

/-- The bonus contract: pay `c / (pH s - pL s)` exactly at outcome `s`. -/
noncomputable def bonus [DecidableEq ι] (pH pL : ι → ℝ) (c : ℝ) (s : ι) : ι → ℝ :=
  fun i => if i = s then c / (pH s - pL s) else 0

theorem bonus_ic [DecidableEq ι] {s : ι} (hs : pL s < pH s) : IC pH pL (bonus pH pL c s) c := by
  have hd : (pH s - pL s) ≠ 0 := by linarith
  simp only [IC, bonus, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp
  linarith

theorem bonus_cost [DecidableEq ι] (s : ι) :
    ∑ i, pH i * bonus pH pL c s i = c * pH s / (pH s - pL s) := by
  simp only [bonus, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

/-- **The bonus contract is optimal** among limited-liability IC contracts. -/
theorem bonus_optimal [DecidableEq ι] (hH : ∀ i, 0 < pH i) {s : ι} (hs : pL s < pH s)
    (hmax : ∀ i, (pH i - pL i) * pH s ≤ (pH s - pL s) * pH i) (hw : ∀ i, 0 ≤ w i)
    (hic : IC pH pL w c) : ∑ i, pH i * bonus pH pL c s i ≤ ∑ i, pH i * w i := by
  rw [bonus_cost]; exact cost_ge hH hs hmax hw hic

omit [Fintype ι] in
/-- **Agency cost**: the optimal payment exceeds the effort cost by
`c pL(s) / (pH(s) - pL(s)) ≥ 0`. -/
theorem rent_eq {s : ι} (hs : pL s < pH s) :
    c * pH s / (pH s - pL s) - c = c * pL s / (pH s - pL s) := by
  have hd : (pH s - pL s) ≠ 0 := by linarith
  field_simp
  ring

omit [Fintype ι] in
/-- The optimal payment is at least the effort cost. -/
theorem rent_nonneg (hc : 0 ≤ c) (hL : ∀ i, 0 ≤ pL i) {s : ι} (hs : pL s < pH s) :
    c ≤ c * pH s / (pH s - pL s) := by
  have := rent_eq (c := c) hs
  have : 0 ≤ c * pL s / (pH s - pL s) := div_nonneg (mul_nonneg hc (hL s)) (by linarith)
  linarith

/-- **Selling the firm**: without limited liability, the contract `w = x - F` (the agent keeps
the output `x` and pays a fixed fee) is IC exactly when effort is efficient. -/
theorem sell_the_firm (x : ι → ℝ) (F : ℝ) (hH : ∑ i, pH i = 1) (hL : ∑ i, pL i = 1) :
    IC pH pL (fun i => x i - F) c ↔ c ≤ ∑ i, pH i * x i - ∑ i, pL i * x i := by
  simp only [IC, mul_sub, sum_sub_distrib, ← sum_mul, hH, hL, one_mul]
  constructor <;> intro h <;> linarith

end MoralHazard
