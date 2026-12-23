/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field

/-!
# Selfish routing: the price of anarchy with affine latencies is `4/3`

A nonatomic routing game has edges `E` with affine latencies `ℓ_e(x) = a_e x + b_e`
(`a_e, b_e ≥ 0`) and a set `F` of feasible edge flows. The social cost of a flow is
`C(f) = ∑_e ℓ_e(f_e) f_e`. A **Wardrop equilibrium** (all traffic uses shortest paths) is
characterised by the variational inequality `∑_e ℓ_e(f_e) f_e ≤ ∑_e ℓ_e(f_e) g_e` for all
feasible `g` (`SelfishRouting.IsWardrop`).

* `SelfishRouting.pigou_ineq`: `ℓ(x) y ≤ ℓ(y) y + a x² / 4` for affine `ℓ`.
* `SelfishRouting.price_of_anarchy` (**Roughgarden–Tardos 2002**): every Wardrop equilibrium
  has `C(f) ≤ 4/3 · C(g)` for every feasible flow `g`.
* `SelfishRouting.pigou_tight`: Pigou's two-link network (`ℓ₁ = 1`, `ℓ₂(x) = x`, one unit of
  traffic) attains the ratio `4/3`.

## References

* A. C. Pigou, *The Economics of Welfare*, 1920.
* J. G. Wardrop, *Some theoretical aspects of road traffic research*, Proc. Inst. Civil Eng.
  (1952).
* T. Roughgarden, É. Tardos, *How bad is selfish routing?*, J. ACM 49 (2002).
-/

open Finset

namespace SelfishRouting

variable {E : Type*} [Fintype E]

/-- Social cost `∑_e (a_e f_e + b_e) f_e`. -/
def cost (a b : E → ℝ) (f : E → ℝ) : ℝ := ∑ e, (a e * f e + b e) * f e

/-- Wardrop equilibrium, in variational-inequality form. -/
structure IsWardrop (a b : E → ℝ) (F : Set (E → ℝ)) (f : E → ℝ) : Prop where
  mem : f ∈ F
  vi : ∀ g ∈ F, ∑ e, (a e * f e + b e) * f e ≤ ∑ e, (a e * f e + b e) * g e

omit [Fintype E] in
/-- **Pigou's inequality** for affine latencies. -/
theorem pigou_ineq (a b x y : ℝ) (ha : 0 ≤ a) :
    (a * x + b) * y ≤ (a * y + b) * y + a * x ^ 2 / 4 := by
  nlinarith [mul_nonneg ha (sq_nonneg (x / 2 - y))]

/-- **Price of anarchy `4/3`** for nonatomic routing with affine latencies. -/
theorem price_of_anarchy (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    {F : Set (E → ℝ)} (hF : ∀ f ∈ F, ∀ e, 0 ≤ f e) {f : E → ℝ} (hf : IsWardrop a b F f)
    {g : E → ℝ} (hg : g ∈ F) : cost a b f ≤ 4 / 3 * cost a b g := by
  have h1 := hf.vi g hg
  have h2 : ∑ e, (a e * f e + b e) * g e ≤ cost a b g + ∑ e, a e * f e ^ 2 / 4 := by
    rw [cost, ← sum_add_distrib]
    exact sum_le_sum fun e _ => pigou_ineq _ _ _ _ (ha e)
  have h3 : ∑ e, a e * f e ^ 2 / 4 ≤ cost a b f / 4 := by
    rw [cost, sum_div]
    refine sum_le_sum fun e _ => ?_
    have := mul_nonneg (hb e) (hF f hf.mem e)
    nlinarith
  have hc : cost a b f = ∑ e, (a e * f e + b e) * f e := rfl
  linarith

section Pigou

/-- Pigou's network: link `0` has constant latency `1`, link `1` has latency `x`. -/
def pa : Fin 2 → ℝ := ![0, 1]

/-- Constant terms of Pigou's latencies. -/
def pb : Fin 2 → ℝ := ![1, 0]

/-- One unit of traffic split over the two links. -/
def pF : Set (Fin 2 → ℝ) := {f | (∀ e, 0 ≤ f e) ∧ f 0 + f 1 = 1}

/-- Routing everything on the variable link is a Wardrop equilibrium. -/
theorem pigou_wardrop : IsWardrop pa pb pF ![0, 1] := by
  refine ⟨?_, fun g hg => ?_⟩
  · refine ⟨fun e => ?_, ?_⟩
    · fin_cases e <;> simp
    · simp
  · simp only [Fin.sum_univ_two, pa, pb, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hg.2]

/-- **Tightness**: in Pigou's network the equilibrium costs `1` while splitting evenly costs
`3/4`. -/
theorem pigou_tight : cost pa pb ![0, 1] = 4 / 3 * cost pa pb ![1 / 2, 1 / 2] := by
  simp only [cost, Fin.sum_univ_two, pa, pb]
  norm_num

end Pigou

end SelfishRouting
