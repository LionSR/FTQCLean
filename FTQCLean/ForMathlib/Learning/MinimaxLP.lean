/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Minimax
import FTQCLean.ForMathlib.LinearAlgebra.LPDuality

/-!
# Optimal strategies in zero-sum games via LP duality

`FTQCLean.ForMathlib.Learning.Minimax` proves `sup lower = inf upper` for payoffs in `[0, 1]`
via multiplicative weights. Here we prove the stronger exact statement for an arbitrary real
payoff matrix: **optimal strategies exist**.

The row player's problem is the linear program `min t` subject to `∑ᵢ pᵢ Aᵢⱼ ≤ t` for all `j`,
`p ≥ 0`, `∑ p = 1`. Its dual variables on the constraints `∑ᵢ pᵢ Aᵢⱼ ≤ t` form a mixed strategy
`q` of the column player guaranteeing at least `t`; strong LP duality makes the two values equal.

* `MinimaxLP.exists_optimal`: there are mixed strategies `p`, `q` with `upper p = lower q`.
* `MinimaxLP.exists_saddle`: a value `v` with `colPay p j ≤ v ≤ rowPay q i` for all `i`, `j`.
* `MinimaxLP.upper_ge`, `MinimaxLP.lower_le`: `p` and `q` are optimal.
-/

open Finset Minimax

namespace MinimaxLP

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ)

/-- Constraint matrix of the row player's LP. Variables: `Sum.inl i` is `p i` and `Sum.inr ()`
is `t`. Constraints: `∑ᵢ pᵢ Aᵢⱼ - t ≤ 0`, `-pᵢ ≤ 0`, `∑ p ≤ 1`, `-∑ p ≤ -1`. -/
def M [DecidableEq ι] : Matrix (κ ⊕ ι ⊕ Unit ⊕ Unit) (ι ⊕ Unit) ℝ
  | Sum.inl j, Sum.inl i => A i j
  | Sum.inl _, Sum.inr _ => -1
  | Sum.inr (Sum.inl i'), Sum.inl i => if i' = i then -1 else 0
  | Sum.inr (Sum.inl _), Sum.inr _ => 0
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 1
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr _ => 0
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => -1
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr _ => 0

/-- Right-hand side of the row player's LP. -/
def b : κ ⊕ ι ⊕ Unit ⊕ Unit → ℝ
  | Sum.inr (Sum.inr (Sum.inl _)) => 1
  | Sum.inr (Sum.inr (Sum.inr _)) => -1
  | _ => 0

/-- Objective `max -t`. -/
def c : ι ⊕ Unit → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => -1

/-- **Existence of optimal strategies** (von Neumann). -/
theorem exists_optimal :
    ∃ p q, IsDist p ∧ IsDist q ∧ upper A p = lower A q := by
  classical
  have hP : ∃ x : ι ⊕ Unit → ℝ, ∀ r, ∑ v, M A r v * x v ≤ b (κ := κ) r := by
    set p : ι → ℝ := fun _ => (1 : ℝ) / Fintype.card ι
    have hp : IsDist p := isDist_unif
    refine ⟨Sum.elim p (fun _ => upper A p), fun r => ?_⟩
    rcases r with j | i | _ | _
    · have := le_sup' (colPay A p) (mem_univ j)
      simp only [colPay] at this
      simp only [M, b, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      simp only [upper, colPay] at *
      linarith [show ∑ i, A i j * p i = ∑ i, p i * A i j from sum_congr rfl fun _ _ => mul_comm _ _]
    · simp [M, b, Fintype.sum_sum_type, hp.1 i]
    · simp [M, b, Fintype.sum_sum_type, hp.2]
    · simp [M, b, Fintype.sum_sum_type, hp.2]
  have hD : ∃ y : κ ⊕ ι ⊕ Unit ⊕ Unit → ℝ, 0 ≤ y ∧ ∀ v, ∑ r, y r * M A r v = c v := by
    obtain ⟨j₀⟩ := ‹Nonempty κ›
    set K : ℝ := ∑ i, |A i j₀|
    have hK : ∀ i, 0 ≤ A i j₀ + K := fun i => by
      have := single_le_sum (f := fun i => |A i j₀|) (fun i _ => abs_nonneg _) (mem_univ i)
      linarith [neg_abs_le (A i j₀)]
    refine ⟨Sum.elim (fun j => if j = j₀ then 1 else 0)
      (Sum.elim (fun i => A i j₀ + K) (Sum.elim (fun _ => K) (fun _ => 0))), fun r => ?_,
      fun v => ?_⟩
    · rcases r with j | i | _ | _
      · by_cases h : j = j₀ <;> simp [h]
      · simpa using hK i
      · simpa [K] using sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (A i j₀)
      · simp
    · rcases v with i | _
      · simp [M, c, Fintype.sum_sum_type, mul_ite, K]
      · simp [M, c, Fintype.sum_sum_type]
  obtain ⟨x, y, hx, hy, hyA, hobj⟩ := LPDuality.strong_duality (M A) b c hP hD
  set p : ι → ℝ := fun i => x (Sum.inl i)
  set q : κ → ℝ := fun j => y (Sum.inl j)
  set t := x (Sum.inr ())
  set u := y (Sum.inr (Sum.inr (Sum.inl ())))
  set w := y (Sum.inr (Sum.inr (Sum.inr ())))
  have hp : IsDist p := by
    refine ⟨fun i => ?_, ?_⟩
    · have := hx (Sum.inr (Sum.inl i))
      simp only [M, Fintype.sum_sum_type, ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
        ↓reduceIte, univ_unique, PUnit.default_eq_unit, sum_const_zero, add_zero, b,
        Left.neg_nonpos_iff] at this
      exact this
    · have h1 := hx (Sum.inr (Sum.inr (Sum.inl ())))
      have h2 := hx (Sum.inr (Sum.inr (Sum.inr ())))
      simp only [M, Fintype.sum_sum_type, one_mul, univ_unique, PUnit.default_eq_unit, zero_mul,
        sum_const_zero, add_zero, b, neg_mul, sum_neg_distrib, neg_le_neg_iff] at h1 h2
      change ∑ i, x (Sum.inl i) = 1
      linarith
  have hq : IsDist q := by
    refine ⟨fun j => hy (Sum.inl j), ?_⟩
    have := hyA (Sum.inr ())
    simp only [M, Fintype.sum_sum_type, mul_neg, mul_one, sum_neg_distrib, mul_zero, sum_const_zero,
      univ_unique, PUnit.default_eq_unit, add_zero, c, neg_inj] at this
    exact this
  have hobj' : -t = u - w := by
    simp only [c, Fintype.sum_sum_type, zero_mul, sum_const_zero, univ_unique,
      PUnit.default_eq_unit, neg_mul, one_mul, sum_neg_distrib, sum_singleton, zero_add, b,
      mul_zero, mul_one, mul_neg] at hobj
    linarith
  have hup : upper A p ≤ t := sup'_le _ _ fun j _ => by
    have := hx (Sum.inl j)
    simp only [M, Fintype.sum_sum_type, univ_unique, PUnit.default_eq_unit, neg_mul, one_mul,
      sum_neg_distrib, sum_singleton, b, add_neg_le_iff_le_add, zero_add] at this
    simp only [colPay, p]
    linarith [show ∑ i, x (Sum.inl i) * A i j = ∑ i, A i j * x (Sum.inl i) from
      sum_congr rfl fun _ _ => mul_comm _ _]
  have hlow : t ≤ lower A q := le_inf' _ _ fun i _ => by
    have := hyA (Sum.inl i)
    have hs := hy (Sum.inr (Sum.inl i))
    simp only [M, Fintype.sum_sum_type, mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte, univ_unique, PUnit.default_eq_unit, sum_singleton, sum_neg_distrib, c] at this
    simp only [rowPay, q]
    simp only [Pi.zero_apply] at hs
    linarith [show ∑ j, A i j * y (Sum.inl j) = ∑ j, y (Sum.inl j) * A i j from
      sum_congr rfl fun _ _ => mul_comm _ _]
  exact ⟨p, q, hp, hq, le_antisymm (hup.trans hlow) (lower_le_upper A hp hq)⟩

/-- **Saddle point.** Some value `v` and mixed strategies `p`, `q` satisfy
`colPay p j ≤ v ≤ rowPay q i` for all pure strategies `i`, `j`. -/
theorem exists_saddle :
    ∃ p q v, IsDist p ∧ IsDist q ∧ (∀ j, colPay A p j ≤ v) ∧ ∀ i, v ≤ rowPay A q i := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_optimal A
  exact ⟨p, q, upper A p, hp, hq, fun j => le_sup' _ (mem_univ j),
    fun i => h ▸ inf'_le _ (mem_univ i)⟩

/-- The row strategy of `exists_optimal` is optimal: no mixed strategy has a smaller ceiling. -/
theorem upper_ge {p q : _} (hq : IsDist q) (h : upper A p = lower A q) {p' : ι → ℝ}
    (hp' : IsDist p') : upper A p ≤ upper A p' :=
  h ▸ lower_le_upper A hp' hq

/-- The column strategy of `exists_optimal` is optimal: no mixed strategy has a larger floor. -/
theorem lower_le {p q : _} (hp : IsDist p) (h : upper A p = lower A q) {q' : κ → ℝ}
    (hq' : IsDist q') : lower A q' ≤ lower A q :=
  h ▸ lower_le_upper A hp hq'

end MinimaxLP
