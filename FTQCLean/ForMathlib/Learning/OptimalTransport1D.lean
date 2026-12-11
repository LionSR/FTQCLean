/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal transport on the line

Two empirical measures with `n` equally weighted atoms `x₁, …, xₙ` and `y₁, …, yₙ` are coupled
by a permutation `σ`, at cost `∑ᵢ c(xᵢ - y_{σ(i)})`.

* `OptimalTransport1D.monge` (**Monge property**): for convex `c`, `x₁ ≤ x₂` and `y₁ ≤ y₂`,
  `c(x₁ - y₁) + c(x₂ - y₂) ≤ c(x₁ - y₂) + c(x₂ - y₁)`: uncrossing a matching never hurts.
* `OptimalTransport1D.sq_cost_le` (**sorted matching is optimal**): if `x` and `y` are
  similarly ordered, the identity coupling minimizes the quadratic cost
  `∑ (xᵢ - y_{σ(i)})²` over all permutations, so `W₂²` between the empirical measures is the
  cost of matching order statistics. The proof is the rearrangement inequality.
* `OptimalTransport1D.sq_cost_sub`: the excess cost of `σ` is `2 ∑ xᵢ (yᵢ - y_{σ(i)})`.

## References

* C. Villani, *Topics in Optimal Transportation*, AMS (2003), §2.2.
* G. Monge, *Mémoire sur la théorie des déblais et des remblais* (1781).
* A. J. Hoffman, *On simple linear programming problems*, Proc. Sympos. Pure Math. 7 (1963).
-/

open Finset

namespace OptimalTransport1D

/-- **A convex function lies below its chord.** -/
theorem le_chord {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) {a u b : ℝ} (hau : a ≤ u)
    (hub : u ≤ b) : (b - a) * c u ≤ (b - u) * c a + (u - a) * c b := by
  rcases hau.eq_or_lt with h | h
  · subst h; nlinarith
  have hba : 0 < b - a := by linarith
  have key := hc.2 (Set.mem_univ a) (Set.mem_univ b) (div_nonneg (sub_nonneg.2 hub) hba.le)
    (div_nonneg (sub_nonneg.2 hau) hba.le) (by field_simp; ring)
  have hu : ((b - u) / (b - a)) • a + ((u - a) / (b - a)) • b = u := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hu, smul_eq_mul, smul_eq_mul] at key
  have := mul_le_mul_of_nonneg_left key hba.le
  calc (b - a) * c u ≤ (b - a) * ((b - u) / (b - a) * c a + (u - a) / (b - a) * c b) := this
    _ = (b - u) * c a + (u - a) * c b := by field_simp

/-- **The Monge property of convex costs.** -/
theorem monge {c : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ c) {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) : c (x₁ - y₁) + c (x₂ - y₂) ≤ c (x₁ - y₂) + c (x₂ - y₁) := by
  set a := x₁ - y₂
  set b := x₂ - y₁
  rcases (show a ≤ b by simp only [a, b]; linarith).eq_or_lt with h | h
  · have h1 : x₁ - y₁ = a := by simp only [a, b] at h ⊢; linarith
    have h2 : x₂ - y₂ = a := by simp only [a, b] at h ⊢; linarith
    rw [h1, h2, ← h]
  have hba : 0 < b - a := by linarith
  have e1 := le_chord hc (show a ≤ x₁ - y₁ by simp only [a]; linarith)
    (show x₁ - y₁ ≤ b by simp only [b]; linarith)
  have e2 := le_chord hc (show a ≤ x₂ - y₂ by simp only [a]; linarith)
    (show x₂ - y₂ ≤ b by simp only [b]; linarith)
  have hsum : (b - (x₁ - y₁)) + (b - (x₂ - y₂)) = b - a := by simp only [a, b]; ring
  have hsum' : (x₁ - y₁ - a) + (x₂ - y₂ - a) = b - a := by simp only [a, b]; ring
  have : (b - a) * (c (x₁ - y₁) + c (x₂ - y₂)) ≤ (b - a) * (c a + c b) := by
    nlinarith
  exact le_of_mul_le_mul_left this hba

variable {n : ℕ}

/-- The quadratic transport cost of the coupling `σ`. -/
def sqCost (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := ∑ i, (x i - y (σ i)) ^ 2

/-- The excess cost of a coupling over the identity. -/
theorem sq_cost_sub (x y : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sqCost x y σ - sqCost x y 1 = 2 * ∑ i, x i * (y i - y (σ i)) := by
  have h : ∑ i, y (σ i) ^ 2 = ∑ i, y i ^ 2 := Equiv.sum_comp σ (fun i => y i ^ 2)
  simp only [sqCost, Equiv.Perm.coe_one, id, sub_sq, sum_add_distrib, sum_sub_distrib, h,
    mul_sub, mul_sum]
  ring_nf

/-- **The sorted (monotone) coupling is optimal for the quadratic cost.** -/
theorem sq_cost_le {x y : Fin n → ℝ} (hxy : Monovary x y) (σ : Equiv.Perm (Fin n)) :
    sqCost x y 1 ≤ sqCost x y σ := by
  have h := sq_cost_sub x y σ
  have hr := hxy.sum_mul_comp_perm_le_sum_mul (σ := σ)
  have : 0 ≤ ∑ i, x i * (y i - y (σ i)) := by
    simp only [mul_sub, sum_sub_distrib]; linarith
  linarith

end OptimalTransport1D
