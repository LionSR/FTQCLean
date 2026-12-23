/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.ConvexGames
import FTQCLean.ForMathlib.LinearAlgebra.LPDuality

/-!
# The Bondareva–Shapley theorem

A family of weights `λ S ≥ 0` on coalitions is **balanced** if every player's coalitions carry
total weight one: `∑_{S ∋ i} λ S = 1`. A game `v` is **balanced** if `∑ λ S v S ≤ v N` for every
balanced family.

* `BondarevaShapley.balanced_of_core`: a game with nonempty core is balanced.
* `BondarevaShapley.core_of_balanced`: a balanced game has nonempty core, by strong LP duality
  for `min ∑ x i` subject to `∑_{i ∈ S} x i ≥ v S`.
* `BondarevaShapley.core_nonempty_iff` (Bondareva 1963, Shapley 1967).

## References

* O. N. Bondareva, *Some applications of linear programming methods to the theory of
  cooperative games*, Problemy Kibernet. 10 (1963).
* L. S. Shapley, *On balanced sets and cores*, Naval Res. Logist. Quart. 14 (1967).
-/

open Finset ConvexGames

namespace BondarevaShapley

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A balanced family of coalition weights. -/
def IsBalanced (lam : Finset N → ℝ) : Prop :=
  (∀ S, 0 ≤ lam S) ∧ ∀ i, ∑ S ∈ univ.filter (fun S : Finset N => i ∈ S), lam S = 1

/-- A balanced game. -/
def Balanced (v : Finset N → ℝ) : Prop :=
  ∀ lam, IsBalanced lam → ∑ S, lam S * v S ≤ v univ

theorem sum_filter_mem (lam : Finset N → ℝ) (i : N) :
    ∑ S ∈ univ.filter (fun S : Finset N => i ∈ S), lam S =
      ∑ S, lam S * (if i ∈ S then 1 else 0) := by
  rw [sum_filter]; exact sum_congr rfl fun S _ => by split_ifs <;> simp

theorem sum_mem_eq (S : Finset N) (x : N → ℝ) :
    ∑ i ∈ S, x i = ∑ i, x i * (if i ∈ S then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- **A game with nonempty core is balanced.** -/
theorem balanced_of_core {v : Finset N → ℝ} {x : N → ℝ} (hx : Core v x) : Balanced v := by
  intro lam ⟨hlam0, hlam1⟩
  calc ∑ S, lam S * v S ≤ ∑ S, lam S * ∑ i ∈ S, x i :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx.2 S) (hlam0 S)
    _ = ∑ i, x i * ∑ S ∈ univ.filter (fun S : Finset N => i ∈ S), lam S := by
        simp only [sum_mem_eq _ x, sum_filter_mem, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring
    _ = v univ := by simp only [hlam1, mul_one]; exact hx.1

/-- A balanced game satisfies `v ∅ ≤ 0`: weight on `∅` does not affect balancedness. -/
theorem empty_nonpos {v : Finset N → ℝ} (hv : Balanced v) : v ∅ ≤ 0 := by
  have := hv (fun T => (if T = univ then 1 else 0) + (if T = ∅ then 1 else 0))
    ⟨fun T => by positivity, fun i => by
      rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
      simp⟩
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte] at this
  linarith

/-- **A balanced game has nonempty core.** -/
theorem core_of_balanced {v : Finset N → ℝ} (hv : Balanced v) : ∃ x, Core v x := by
  classical
  -- primal: maximise `-∑ x i` subject to `-∑_{i ∈ S} x i ≤ -v S`
  let A : Matrix (Finset N) N ℝ := fun S i => if i ∈ S then -1 else 0
  let b : Finset N → ℝ := fun S => -v S
  let c : N → ℝ := fun _ => -1
  have hrow : ∀ (S : Finset N) (x : N → ℝ), ∑ i, A S i * x i = -∑ i ∈ S, x i := by
    intro S x
    simp only [A, ite_mul, neg_one_mul, zero_mul]
    rw [sum_ite, sum_const_zero, add_zero, sum_neg_distrib, filter_mem_eq_inter, univ_inter]
  have hcol : ∀ (y : Finset N → ℝ) (i : N), ∑ S, y S * A S i =
      -∑ S ∈ univ.filter (fun S : Finset N => i ∈ S), y S := by
    intro y i
    rw [sum_filter_mem, ← sum_neg_distrib]
    exact sum_congr rfl fun S _ => by simp only [A]; split_ifs <;> simp
  -- both programs are feasible
  set M : ℝ := ∑ S, |v S|
  have hP : ∃ x : N → ℝ, ∀ S, ∑ i, A S i * x i ≤ b S := by
    refine ⟨fun _ => M, fun S => ?_⟩
    rw [hrow]
    simp only [b, sum_const, nsmul_eq_mul, neg_le_neg_iff]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa using empty_nonpos hv
    · have h1 : v S ≤ M := (le_abs_self _).trans
        (single_le_sum (f := fun T => |v T|) (fun T _ => abs_nonneg _) (mem_univ S))
      have h2 : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.2 hS
      have hM : 0 ≤ M := sum_nonneg fun T _ => abs_nonneg _
      nlinarith
  have hD : ∃ y : Finset N → ℝ, 0 ≤ y ∧ ∀ i, ∑ S, y S * A S i = c i := by
    refine ⟨fun S => if S = univ then 1 else 0, fun S => by
      by_cases h : S = univ <;> simp [h], fun i => ?_⟩
    rw [hcol, sum_ite_eq']
    simp [c]
  obtain ⟨x, y, hx, hy, hyA, hobj⟩ := LPDuality.strong_duality A b c hP hD
  have hcore : ∀ S, v S ≤ ∑ i ∈ S, x i := fun S => by
    have := hx S; rw [hrow] at this; simp only [b] at this; linarith
  have hybal : IsBalanced y := by
    refine ⟨hy, fun i => ?_⟩
    have := hyA i
    rw [hcol] at this
    simp only [c, neg_inj] at this
    exact this
  have hsum : ∑ i, x i = ∑ S, y S * v S := by
    simp only [c, b, neg_one_mul, sum_neg_distrib, mul_neg] at hobj
    linarith
  refine ⟨x, le_antisymm ?_ ?_, hcore⟩
  · rw [hsum]; exact hv y hybal
  · simpa using hcore univ

/-- **Bondareva–Shapley.** The core is nonempty iff the game is balanced. -/
theorem core_nonempty_iff (v : Finset N → ℝ) : (∃ x, Core v x) ↔ Balanced v :=
  ⟨fun ⟨_, hx⟩ => balanced_of_core hx, core_of_balanced⟩

end BondarevaShapley
