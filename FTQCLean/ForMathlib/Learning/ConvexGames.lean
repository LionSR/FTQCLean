/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.ShapleyValue
import Mathlib.Data.Finset.Max

/-!
# Convex games: marginal vectors and the Shapley value lie in the core

A cooperative game `v : Finset N → ℝ` with `v ∅ = 0` is **convex** (supermodular) if
`v (S ∪ T) + v (S ∩ T) ≥ v S + v T`. Its **core** is the set of payoff vectors `x` with
`∑_{i ∈ N} x i = v N` and `∑_{i ∈ S} x i ≥ v S` for every coalition `S`.

* `ConvexGames.marginal_mono`: in a convex game marginal contributions increase along `⊆`.
* `ConvexGames.marginal_mem_core` (**Shapley 1971**): every marginal vector is in the core; in
  particular the core of a convex game is nonempty.
* `ConvexGames.shapley_mem_core`: the Shapley value of a convex game is in the core.

## References

* L. S. Shapley, *Cores of convex games*, Int. J. Game Theory 1 (1971).
-/

open Finset ShapleyValue

namespace ConvexGames

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Supermodularity. -/
def Convex (v : Finset N → ℝ) : Prop := ∀ S T, v S + v T ≤ v (S ∪ T) + v (S ∩ T)

/-- The core of `v`. -/
def Core (v : Finset N → ℝ) (x : N → ℝ) : Prop :=
  ∑ i, x i = v univ ∧ ∀ S : Finset N, v S ≤ ∑ i ∈ S, x i

omit [Fintype N] in
/-- **Increasing marginal contributions.** -/
theorem marginal_mono {v : Finset N → ℝ} (hv : Convex v) {S T : Finset N} (hST : S ⊆ T) {i : N}
    (hi : i ∉ T) : v (insert i S) - v S ≤ v (insert i T) - v T := by
  have h := hv (insert i S) T
  have h1 : insert i S ∪ T = insert i T := by
    rw [insert_union, union_eq_right.mpr hST]
  have h2 : insert i S ∩ T = S := by
    rw [insert_inter_of_notMem hi, inter_eq_left.mpr hST]
  rw [h1, h2] at h
  linarith

/-- **Shapley (1971).** In a convex game with `v ∅ = 0`, every marginal vector is in the core. -/
theorem marginal_mem_core {v : Finset N → ℝ} (hv : Convex v) (h0 : v ∅ = 0) (π : Order N) :
    Core v (marginal v π) := by
  refine ⟨by rw [sum_marginal, h0, sub_zero], fun S => ?_⟩
  induction S using Finset.induction_on_max_value (fun i => π i) with
  | empty => simp [h0]
  | insert a s ha hmax ih =>
    rw [sum_insert ha]
    have hsub : s ⊆ pred π a := fun x hx => by
      simp only [pred, mem_filter, mem_univ, true_and]
      exact lt_of_le_of_ne (hmax x hx) fun h => ha (π.injective h ▸ hx)
    have hnot : a ∉ pred π a := by simp [pred]
    have := marginal_mono hv hsub hnot
    have hm : marginal v π a = v (insert a (pred π a)) - v (pred π a) := rfl
    linarith

/-- The core of a convex game is nonempty. -/
theorem core_nonempty {v : Finset N → ℝ} (hv : Convex v) (h0 : v ∅ = 0) : ∃ x, Core v x :=
  ⟨_, marginal_mem_core hv h0 (Fintype.equivFin N)⟩

/-- **The Shapley value of a convex game lies in the core.** -/
theorem shapley_mem_core {v : Finset N → ℝ} (hv : Convex v) (h0 : v ∅ = 0) :
    Core v (shapley v) := by
  refine ⟨by rw [efficiency, h0, sub_zero], fun S => ?_⟩
  have hpos := card_order_pos (N := N)
  simp only [shapley, ← sum_div]
  rw [le_div_iff₀ hpos, sum_comm]
  calc v S * Fintype.card (Order N) = ∑ _π : Order N, v S := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ π : Order N, ∑ i ∈ S, marginal v π i :=
        sum_le_sum fun π _ => (marginal_mem_core hv h0 π).2 S

end ConvexGames
