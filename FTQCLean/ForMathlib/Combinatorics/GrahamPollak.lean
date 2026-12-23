/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Graham–Pollak theorem

**Theorem** (`GrahamPollak.card_le`, Graham–Pollak 1971). The edges of the complete graph `Kₙ`
cannot be partitioned into fewer than `n - 1` complete bipartite graphs.

We record a decomposition as pairs `(A_k, B_k)` of disjoint vertex sets such that each unordered
pair `{u, v}` of distinct vertices has exactly one `k` with `u ∈ A_k, v ∈ B_k` or
`v ∈ A_k, u ∈ B_k`.

**Proof (Tverberg).** For any `x : V → ℝ`,
`2 ∑_k (∑_{A_k} x)(∑_{B_k} x) = (∑ x)² - ∑ x²` (`GrahamPollak.two_mul_sum_eq`). If there were
fewer than `n - 1` pairs, the `m + 1 < n` linear conditions `∑_{A_k} x = 0`, `∑ x = 0` would have
a nonzero solution, giving `0 = -∑ x²`.

## References

* R. L. Graham and H. O. Pollak, *On embedding graphs in squashed cubes*, Lecture Notes in Math.
  303 (1972).
* H. Tverberg, *On the decomposition of `Kₙ` into complete bipartite graphs*, J. Graph Theory 6
  (1982).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Springer, Ch. 43.
-/

open Finset Module

namespace GrahamPollak

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

/-- The number of bicliques containing the ordered pair `(u, v)` as (left, right). -/
def c (A B : ι → Finset V) (u v : V) : ℕ := #(univ.filter fun k => u ∈ A k ∧ v ∈ B k)

theorem sum_mul_sum_eq (A B : ι → Finset V) (x : V → ℝ) :
    ∑ k, (∑ a ∈ A k, x a) * (∑ b ∈ B k, x b) = ∑ u, ∑ v, (c A B u v : ℝ) * (x u * x v) := by
  have h1 : ∀ k, (∑ a ∈ A k, x a) * (∑ b ∈ B k, x b) =
      ∑ u, ∑ v, (if u ∈ A k ∧ v ∈ B k then x u * x v else 0) := by
    intro k
    have hA : ∑ a ∈ A k, x a = ∑ u, if u ∈ A k then x u else 0 := by
      rw [sum_ite_mem, univ_inter]
    have hB : ∑ b ∈ B k, x b = ∑ v, if v ∈ B k then x v else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [hA, hB, sum_mul_sum]
    simp_rw [ite_zero_mul_ite_zero]
  rw [sum_congr rfl fun k _ => h1 k, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, c]

/-- **Tverberg's identity.** -/
theorem two_mul_sum_eq (A B : ι → Finset V) (hdisj : ∀ k, Disjoint (A k) (B k))
    (hcov : ∀ u v, u ≠ v → c A B u v + c A B v u = 1) (x : V → ℝ) :
    2 * ∑ k, (∑ a ∈ A k, x a) * (∑ b ∈ B k, x b) = (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
  rw [sum_mul_sum_eq]
  have hcc : ∀ u v, (c A B u v : ℝ) + c A B v u = if u = v then 0 else 1 := by
    intro u v
    split_ifs with h
    · subst h
      have : c A B u u = 0 := by
        rw [c, card_eq_zero, filter_eq_empty_iff]
        exact fun k _ h => Finset.disjoint_left.mp (hdisj k) h.1 h.2
      simp [this]
    · exact_mod_cast hcov u v h
  have hsym : ∑ u, ∑ v, (c A B u v : ℝ) * (x u * x v) =
      ∑ u, ∑ v, (c A B v u : ℝ) * (x u * x v) := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  have hsq : (∑ v, x v) ^ 2 = ∑ u, ∑ v, x u * x v := by rw [sq, sum_mul_sum]
  calc 2 * ∑ u, ∑ v, (c A B u v : ℝ) * (x u * x v)
      = ∑ u, ∑ v, ((c A B u v : ℝ) + c A B v u) * (x u * x v) := by
        rw [two_mul]
        nth_rewrite 2 [hsym]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun v _ => by ring
    _ = ∑ u, ∑ v, (if u = v then 0 else x u * x v) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [hcc]; split_ifs <;> ring
    _ = (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
        rw [hsq, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => ?_
        calc ∑ v, (if u = v then 0 else x u * x v)
            = ∑ v, (x u * x v - if u = v then x u * x v else 0) :=
              sum_congr rfl fun v _ => by split_ifs <;> ring
          _ = ∑ v, x u * x v - x u ^ 2 := by
              rw [sum_sub_distrib, sum_ite_eq]
              simp [sq]

/-- **Graham–Pollak.** A decomposition of `Kₙ` into `m` complete bipartite graphs has
`m ≥ n - 1`. -/
theorem card_le (A B : ι → Finset V) (hdisj : ∀ k, Disjoint (A k) (B k))
    (hcov : ∀ u v, u ≠ v → c A B u v + c A B v u = 1) :
    Fintype.card V ≤ Fintype.card ι + 1 := by
  by_contra! hlt
  let Φ : (V → ℝ) →ₗ[ℝ] (Option ι → ℝ) :=
    { toFun := fun x o => Option.elim o (∑ v, x v) fun k => ∑ v ∈ A k, x v
      map_add' := fun x y => by
        funext o; cases o <;> simp [sum_add_distrib]
      map_smul' := fun r x => by
        funext o; cases o <;> simp [mul_sum] }
  have hfin : finrank ℝ (Option ι → ℝ) < finrank ℝ (V → ℝ) := by
    simp only [finrank_fintype_fun_eq_card, Fintype.card_option]
    exact hlt
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt
    (f := Φ) hfin)
  have hsum : ∑ v, x v = 0 := congrFun (LinearMap.mem_ker.mp hx) none
  have hA : ∀ k, ∑ v ∈ A k, x v = 0 := fun k => congrFun (LinearMap.mem_ker.mp hx) (some k)
  have h := two_mul_sum_eq A B hdisj hcov x
  simp only [hA, zero_mul, sum_const_zero, mul_zero, hsum] at h
  have hsq : ∑ v, x v ^ 2 = 0 := by linarith
  apply hx0
  funext v
  have := (sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (x v)).mp hsq v (mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

end GrahamPollak
