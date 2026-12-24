/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Field.Rat

/-!
# Fisher's inequality

**Theorem** (`Fisher.card_le_card_blocks`). Let `B` be a family of subsets ("blocks") of a set `X`
of `v ≥ 2` points, none equal to `X`, such that every two distinct points lie in exactly `λ ≥ 1`
common blocks. Then there are at least as many blocks as points: `v ≤ |B|`.

Blocks may have different sizes; for a `2`-`(v, k, λ)` design with `k < v` this is Fisher's
inequality `b ≥ v`, and it applies to Steiner systems `S(2, k, v)` and to the lines of a
projective or affine plane.

**Proof.** The rows of the incidence matrix, `N_x = ([x ∈ b])_{b ∈ B} ∈ ℚ^B`, are linearly
independent (`Fisher.linearIndependent_rows`). If `∑ g_x N_x = 0`, then

`0 = ∑_b (∑_x g_x [x ∈ b])² = ∑_x (r_x - λ) g_x² + λ (∑_x g_x)²`,

where `r_x` is the number of blocks through `x`. Each `r_x > λ` (`Fisher.lt_card_filter_mem`):
the `λ` blocks through `x` and any `y ≠ x` are among the `r_x` blocks through `x`, and if
`r_x = λ` every block through `x` would contain every point. So all `g_x = 0`, and `v` linearly
independent vectors in `ℚ^B` force `v ≤ |B|`.

## References

* R. A. Fisher, *An examination of the different possible solutions of a problem in incomplete
  blocks*, Ann. Eugenics 10 (1940).
* R. C. Bose, *A note on Fisher's inequality for balanced incomplete block designs*, Ann. Math.
  Statist. 20 (1949).
* K. N. Majumdar, *On some theorems in combinatorics relating to incomplete block designs*, Ann.
  Math. Statist. 24 (1953).
-/

open Finset

namespace Fisher

variable {X : Type*} [Fintype X] [DecidableEq X] {B : Finset (Finset X)} {lam : ℕ}

/-- **Every point lies in more than `λ` blocks.** -/
theorem lt_card_filter_mem (hv : 2 ≤ Fintype.card X) (hlam : 1 ≤ lam)
    (hpair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = lam) (hB : univ ∉ B)
    (x : X) : lam < #(B.filter fun b => x ∈ b) := by
  obtain ⟨y₀, hy₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
  have hsub : ∀ y, (B.filter fun b => x ∈ b ∧ y ∈ b) ⊆ B.filter fun b => x ∈ b := by
    intro y b hb
    simp only [mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  by_contra hle
  push Not at hle
  have heq : ∀ y, y ≠ x → (B.filter fun b => x ∈ b ∧ y ∈ b) = B.filter fun b => x ∈ b :=
    fun y hy => eq_of_subset_of_card_le (hsub y) (by rw [hpair x y (Ne.symm hy)]; exact hle)
  obtain ⟨b, hb⟩ : (B.filter fun b => x ∈ b ∧ y₀ ∈ b).Nonempty := by
    rw [← card_pos, hpair x y₀ (Ne.symm hy₀)]
    omega
  have hbB := (mem_filter.1 hb).1
  have hxb := (mem_filter.1 hb).2.1
  have : b = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = x
    · rw [hy]
      exact hxb
    · have : b ∈ B.filter fun b => x ∈ b ∧ y ∈ b := by
        rw [heq y hy]
        exact mem_filter.2 ⟨hbB, hxb⟩
      exact (mem_filter.1 this).2.2
  exact hB (this ▸ hbB)

/-- The row of the incidence matrix at `x`. -/
def row (B : Finset (Finset X)) (x : X) : B → ℚ := fun b => if x ∈ b.val then 1 else 0

/-- **The quadratic form of the incidence matrix.** -/
theorem sum_sq_eq (hpair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = lam)
    (g : X → ℚ) :
    ∑ b ∈ B, (∑ x, g x * if x ∈ b then 1 else 0) ^ 2 =
      ∑ x, ((#(B.filter fun b => x ∈ b) : ℚ) - lam) * g x ^ 2 + lam * (∑ x, g x) ^ 2 := by
  have hM : ∀ x y, (#(B.filter fun b => x ∈ b ∧ y ∈ b) : ℚ) =
      lam + if x = y then (#(B.filter fun b => x ∈ b) : ℚ) - lam else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy, hpair x y hxy]
  calc ∑ b ∈ B, (∑ x, g x * if x ∈ b then 1 else 0) ^ 2
      = ∑ x, ∑ y, g x * g y * (#(B.filter fun b => x ∈ b ∧ y ∈ b) : ℚ) := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        by_cases hx : x ∈ b <;> by_cases hy : y ∈ b <;> simp [hx, hy]
    _ = _ := by
        simp_rw [hM, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ,
          ite_true]
        rw [sq, sum_mul_sum, mul_sum]
        simp_rw [mul_sum]
        rw [add_comm]
        congr 1
        · refine sum_congr rfl fun x _ => ?_
          ring
        · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          ring

/-- **The rows of the incidence matrix are linearly independent.** -/
theorem linearIndependent_rows (hv : 2 ≤ Fintype.card X) (hlam : 1 ≤ lam)
    (hpair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = lam) (hB : univ ∉ B) :
    LinearIndependent ℚ (row B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hb : ∀ b ∈ B, ∑ x, g x * (if x ∈ b then 1 else 0) = 0 := by
    intro b hbB
    have := congrFun hg ⟨b, hbB⟩
    simpa [row, Finset.sum_apply] using this
  have h0 := sum_sq_eq hpair g
  rw [sum_eq_zero fun b hbB => by rw [hb b hbB]; ring] at h0
  have hr : ∀ x, (0 : ℚ) < (#(B.filter fun b => x ∈ b) : ℚ) - lam := by
    intro x
    have := lt_card_filter_mem hv hlam hpair hB x
    rw [sub_pos]
    exact_mod_cast this
  have hnn : ∀ x ∈ (univ : Finset X), 0 ≤ ((#(B.filter fun b => x ∈ b) : ℚ) - lam) * g x ^ 2 :=
    fun x _ => mul_nonneg (hr x).le (sq_nonneg _)
  have hlamsq : 0 ≤ (lam : ℚ) * (∑ x, g x) ^ 2 := by positivity
  have hsum0 : ∑ x, ((#(B.filter fun b => x ∈ b) : ℚ) - lam) * g x ^ 2 = 0 := by
    have := sum_nonneg hnn
    linarith
  intro x
  have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum0 x (mem_univ x)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hr x).ne'
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h

/-- **Fisher's inequality:** at least as many blocks as points. -/
theorem card_le_card_blocks (hv : 2 ≤ Fintype.card X) (hlam : 1 ≤ lam)
    (hpair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = lam) (hB : univ ∉ B) :
    Fintype.card X ≤ #B := by
  have := (linearIndependent_rows hv hlam hpair hB).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- **Fisher's inequality for `2`-designs:** a `2`-`(v, k, λ)` design with `λ ≥ 1` and `k < v` has
at least `v` blocks. -/
theorem card_le_of_design {k : ℕ} (hv : 2 ≤ Fintype.card X) (hlam : 1 ≤ lam)
    (hk : ∀ b ∈ B, #b = k) (hkv : k < Fintype.card X)
    (hpair : ∀ x y, x ≠ y → #(B.filter fun b => x ∈ b ∧ y ∈ b) = lam) :
    Fintype.card X ≤ #B := by
  refine card_le_card_blocks hv hlam hpair fun h => ?_
  have := hk _ h
  rw [card_univ] at this
  omega

end Fisher
