/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.MeanInequalities

/-!
# The comparison-sorting lower bound

A comparison algorithm on `n` items is a binary decision tree whose internal nodes compare the
items at positions `i` and `j` and whose leaves output a permutation. Feeding it the input
ordering `σ` (item `i` has rank `σ i`), it **sorts** if it outputs `σ⁻¹` for every `σ`.

* `SortingLowerBound.card_outs_le`: a tree of height `h` has at most `2^h` leaves.
* `SortingLowerBound.factorial_le`: a sorting tree has height `h` with `n! ≤ 2^h`; hence
  `log₂ n! ≤ h` (`SortingLowerBound.log_factorial_le`), i.e. `Ω(n log n)` comparisons in the
  worst case.
* `SortingLowerBound.kraft`: `∑_σ 2^{-depth(σ)} ≤ 1` for any tree whose output determines the
  input.
* `SortingLowerBound.average`: the **average** number of comparisons satisfies
  `2^{(∑_σ depth σ) / n!} ≥ n!`; that is, `log₂ n!` comparisons are needed on average too.

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 3, §5.3.1.
-/

open Finset Equiv

namespace SortingLowerBound

/-- Comparison decision trees on `n` items. -/
inductive Tree (n : ℕ) where
  | leaf : Perm (Fin n) → Tree n
  | node : Fin n → Fin n → Tree n → Tree n → Tree n

variable {n : ℕ}

/-- Run the tree on the input ordering `σ`. -/
def eval : Tree n → Perm (Fin n) → Perm (Fin n)
  | .leaf o, _ => o
  | .node i j l r, σ => if σ i < σ j then eval l σ else eval r σ

/-- Number of comparisons made on input `σ`. -/
def depth : Tree n → Perm (Fin n) → ℕ
  | .leaf _, _ => 0
  | .node i j l r, σ => (if σ i < σ j then depth l σ else depth r σ) + 1

/-- Worst-case number of comparisons. -/
def height : Tree n → ℕ
  | .leaf _ => 0
  | .node _ _ l r => max (height l) (height r) + 1

/-- The outputs at the leaves. -/
def outs : Tree n → Finset (Perm (Fin n))
  | .leaf o => {o}
  | .node _ _ l r => outs l ∪ outs r

/-- The tree sorts. -/
def Sorts (t : Tree n) : Prop := ∀ σ, eval t σ = σ⁻¹

theorem eval_mem (t : Tree n) (σ : Perm (Fin n)) : eval t σ ∈ outs t := by
  induction t with
  | leaf o => simp [eval, outs]
  | node i j l r ihl ihr =>
    simp only [eval, outs]
    split_ifs
    · exact mem_union_left _ ihl
    · exact mem_union_right _ ihr

theorem card_outs_le (t : Tree n) : (outs t).card ≤ 2 ^ height t := by
  induction t with
  | leaf o => simp [outs, height]
  | node i j l r ihl ihr =>
    simp only [outs, height]
    calc (outs l ∪ outs r).card ≤ (outs l).card + (outs r).card := card_union_le _ _
      _ ≤ 2 ^ max (height l) (height r) + 2 ^ max (height l) (height r) :=
          add_le_add (ihl.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)))
            (ihr.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
      _ = 2 ^ (max (height l) (height r) + 1) := by ring

/-- A tree whose output determines its input has at least `n!` leaves. -/
theorem factorial_le_of_injective {t : Tree n} (h : Function.Injective (eval t)) :
    n.factorial ≤ 2 ^ height t := by
  calc n.factorial = (univ : Finset (Perm (Fin n))).card := by
        rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    _ = (univ.image (eval t)).card := (card_image_of_injective _ h).symm
    _ ≤ (outs t).card := card_le_card fun o ho => by
        obtain ⟨σ, -, rfl⟩ := mem_image.1 ho
        exact eval_mem t σ
    _ ≤ 2 ^ height t := card_outs_le t

theorem injective_of_sorts {t : Tree n} (h : Sorts t) : Function.Injective (eval t) :=
  fun σ τ hστ => inv_injective (by rw [← h σ, ← h τ, hστ])

/-- **The sorting lower bound**: `n! ≤ 2^h`. -/
theorem factorial_le {t : Tree n} (h : Sorts t) : n.factorial ≤ 2 ^ height t :=
  factorial_le_of_injective (injective_of_sorts h)

/-- `⌊log₂ n!⌋ ≤ h`. -/
theorem log_factorial_le {t : Tree n} (h : Sorts t) : Nat.log 2 n.factorial ≤ height t :=
  calc Nat.log 2 n.factorial ≤ Nat.log 2 (2 ^ height t) := Nat.log_mono_right (factorial_le h)
    _ = height t := Nat.log_pow (by norm_num) _

/-- **Kraft's inequality** for comparison trees. -/
theorem kraft_on (t : Tree n) (S : Finset (Perm (Fin n))) (h : Set.InjOn (eval t) S) :
    ∑ σ ∈ S, (1 / 2 : ℝ) ^ depth t σ ≤ 1 := by
  induction t generalizing S with
  | leaf o =>
    simp only [depth, pow_zero, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
    exact card_le_one.2 fun σ hσ τ hτ => h hσ hτ (by simp [eval])
  | node i j l r ihl ihr =>
    rw [← sum_filter_add_sum_filter_not S (fun σ => σ i < σ j)]
    have hl := ihl (S.filter fun σ => σ i < σ j) fun σ hσ τ hτ hστ => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hσ hτ
      exact h hσ.1 hτ.1 (by simp [eval, hσ.2, hτ.2, hστ])
    have hr := ihr (S.filter fun σ => ¬ σ i < σ j) fun σ hσ τ hτ hστ => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hσ hτ
      exact h hσ.1 hτ.1 (by simp [eval, hσ.2, hτ.2, hστ])
    have e1 : ∑ σ ∈ S.filter (fun σ => σ i < σ j), (1 / 2 : ℝ) ^ depth (.node i j l r) σ =
        (1 / 2) * ∑ σ ∈ S.filter (fun σ => σ i < σ j), (1 / 2 : ℝ) ^ depth l σ := by
      rw [mul_sum]
      exact sum_congr rfl fun σ hσ => by
        simp only [depth, (mem_filter.1 hσ).2, ↓reduceIte, pow_succ]; ring
    have e2 : ∑ σ ∈ S.filter (fun σ => ¬ σ i < σ j), (1 / 2 : ℝ) ^ depth (.node i j l r) σ =
        (1 / 2) * ∑ σ ∈ S.filter (fun σ => ¬ σ i < σ j), (1 / 2 : ℝ) ^ depth r σ := by
      rw [mul_sum]
      exact sum_congr rfl fun σ hσ => by
        simp only [depth, (mem_filter.1 hσ).2, ↓reduceIte, pow_succ]; ring
    rw [e1, e2]
    linarith

theorem kraft {t : Tree n} (h : Function.Injective (eval t)) :
    ∑ σ, (1 / 2 : ℝ) ^ depth t σ ≤ 1 :=
  kraft_on t univ (h.injOn)

/-- **Average-case lower bound**: `n! ≤ 2^{(∑_σ depth σ) / n!}`, i.e. the average number of
comparisons is at least `log₂ n!`. -/
theorem average {t : Tree n} (h : Function.Injective (eval t)) :
    (n.factorial : ℝ) ≤ (2 : ℝ) ^ ((∑ σ, (depth t σ : ℝ)) / n.factorial) := by
  set N : ℝ := (n.factorial : ℝ)
  have hN : 0 < N := by positivity
  have hcard : (Fintype.card (Perm (Fin n)) : ℝ) = N := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have amgm := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun _ : Perm (Fin n) => 1 / N)
    (fun σ => (1 / 2 : ℝ) ^ depth t σ) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; field_simp) (fun _ _ => by positivity)
  have lhs : ∏ σ, ((1 / 2 : ℝ) ^ depth t σ) ^ (1 / N) =
      (1 / 2 : ℝ) ^ ((∑ σ, (depth t σ : ℝ)) / N) := by
    rw [sum_div, Real.rpow_sum_of_pos (by norm_num)]
    refine prod_congr rfl fun σ _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div]
  have rhs : ∑ σ, 1 / N * (1 / 2 : ℝ) ^ depth t σ ≤ 1 / N := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right (by positivity) (kraft h))
  have key := (lhs ▸ amgm).trans rhs
  rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
    one_div_le_one_div (by positivity) hN] at key
  exact key

end SortingLowerBound
