/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Surjections and Stirling numbers of the second kind

Mathlib defines the Stirling numbers of the second kind `S(n, k)` by the recurrence
`S(n+1, k+1) = (k+1) S(n, k+1) + S(n, k)`. Here they are tied to their combinatorial meaning.

**Theorem** (`SurjectionCount.card_surj`). The number of surjections `Fin n → Fin k` is
`k! S(n, k)`.

**Proof.** Induction on `n`. A surjection `f : Fin (n+1) → Fin (k+1)` with `f (last) = c` is
determined by its restriction `g` to `Fin n`, which must hit every value other than `c`. Either
`g` is surjective, or `g` misses exactly `c`, in which case `g = c.succAbove ∘ h` for a surjection
`h : Fin n → Fin k`. So there are `(k+1) (surj(n, k+1) + surj(n, k))` surjections, matching the
recurrence for `k! S(n, k)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, 2nd ed., Cambridge University Press (2012),
  §1.9 (the twelvefold way).
-/

open Finset

namespace SurjectionCount

/-- The surjections `Fin n → Fin k`. -/
def surj (n k : ℕ) : Finset (Fin n → Fin k) := univ.filter Function.Surjective

lemma mem_surj {n k : ℕ} {f : Fin n → Fin k} : f ∈ surj n k ↔ Function.Surjective f := by
  simp [surj]

/-- Restrictions missing exactly `c` correspond to surjections onto `Fin k`. -/
theorem card_miss (n k : ℕ) (c : Fin (k + 1)) :
    #(univ.filter fun g : Fin n → Fin (k + 1) => (∀ i, g i ≠ c) ∧ ∀ y, y ≠ c → ∃ i, g i = y) =
      #(surj n k) := by
  symm
  refine card_bij (fun h _ => fun i => c.succAbove (h i)) (fun h hh => ?_) (fun h _ h' _ hh' => ?_)
    (fun g hg => ?_)
  · rw [mem_surj] at hh
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun i => Fin.succAbove_ne c (h i), fun y hy => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    obtain ⟨i, hi⟩ := hh j
    exact ⟨i, by rw [hi]⟩
  · funext i
    exact Fin.succAbove_right_injective (congrFun hh' i)
  · simp only [mem_filter, mem_univ, true_and] at hg
    choose h hh using fun i => Fin.exists_succAbove_eq (hg.1 i)
    refine ⟨h, mem_surj.2 fun j => ?_, funext hh⟩
    obtain ⟨i, hi⟩ := hg.2 (c.succAbove j) (Fin.succAbove_ne c j)
    exact ⟨i, Fin.succAbove_right_injective ((hh i).trans hi)⟩

/-- Surjections with `f (last) = c` correspond to restrictions hitting everything but `c`. -/
theorem card_fiber (n k : ℕ) (c : Fin (k + 1)) :
    #((surj (n + 1) (k + 1)).filter fun f => f (Fin.last n) = c) =
      #(univ.filter fun g : Fin n → Fin (k + 1) => ∀ y, y ≠ c → ∃ i, g i = y) := by
  refine card_bij (fun f _ => fun i => f (Fin.castSucc i)) (fun f hf => ?_)
    (fun f hf f' hf' h => ?_) (fun g hg => ?_)
  · simp only [mem_filter, mem_surj] at hf
    simp only [mem_filter, mem_univ, true_and]
    intro y hy
    obtain ⟨i, hi⟩ := hf.1 y
    refine Fin.lastCases (fun hl => ?_) (fun j hj => ⟨j, hj⟩) i hi
    exact absurd (hl.symm.trans hf.2) hy
  · simp only [mem_filter] at hf hf'
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun h j) i
    rw [hf.2, hf'.2]
  · simp only [mem_filter, mem_univ, true_and] at hg
    refine ⟨Fin.snoc (α := fun _ => Fin (k + 1)) g c, ?_, funext fun i => Fin.snoc_castSucc ..⟩
    simp only [mem_filter, mem_surj, Fin.snoc_last, and_true]
    intro y
    by_cases hy : y = c
    · exact ⟨Fin.last n, by rw [Fin.snoc_last, hy]⟩
    · obtain ⟨i, hi⟩ := hg y hy
      exact ⟨Fin.castSucc i, by rw [Fin.snoc_castSucc, hi]⟩

theorem card_hit (n k : ℕ) (c : Fin (k + 1)) :
    #(univ.filter fun g : Fin n → Fin (k + 1) => ∀ y, y ≠ c → ∃ i, g i = y) =
      #(surj n (k + 1)) + #(surj n k) := by
  rw [← card_miss n k c, ← card_filter_add_card_filter_not (p := Function.Surjective)]
  congr 2
  · ext g
    simp only [mem_filter, mem_univ, true_and, mem_surj]
    exact ⟨fun h => h.2, fun h => ⟨fun y _ => h y, h⟩⟩
  · ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hT, hns⟩
      refine ⟨fun i hi => hns fun y => ?_, hT⟩
      by_cases hy : y = c
      · exact ⟨i, hi.trans hy.symm⟩
      · exact hT y hy
    · rintro ⟨hm, hT⟩
      refine ⟨hT, fun hs => ?_⟩
      obtain ⟨i, hi⟩ := hs c
      exact hm i hi

/-- The surjection recurrence. -/
theorem card_surj_succ (n k : ℕ) :
    #(surj (n + 1) (k + 1)) = (k + 1) * (#(surj n (k + 1)) + #(surj n k)) := by
  rw [card_eq_sum_card_fiberwise (f := fun f => f (Fin.last n)) (t := univ)
    (fun _ _ => mem_univ _)]
  simp only [card_fiber, card_hit, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_id]

/-- **The number of surjections `Fin n → Fin k` is `k! S(n, k)`.** -/
theorem card_surj (n k : ℕ) : #(surj n k) = k.factorial * Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_zero, Nat.factorial_zero, mul_one, card_eq_one]
      exact ⟨finZeroElim, eq_singleton_iff_unique_mem.2 ⟨mem_surj.2 fun y => y.elim0,
        fun _ _ => funext fun i => i.elim0⟩⟩
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, card_eq_zero]
      refine eq_empty_of_forall_notMem fun f hf => ?_
      obtain ⟨i, _⟩ := mem_surj.1 hf 0
      exact i.elim0
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.stirlingSecond_succ_zero, mul_zero, card_eq_zero]
      refine eq_empty_of_forall_notMem fun f _ => ?_
      exact (f 0).elim0
    | succ k =>
      rw [card_surj_succ, ih, ih, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring

/-- Counting all maps by the size of their image: `k ^ n = ∑ⱼ C(k, j) · #surj(n, j)`. -/
theorem pow_eq_sum (n k : ℕ) :
    k ^ n = ∑ j ∈ range (n + 1), k.choose j * #(surj n j) := by
  rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  refine sum_congr rfl fun j _ => ?_
  rw [card_surj, Nat.descFactorial_eq_factorial_mul_choose]
  ring

end SurjectionCount
