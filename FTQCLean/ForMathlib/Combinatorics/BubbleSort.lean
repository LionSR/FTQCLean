/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Inversions
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Bubble sort and adjacent transpositions

Let `adj k` be the adjacent transposition of positions `k, k + 1` (the identity when
`k + 1 ≥ n`).

* `BubbleSort.inv_mul_adj_of_lt`, `BubbleSort.inv_mul_adj_of_gt`: swapping two adjacent
  positions changes the number of inversions by exactly one — it removes one at a descent and
  adds one at an ascent;
* `BubbleSort.exists_descent`: every permutation other than the identity has a descent;
* `BubbleSort.inv_le_length`: sorting `σ` by adjacent swaps takes at least `inv σ` swaps;
* `BubbleSort.exists_sort`: bubble sort (swapping descents) uses exactly `inv σ` swaps;
* `BubbleSort.sign_eq`: `sign σ = (-1) ^ inv σ`.

So the number of inversions is the length of `σ` in the Coxeter generators of the symmetric
group, and it is at most `n (n - 1) / 2` (`Inversions.inv_le`).

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 3, §5.2.2.
-/

open Finset Equiv Inversions

namespace BubbleSort

variable {n : ℕ}

/-- The adjacent transposition `(k k+1)`. -/
def adj (k : ℕ) : Perm (Fin n) := if h : k + 1 < n then swap ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

/-- An adjacent swap preserves the order of every pair other than the swapped one. -/
theorem swap_lt_swap {i j a b : Fin n} (hij : j.val = i.val + 1) (hab : a < b)
    (hne : (a, b) ≠ (i, j)) : swap i j a < swap i j b := by
  simp only [ne_eq, Prod.mk.injEq, not_and] at hne
  rw [Fin.lt_def] at hab ⊢
  simp only [swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Inversions other than the pair `(i, j)`. -/
def rest (σ : Perm (Fin n)) (i j : Fin n) : Finset (Fin n × Fin n) :=
  ((pairs n).erase (i, j)).filter fun p => σ p.2 < σ p.1

theorem inv_eq_rest (σ : Perm (Fin n)) {i j : Fin n} (hij : i < j) :
    inv σ = (rest σ i j).card + if σ j < σ i then 1 else 0 := by
  unfold inv invSet rest
  rw [filter_erase]
  split_ifs with h
  · rw [card_erase_add_one]; simp [pairs, hij, h]
  · rw [erase_eq_of_notMem (s := (pairs n).filter fun p => σ p.2 < σ p.1) (a := (i, j))
      (fun hm => h (mem_filter.1 hm).2)]
    simp

theorem mem_rest_mul_swap {τ : Perm (Fin n)} {i j : Fin n} (hij : j.val = i.val + 1)
    {p : Fin n × Fin n} (hp : p ∈ rest τ i j) :
    (swap i j p.1, swap i j p.2) ∈ rest (τ * swap i j) i j := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  unfold rest at hp ⊢
  rw [mem_filter, mem_erase] at hp ⊢
  obtain ⟨⟨hne, hpair⟩, hinv⟩ := hp
  simp only [pairs, mem_filter, mem_univ, true_and] at hpair ⊢
  refine ⟨⟨fun h => ?_, swap_lt_swap hij hpair hne⟩, by simpa using hinv⟩
  simp only [Prod.mk.injEq] at h
  have h1 : p.1 = j := by simpa using congrArg (swap i j) h.1
  have h2 : p.2 = i := by simpa using congrArg (swap i j) h.2
  rw [h1, h2] at hpair
  exact hlt.not_gt hpair

theorem card_rest_mul_swap (σ : Perm (Fin n)) {i j : Fin n} (hij : j.val = i.val + 1) :
    (rest (σ * swap i j) i j).card = (rest σ i j).card := by
  refine card_bij' (fun p _ => (swap i j p.1, swap i j p.2))
    (fun p _ => (swap i j p.1, swap i j p.2)) (fun p hp => ?_) (fun p hp => ?_)
    (fun p _ => by simp) fun p _ => by simp
  · have := mem_rest_mul_swap hij hp
    rwa [mul_assoc, swap_mul_self, mul_one] at this
  · exact mem_rest_mul_swap hij hp

/-- Swapping a descent removes exactly one inversion. -/
theorem inv_mul_swap_of_lt (σ : Perm (Fin n)) {i j : Fin n} (hij : j.val = i.val + 1)
    (h : σ j < σ i) : inv (σ * swap i j) + 1 = inv σ := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  rw [inv_eq_rest σ hlt, inv_eq_rest _ hlt, card_rest_mul_swap σ hij]
  simp [h, h.not_gt]

/-- Swapping an ascent adds exactly one inversion. -/
theorem inv_mul_swap_of_gt (σ : Perm (Fin n)) {i j : Fin n} (hij : j.val = i.val + 1)
    (h : σ i < σ j) : inv (σ * swap i j) = inv σ + 1 := by
  have hlt : i < j := by rw [Fin.lt_def]; omega
  rw [inv_eq_rest σ hlt, inv_eq_rest _ hlt, card_rest_mul_swap σ hij]
  simp [h, h.not_gt]

theorem inv_le_inv_mul_adj (σ : Perm (Fin n)) (k : ℕ) : inv σ ≤ inv (σ * adj k) + 1 := by
  unfold adj
  split_ifs with hk
  · rcases lt_or_gt_of_ne (show σ ⟨k + 1, hk⟩ ≠ σ ⟨k, by omega⟩ from
      fun h => by simpa [Fin.ext_iff] using σ.injective h) with h | h
    · rw [inv_mul_swap_of_lt σ rfl h]
    · rw [inv_mul_swap_of_gt σ rfl h]; omega
  · simp

/-- **Lower bound**: sorting by adjacent swaps needs at least `inv σ` of them. -/
theorem inv_le_length (σ : Perm (Fin n)) (L : List ℕ) (h : σ * (L.map adj).prod = 1) :
    inv σ ≤ L.length := by
  induction L generalizing σ with
  | nil => simp at h; simp [h, inv_one]
  | cons k L ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc] at h
    have := ih _ h
    have := inv_le_inv_mul_adj σ k
    simp only [List.length_cons]
    omega

/-- A permutation without descents is the identity. -/
theorem exists_descent {σ : Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ k, ∃ hk : k + 1 < n, σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩ := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  apply hσ
  obtain _ | m := n
  · exact Subsingleton.elim _ _
  have hmono : StrictMono σ := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h := hcon i.val (by omega)
    refine lt_of_le_of_ne h fun he => ?_
    have := σ.injective he
    simp [Fin.ext_iff] at this
  have hinv : StrictMono σ.symm := by
    intro a b hab
    by_contra h
    have := hmono.monotone (not_lt.1 h)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact absurd hab (not_lt.2 this)
  ext x
  have h1 : x ≤ σ x := hmono.le_apply
  have h2 : x ≤ σ.symm x := hinv.le_apply
  have h3 := hmono.monotone h2
  rw [Equiv.apply_symm_apply] at h3
  simp [le_antisymm h3 h1]

/-- **Bubble sort**: `σ` is sorted by exactly `inv σ` adjacent swaps. -/
theorem exists_sort (σ : Perm (Fin n)) :
    ∃ L : List ℕ, L.length = inv σ ∧ σ * (L.map adj).prod = 1 := by
  induction h : inv σ using Nat.strong_induction_on generalizing σ with
  | _ m ih =>
    by_cases hσ : σ = 1
    · subst hσ; rw [inv_one] at h; subst h; exact ⟨[], rfl, by simp⟩
    obtain ⟨k, hk, hd⟩ := exists_descent hσ
    have hstep := inv_mul_swap_of_lt σ (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl hd
    have hadj : σ * adj k = σ * swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
      simp only [adj, hk, ↓reduceDIte]
    obtain ⟨L, hL, hprod⟩ := ih (inv (σ * adj k)) (by rw [hadj]; omega) (σ * adj k) rfl
    rw [hadj] at hL
    refine ⟨k :: L, by simp only [List.length_cons]; omega, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hprod]

/-- **Coxeter length**: `inv σ` is the least number of adjacent swaps sorting `σ`. -/
theorem inv_eq_min (σ : Perm (Fin n)) :
    (∃ L : List ℕ, L.length = inv σ ∧ σ * (L.map adj).prod = 1) ∧
      ∀ L : List ℕ, σ * (L.map adj).prod = 1 → inv σ ≤ L.length :=
  ⟨exists_sort σ, inv_le_length σ⟩

/-- **The sign of a permutation** is `(-1)^(number of inversions)`. -/
theorem sign_eq (σ : Perm (Fin n)) : Perm.sign σ = (-1) ^ inv σ := by
  induction h : inv σ using Nat.strong_induction_on generalizing σ with
  | _ m ih =>
    by_cases hσ : σ = 1
    · subst hσ; rw [inv_one] at h; subst h; simp
    obtain ⟨k, hk, hd⟩ := exists_descent hσ
    have hstep := inv_mul_swap_of_lt σ (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl hd
    have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
    have := ih _ (by omega) (σ * swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) rfl
    rw [Perm.sign_mul, Perm.sign_swap hne] at this
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hm' : inv (σ * swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) = m' := by omega
    rw [hm'] at this
    rw [pow_succ, ← this, mul_assoc]
    simp

end BubbleSort
