/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Gaussian (q-)binomial coefficients

We define the Gaussian binomial coefficient as an inversion generating function over
`k`-subsets of `{0, …, n-1}`:

`[n, k]_q = ∑_{S ⊆ range n, |S| = k} q^{(∑_{i ∈ S} i) - C(k, 2)}`

(the exponent is the number of inversions of the corresponding 0-1 word).

* `choose_two_le_sum` : `C(|S|, 2) ≤ ∑_{i ∈ S} i` for a finset of naturals.
* `qbinom_one` : `[n, k]_1 = C(n, k)`.
* `qbinom_zero_right`, `qbinom_self`, `qbinom_eq_zero_of_lt`.
* `qbinom_succ_succ` : the q-Pascal rule `[n+1, k+1] = q^{n-k} [n, k] + [n, k+1]`.
* `qbinom_succ_succ'` : the other q-Pascal rule `[n+1, k+1] = [n, k] + q^{k+1} [n, k+1]`.
* `qbinom_symm` : `[a + b, a]_q = [a + b, b]_q`.
* `q_binomial_theorem` (Cauchy) : `∏_{i<n} (1 + q^i t) = ∑_{k ≤ n} q^{C(k,2)} [n, k] t^k`.
-/

open Finset

namespace QBinomial

lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

/-- `C(|S|, 2) ≤ ∑_{i ∈ S} i`: distinct naturals sum to at least `0 + 1 + ⋯ + (|S|-1)`. -/
theorem choose_two_le_sum (S : Finset ℕ) : (#S).choose 2 ≤ ∑ i ∈ S, i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem hna, sum_insert hna, choose_two_succ]
    have hcard : #s ≤ a := by
      have : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
      simpa using card_le_card this
    omega

variable {R : Type*} [CommSemiring R]

/-- The Gaussian binomial coefficient `[n, k]_q`. -/
def qbinom (q : R) (n k : ℕ) : R :=
  ∑ S ∈ (range n).powersetCard k, q ^ ((∑ i ∈ S, i) - k.choose 2)

theorem qbinom_one (n k : ℕ) : qbinom (1 : R) n k = n.choose k := by
  simp [qbinom, card_powersetCard]

theorem qbinom_zero_right (q : R) (n : ℕ) : qbinom q n 0 = 1 := by
  simp [qbinom]

theorem qbinom_eq_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : qbinom q n k = 0 := by
  rw [qbinom, powersetCard_eq_empty.mpr (by rw [card_range]; exact h), sum_empty]

theorem qbinom_self (q : R) (n : ℕ) : qbinom q n n = 1 := by
  have h : (range n).powersetCard n = {range n} := by
    simpa using powersetCard_self (range n)
  rw [qbinom, h, sum_singleton, sum_range_id, ← Nat.choose_two_right, Nat.sub_self, pow_zero]

/-- **q-Pascal rule** `[n+1, k+1]_q = q^{n-k} [n, k]_q + [n, k+1]_q`. -/
theorem qbinom_succ_succ (q : R) (n k : ℕ) :
    qbinom q (n + 1) (k + 1) = q ^ (n - k) * qbinom q n k + qbinom q n (k + 1) := by
  have hn : n ∉ range n := by simp
  rw [qbinom, range_add_one, powersetCard_succ_insert hn, sum_union]
  · rw [sum_image]
    · rw [add_comm, qbinom, qbinom, mul_sum]
      congr 1
      refine sum_congr rfl fun S hS => ?_
      rw [mem_powersetCard] at hS
      have hnS : n ∉ S := fun h => hn (hS.1 h)
      have hkn : k ≤ n := by simpa [hS.2] using card_le_card hS.1
      have hle := choose_two_le_sum S
      rw [hS.2] at hle
      rw [sum_insert hnS, ← pow_add, choose_two_succ]
      congr 1
      omega
    · intro S hS T hT hST
      have hnS : n ∉ S := fun h => hn ((mem_powersetCard.mp hS).1 h)
      have hnT : n ∉ T := fun h => hn ((mem_powersetCard.mp hT).1 h)
      simpa [hnS, hnT] using congrArg (fun U => U.erase n) hST
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, _, rfl⟩ := mem_image.mp hS'
    exact hn ((mem_powersetCard.mp hS).1 (mem_insert_self n T))

/-- **First q-Pascal rule** `[n+1, k+1]_q = [n, k]_q + q^{k+1} [n, k+1]_q`. -/
theorem qbinom_succ_succ' (q : R) (n k : ℕ) :
    qbinom q (n + 1) (k + 1) = qbinom q n k + q ^ (k + 1) * qbinom q n (k + 1) := by
  set f : ℕ ↪ ℕ := ⟨fun i => i + 1, fun i j => by simp⟩ with hf
  have h0 : 0 ∉ (range n).map f := by simp [hf]
  have hsum : ∀ T : Finset ℕ, ∑ i ∈ T.map f, i = ∑ i ∈ T, i + #T := fun T => by
    rw [sum_map]
    change ∑ x ∈ T, (x + 1) = _
    rw [sum_add_distrib, ← card_eq_sum_ones]
  rw [qbinom, range_add_one', powersetCard_succ_insert h0, sum_union]
  · rw [sum_image, add_comm, powersetCard_map, sum_map, powersetCard_map, sum_map, qbinom,
      qbinom, mul_sum]
    · congr 1
      · refine sum_congr rfl fun T hT => ?_
        rw [mem_powersetCard] at hT
        have hT0 : 0 ∉ T.map f := fun h => h0 (map_subset_map.mpr hT.1 h)
        have hle := choose_two_le_sum T
        rw [hT.2] at hle
        simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
        rw [sum_insert hT0, hsum, hT.2, choose_two_succ]
        congr 1
        omega
      · refine sum_congr rfl fun T hT => ?_
        rw [mem_powersetCard] at hT
        have hle := choose_two_le_sum T
        rw [hT.2] at hle
        simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
        rw [hsum, hT.2, ← pow_add]
        congr 1
        omega
    · intro S hS T hT hST
      have hS0 : 0 ∉ S := fun h => h0 ((mem_powersetCard.mp hS).1 h)
      have hT0 : 0 ∉ T := fun h => h0 ((mem_powersetCard.mp hT).1 h)
      simpa [hS0, hT0] using congrArg (fun U => U.erase 0) hST
  · rw [disjoint_left]
    intro S hS hS'
    obtain ⟨T, _, rfl⟩ := mem_image.mp hS'
    exact h0 ((mem_powersetCard.mp hS).1 (mem_insert_self 0 T))

/-- **Symmetry** `[a + b, a]_q = [a + b, b]_q`. -/
theorem qbinom_symm (q : R) (a b : ℕ) : qbinom q (a + b) a = qbinom q (a + b) b := by
  induction a generalizing b with
  | zero => simp [qbinom_zero_right, qbinom_self]
  | succ a iha =>
    induction b with
    | zero => simp [qbinom_zero_right, qbinom_self]
    | succ b ihb =>
      have e : a + 1 + (b + 1) = a + b + 1 + 1 := by ring
      rw [e, qbinom_succ_succ', qbinom_succ_succ q (a + b + 1) b]
      have h1 : qbinom q (a + b + 1) a = qbinom q (a + b + 1) (b + 1) := by
        have := iha (b + 1); rwa [show a + (b + 1) = a + b + 1 by ring] at this
      have h2 : qbinom q (a + b + 1) (a + 1) = qbinom q (a + b + 1) b := by
        rwa [show a + 1 + b = a + b + 1 by ring] at ihb
      rw [h1, h2, show a + b + 1 - b = a + 1 by omega]
      ring

/-- **Cauchy's q-binomial theorem.** -/
theorem q_binomial_theorem (q t : R) (n : ℕ) :
    ∏ i ∈ range n, (1 + q ^ i * t) =
      ∑ k ∈ range (n + 1), q ^ k.choose 2 * qbinom q n k * t ^ k := by
  rw [prod_one_add, sum_powerset, card_range]
  refine sum_congr rfl fun k _ => ?_
  rw [qbinom, mul_sum, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mem_powersetCard] at hS
  rw [prod_mul_distrib, prod_const, hS.2, prod_pow_eq_pow_sum, ← pow_add]
  have := choose_two_le_sum S
  rw [hS.2] at this
  congr 2
  omega

end QBinomial
