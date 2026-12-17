/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

/-!
# Universal hashing and perfect hashing

A family `h : ι → U → β` of hash functions into `m = |β|` buckets is **universal** if any two
distinct keys collide under at most a `1/m` fraction of the family. For a key set `S` of size
`n`, let `coll (h i) S` count the ordered colliding pairs.

* `PerfectHashing.sum_coll_le`: the average number of colliding ordered pairs is at most
  `n (n - 1) / m`;
* `PerfectHashing.exists_coll_le`: hence some `h i` has at most that many;
* `PerfectHashing.exists_injOn`: with `m > n (n - 1)` buckets some `h i` is **perfect**
  (collision-free) on `S`;
* `PerfectHashing.sum_sq_bucket`: `∑_b |S_b|² = n + coll`, where `S_b` is bucket `b`;
* `PerfectHashing.fks`: with `m = n` buckets some `h i` has `∑_b |S_b|² < 2 n` — the first level
  of the Fredman–Komlós–Szemerédi scheme, whose second level then stores bucket `b` perfectly in
  `|S_b|²` cells, for `O(n)` space in total.

## References

* M. Fredman, J. Komlós, E. Szemerédi, *Storing a sparse table with `O(1)` worst case access
  time*, J. ACM 31 (1984).
-/

open Finset

namespace PerfectHashing

variable {U β ι : Type*} [DecidableEq U] [DecidableEq β] [Fintype β] [Fintype ι]

/-- Ordered pairs of distinct keys of `S` colliding under `g`. -/
def collPairs (g : U → β) (S : Finset U) : Finset (U × U) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ g p.1 = g p.2

/-- Number of colliding ordered pairs. -/
def coll (g : U → β) (S : Finset U) : ℕ := (collPairs g S).card

/-- Universality: distinct keys collide for at most `|ι| / m` members of the family. -/
def Universal (h : ι → U → β) : Prop :=
  ∀ x y, x ≠ y → (univ.filter fun i => h i x = h i y).card * Fintype.card β ≤ Fintype.card ι

theorem card_offDiag (S : Finset U) :
    ((S ×ˢ S).filter fun p : U × U => p.1 ≠ p.2).card = S.card * (S.card - 1) := by
  have : ((S ×ˢ S).filter fun p : U × U => p.1 ≠ p.2) = S.offDiag := by
    ext p; simp [mem_offDiag, and_assoc]
  rw [this, offDiag_card, Nat.mul_sub_one]

/-- **Average collisions**: `∑_i coll(h i) · m ≤ |ι| · n (n - 1)`. -/
theorem sum_coll_le {h : ι → U → β} (hu : Universal h) (S : Finset U) :
    (∑ i, coll (h i) S) * Fintype.card β ≤ Fintype.card ι * (S.card * (S.card - 1)) := by
  have hswap : ∑ i, coll (h i) S =
      ∑ p ∈ (S ×ˢ S).filter (fun p : U × U => p.1 ≠ p.2),
        (univ.filter fun i => h i p.1 = h i p.2).card := by
    simp only [coll, collPairs, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.1 ≠ p.2 <;> simp [hp]
  rw [hswap, sum_mul, ← card_offDiag, card_eq_sum_ones, mul_sum, mul_one]
  exact sum_le_sum fun p hp => hu _ _ (mem_filter.mp hp).2

/-- Some member of the family has few collisions. -/
theorem exists_coll_le [Nonempty ι] {h : ι → U → β} (hu : Universal h) (S : Finset U) :
    ∃ i, coll (h i) S * Fintype.card β ≤ S.card * (S.card - 1) := by
  by_contra hcon
  push Not at hcon
  have h1 := sum_coll_le hu S
  have h2 : Fintype.card ι * (S.card * (S.card - 1)) < (∑ i, coll (h i) S) * Fintype.card β := by
    rw [sum_mul]
    calc Fintype.card ι * (S.card * (S.card - 1)) = ∑ _i : ι, S.card * (S.card - 1) := by
          simp [card_univ]
      _ < ∑ i, coll (h i) S * Fintype.card β :=
          sum_lt_sum_of_nonempty univ_nonempty fun i _ => hcon i
  omega

omit [DecidableEq U] in
/-- **Perfect hashing**: with more than `n (n - 1)` buckets, some member is injective on `S`. -/
theorem exists_injOn [Nonempty ι] {h : ι → U → β} (hu : Universal h) (S : Finset U)
    (hm : S.card * (S.card - 1) < Fintype.card β) : ∃ i, Set.InjOn (h i) S := by
  classical
  obtain ⟨i, hi⟩ := exists_coll_le hu S
  refine ⟨i, fun x hx y hy hxy => ?_⟩
  by_contra hne
  have : 0 < coll (h i) S :=
    card_pos.mpr ⟨(x, y), by simp [collPairs, mem_coe.mp hx, mem_coe.mp hy, hne, hxy]⟩
  have : Fintype.card β ≤ coll (h i) S * Fintype.card β := Nat.le_mul_of_pos_left _ this
  omega

/-- Bucket `b` of `S` under `g`. -/
def bucket (g : U → β) (S : Finset U) (b : β) : Finset U := S.filter fun x => g x = b

/-- **Sum of squared bucket sizes** `= n + #collisions`. -/
theorem sum_sq_bucket (g : U → β) (S : Finset U) :
    ∑ b, (bucket g S b).card ^ 2 = S.card + coll g S := by
  have h1 : ∑ b, (bucket g S b).card ^ 2 = ((S ×ˢ S).filter fun p => g p.1 = g p.2).card := by
    simp only [sq, ← card_product]
    rw [← card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_product, bucket, mem_filter]
      constructor
      · rintro ⟨b, ⟨h1, rfl⟩, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3.symm⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨g p.1, ⟨h1, rfl⟩, h2, h3.symm⟩
    · intro b _ b' _ hbb'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro p hp hp'
      simp only [mem_product, bucket, mem_filter] at hp hp'
      exact hbb' (hp.1.2.symm.trans hp'.1.2)
  rw [h1, ← card_filter_add_card_filter_not (fun p : U × U => p.1 = p.2), filter_filter,
    filter_filter]
  congr 1
  · rw [show S.card = (S.map ⟨fun x => (x, x), fun _ _ h => (Prod.mk.inj h).1⟩).card from
      (card_map _).symm]
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_map]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩; exact ⟨p.1, h1, Prod.ext rfl h3⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl, rfl⟩
  · simp only [coll, collPairs]
    congr 1; ext p; simp only [mem_filter]; tauto

omit [DecidableEq U] in
/-- **FKS first level**: with `n` buckets for `n ≥ 1` keys, some member of a universal family has
`∑_b |S_b|² < 2 n`. -/
theorem fks [Nonempty ι] {h : ι → U → β} (hu : Universal h) (S : Finset U)
    (hm : Fintype.card β = S.card) (hn : 0 < S.card) :
    ∃ i, ∑ b, (bucket (h i) S b).card ^ 2 < 2 * S.card := by
  classical
  obtain ⟨i, hi⟩ := exists_coll_le hu S
  refine ⟨i, ?_⟩
  rw [sum_sq_bucket, hm] at *
  have : coll (h i) S ≤ S.card - 1 := by
    by_contra hc; push Not at hc
    have := Nat.mul_lt_mul_of_pos_right hc hn
    rw [mul_comm (S.card - 1)] at this
    omega
  omega

end PerfectHashing
