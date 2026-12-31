/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Hamming weight and Hamming distance: supplements

Mathlib defines `hammingDist` and `hammingNorm` on finite products. This file adds the facts a
coding-theory library uses all the time: the weight of a negative, a sum and a difference, the
description of "weight at most `w`" by a support set, the weight of a word with one nonzero
entry, and the number of words at a given distance from a fixed word.

Source: Gottesman, Sections 4.1.2, 4.2.2 and 4.5.1 (weights, and the volume of a Hamming ball
in equation (4.23)).

## Main definitions

* `hammingBallCard q n t`: the number `∑ j ≤ t, (q - 1) ^ j * n.choose j` of words of length
  `n` over an alphabet of `q` letters within Hamming distance `t` of a fixed word.

## Main statements

* `hammingDist_eq_hammingNorm_sub`, `hammingNorm_neg`, `hammingNorm_add_le`,
  `hammingNorm_sub_le`: the Hamming weight is a group norm.
* `hammingNorm_le_iff_exists_finset`: weight at most `w` means vanishing outside a set of at
  most `w` coordinates.
* `card_hammingDist_eq`, `card_hammingDist_le`: the sizes of Hamming spheres and balls.
-/

open Finset Function

section Group

variable {ι : Type*} [Fintype ι] {G : Type*} [AddGroup G] [DecidableEq G]

/-- The Hamming distance of two words is the Hamming weight of their difference. -/
theorem hammingDist_eq_hammingNorm_sub (x y : ι → G) :
    hammingDist x y = hammingNorm (x - y) := by
  simp [hammingDist, hammingNorm, sub_ne_zero]

/-- The Hamming weight is invariant under negation. -/
@[simp]
theorem hammingNorm_neg (x : ι → G) : hammingNorm (-x) = hammingNorm x :=
  hammingNorm_comp (fun _ c => -c) (fun _ => neg_injective) (fun _ => neg_zero)

/-- The Hamming weight is subadditive. -/
theorem hammingNorm_add_le (x y : ι → G) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h := hammingDist_triangle x 0 (-y)
  rwa [hammingDist_eq_hammingNorm_sub, sub_neg_eq_add, hammingDist_zero_right,
    hammingDist_zero_left, hammingNorm_neg] at h

/-- The Hamming weight of a difference is at most the sum of the weights. -/
theorem hammingNorm_sub_le (x y : ι → G) :
    hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y := by
  simpa [sub_eq_add_neg] using hammingNorm_add_le x (-y)

end Group

section Zero

variable {ι : Type*} [Fintype ι] {α : Type*} [Zero α] [DecidableEq α]

/-- A word that vanishes outside the finite set `S` has Hamming weight at most `#S`. -/
theorem hammingNorm_le_card_of_forall_notMem {x : ι → α} {S : Finset ι}
    (h : ∀ i ∉ S, x i = 0) : hammingNorm x ≤ #S := by
  refine card_le_card fun i hi => ?_
  by_contra hiS
  exact (mem_filter.1 hi).2 (h i hiS)

/-- A word has weight at most `#S` if an index map sends its support injectively into `S`. -/
theorem hammingNorm_le_card_of_injOn {β : Type*} {x : ι → α} {S : Finset β} (f : ι → β)
    (h : ∀ i, x i ≠ 0 → f i ∈ S) (hf : ∀ i j, x i ≠ 0 → x j ≠ 0 → f i = f j → i = j) :
    hammingNorm x ≤ #S :=
  card_le_card_of_injOn f (fun i hi => h i (mem_filter.1 hi).2) fun i hi j hj =>
    hf i j (mem_filter.1 hi).2 (mem_filter.1 hj).2

/-- A word has Hamming weight at most `w` if and only if it vanishes outside some set of at
most `w` coordinates. This is the fact behind the enumeration of low-weight words by their
supports. -/
theorem hammingNorm_le_iff_exists_finset {x : ι → α} {w : ℕ} :
    hammingNorm x ≤ w ↔ ∃ S : Finset ι, #S ≤ w ∧ ∀ i ∉ S, x i = 0 := by
  constructor
  · intro h
    refine ⟨univ.filter fun i => x i ≠ 0, h, fun i hi => ?_⟩
    by_contra hx
    exact hi (mem_filter.2 ⟨mem_univ i, hx⟩)
  · rintro ⟨S, hS, h⟩
    exact (hammingNorm_le_card_of_forall_notMem h).trans hS

/-- A word with a single nonzero entry has Hamming weight one. -/
theorem hammingNorm_single [DecidableEq ι] (i : ι) {a : α} (ha : a ≠ 0) :
    hammingNorm (Pi.single i a : ι → α) = 1 := by
  rw [hammingNorm, card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hji : j = i
  · subst hji
    simp [ha]
  · simp [hji]

/-- A word of weight at most 1 is zero or has a single nonzero entry. -/
theorem eq_zero_or_exists_eq_single_of_hammingNorm_le_one [DecidableEq ι] {x : ι → α}
    (h : hammingNorm x ≤ 1) : x = 0 ∨ ∃ i a, x = Pi.single i a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h1
  · exact Or.inl (hammingNorm_eq_zero.1 h0)
  · right
    rw [hammingNorm, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, x i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simp
    · have hmem : j ∉ ({i} : Finset ι) := by simpa using hj
      rw [← hi] at hmem
      have hxj : x j = 0 := by simpa using hmem
      rw [Pi.single_eq_of_ne hj, hxj]

/-- Renaming the coordinates along a bijection does not change the weight. -/
theorem hammingNorm_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) (x : ι → α) :
    hammingNorm (x ∘ e) = hammingNorm x := by
  simp only [hammingNorm]
  exact Finset.card_equiv e fun i => by simp

/-- Restricting a word along an injection does not increase its weight. -/
theorem hammingNorm_comp_embedding_le {ι' : Type*} [Fintype ι'] (e : ι' ↪ ι) (x : ι → α) :
    hammingNorm (x ∘ e) ≤ hammingNorm x :=
  card_le_card_of_injOn e (fun i hi => by simpa using hi) e.injective.injOn

/-- The weight of a word on a disjoint union is the sum of the weights of its two parts. -/
theorem F2.hammingNorm_sumElim {ι' : Type*} [Fintype ι'] (f : ι → α) (g : ι' → α) :
    hammingNorm (Sum.elim f g) = hammingNorm f + hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The weight of a word of length `n + 1` is the weight of its tail, plus one if its first
letter is nonzero. -/
theorem hammingNorm_fin_succ {n : ℕ} (x : Fin (n + 1) → α) :
    hammingNorm x = (if x 0 = 0 then 0 else 1) + hammingNorm fun i : Fin n => x i.succ := by
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, ne_eq, ite_not]

/-- A word with at most one nonzero entry has weight at most one. -/
theorem hammingNorm_single_le [DecidableEq ι] (i : ι) (a : α) :
    hammingNorm (Pi.single i a : ι → α) ≤ 1 :=
  hammingNorm_le_card_of_forall_notMem (S := {i}) fun _ hj =>
    Pi.single_eq_of_ne (fun h => hj (mem_singleton.2 h)) _

end Zero

section ZModTwo

variable {ι : Type*} [Fintype ι]

/-- The parity of the weight of a binary word is the sum of its entries. -/
theorem sum_zmod_two_eq_hammingNorm (x : ι → ZMod 2) : ∑ i, x i = (hammingNorm x : ZMod 2) := by
  classical
  rw [hammingNorm, ← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  generalize x i = a
  revert a
  decide

/-- The weight of a sum of binary words: each common entry of the supports is lost twice. -/
theorem hammingNorm_add_add_two_mul (x y : ι → ZMod 2) :
    hammingNorm (x + y) + 2 * hammingNorm (fun i => x i * y i) =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i * y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

end ZModTwo

/-! ### Spheres and balls -/

/-- The number of words of length `n` over an alphabet of `q` letters that lie within Hamming
distance `t` of a fixed word (the volume of a Hamming ball). -/
def hammingBallCard (q n t : ℕ) : ℕ :=
  ∑ j ∈ range (t + 1), (q - 1) ^ j * n.choose j

@[simp]
theorem hammingBallCard_zero (q n : ℕ) : hammingBallCard q n 0 = 1 := by
  simp [hammingBallCard]

theorem hammingBallCard_succ (q n t : ℕ) :
    hammingBallCard q n (t + 1) = hammingBallCard q n t + (q - 1) ^ (t + 1) * n.choose (t + 1) := by
  simp [hammingBallCard, sum_range_succ]

theorem hammingBallCard_mono (q n : ℕ) {s t : ℕ} (h : s ≤ t) :
    hammingBallCard q n s ≤ hammingBallCard q n t :=
  sum_le_sum_of_subset (range_subset_range.2 (by omega))

theorem hammingBallCard_pos (q n t : ℕ) : 0 < hammingBallCard q n t :=
  lt_of_lt_of_le (by simp) (hammingBallCard_mono q n (Nat.zero_le t))

section Card

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The words that differ from `x` exactly on the coordinates of `S` form a box: each
coordinate of `S` carries a letter other than `x i`, each other coordinate the letter `x i`. -/
theorem filter_ne_eq_piFinset (x : ι → α) (S : Finset ι) :
    (univ.filter fun y : ι → α => univ.filter (fun i => x i ≠ y i) = S) =
      Fintype.piFinset fun i => if i ∈ S then univ.erase (x i) else {x i} := by
  ext y
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro rfl i
    by_cases h : x i = y i <;> simp [h, eq_comm]
  · intro h
    ext i
    have := h i
    by_cases hi : i ∈ S <;> simp_all [eq_comm]

/-- The number of words that differ from `x` exactly on the coordinates of `S` is
`(q - 1) ^ #S`, where `q` is the size of the alphabet. -/
theorem card_filter_ne_eq (x : ι → α) (S : Finset ι) :
    #{y : ι → α | univ.filter (fun i => x i ≠ y i) = S} = (Fintype.card α - 1) ^ #S := by
  rw [filter_ne_eq_piFinset, Fintype.card_piFinset]
  simp [apply_ite, Finset.card_erase_of_mem]

/-- The number of words at Hamming distance exactly `j` from a fixed word `x` is
`(q - 1) ^ j * (n choose j)`, where `n` is the length and `q` the size of the alphabet: choose
the `j` coordinates that change, then one of the `q - 1` other letters at each of them
(Gottesman, equation (4.23), p. 72). -/
theorem card_hammingDist_eq (x : ι → α) (j : ℕ) :
    #{y : ι → α | hammingDist x y = j} =
      (Fintype.card α - 1) ^ j * (Fintype.card ι).choose j := by
  rw [card_eq_sum_card_fiberwise (f := fun y => univ.filter (fun i => x i ≠ y i))
    (t := powersetCard j univ) (fun y hy => by
      simpa [mem_powersetCard, hammingDist] using hy)]
  rw [sum_congr rfl fun S hS => ?_, sum_const, card_powersetCard, card_univ, smul_eq_mul,
    mul_comm]
  rw [filter_filter, ← (mem_powersetCard.1 hS).2, ← card_filter_ne_eq x S]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  rfl

/-- The number of words within Hamming distance `t` of a fixed word is
`∑ j ≤ t, (q - 1) ^ j * (n choose j)` (Gottesman, equation (4.23), p. 72). -/
theorem card_hammingDist_le (x : ι → α) (t : ℕ) :
    #{y : ι → α | hammingDist x y ≤ t} =
      hammingBallCard (Fintype.card α) (Fintype.card ι) t := by
  rw [hammingBallCard, card_eq_sum_card_fiberwise (f := fun y => hammingDist x y)
    (t := range (t + 1)) (fun y hy => by simpa [Nat.lt_succ_iff] using hy)]
  refine sum_congr rfl fun j hj => ?_
  rw [← card_hammingDist_eq x j, filter_filter]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_range] at hj ⊢
  omega

/-- The number of words of Hamming weight exactly `j` is `(q - 1) ^ j * (n choose j)`
(Gottesman, equation (4.23), p. 72; the same count with `q = 4` is used for Pauli operators in
Theorem 7.1, p. 109). -/
theorem card_hammingNorm_eq [Zero α] (j : ℕ) :
    #{y : ι → α | hammingNorm y = j} =
      (Fintype.card α - 1) ^ j * (Fintype.card ι).choose j := by
  simpa [hammingDist_zero_left] using card_hammingDist_eq (0 : ι → α) j

end Card

/-- The binomial coefficient computed through a descending factorial, in time proportional to `k`
rather than by recursion on `n`. Use it in certificates checked by `decide`. -/
def Nat.chooseFast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem Nat.chooseFast_eq (n k : ℕ) : Nat.chooseFast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- The Hamming weight of a word on a product is the sum of the weights of its rows. -/
theorem hammingNorm_prod {α β γ : Type*} [Fintype α] [Fintype β] [Zero γ] [DecidableEq γ]
    (f : α × β → γ) : hammingNorm f = ∑ a, hammingNorm fun b => f (a, b) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

/-- A word copied into the row `a₀` of a product, and zero elsewhere, keeps its weight. -/
theorem hammingNorm_prod_ite_left {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [Zero γ] [DecidableEq γ] (a₀ : α) (g : β → γ) :
    hammingNorm (fun p : α × β => if a₀ = p.1 then g p.2 else 0) = hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- A word copied into the column `b₀` of a product, and zero elsewhere, keeps its weight. -/
theorem hammingNorm_prod_ite_right {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Zero γ] [DecidableEq γ] (b₀ : β) (f : α → γ) :
    hammingNorm (fun p : α × β => if b₀ = p.2 then f p.1 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ b₀) h

/-- The weight of a sum of words is at most the sum of their weights. -/
theorem hammingNorm_sum_le {ι κ G : Type*} [Fintype ι] [AddCommGroup G] [DecidableEq G]
    (s : Finset κ) (f : κ → ι → G) :
    hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A word copied into the row `a₀` of a product, and zero elsewhere, keeps its weight (the row
condition written `p.1 = a₀`). -/
theorem hammingNorm_ite_fst {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [Zero γ]
    [DecidableEq γ] (a₀ : α) (f : β → γ) :
    hammingNorm (fun p : α × β => if p.1 = a₀ then f p.2 else 0) = hammingNorm f := by
  simp only [eq_comm (b := a₀), hammingNorm_prod_ite_left]
