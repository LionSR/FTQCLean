/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.Pi

/-!
# Isolating points by a finite family of hashes

A counting lemma for deleting collisions along a graph. The same
hash family can be used at every vertex. Neither mutually independent
choices nor exact uniformity are needed. Also included are the
collision bound for subset sums in any finite abelian group and a
joint offset selection lemma.
-/

namespace Finset

variable {α β H : Type*}

/-- A fiber at least as large as the average, without rounding. -/
theorem large_fiber [Fintype β] [Nonempty β] [DecidableEq β] (S : Finset α) (f : α → β) :
    ∃ y, #S ≤ Fintype.card β * #(S.filter fun x => f x = y) := by
  have he := sum_card_fiberwise_eq_card_filter S univ f
  rw [filter_true_of_mem (by simp)] at he
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le (univ_nonempty (α := β))
    (f := fun _ => #S) (g := fun y => Fintype.card β * #(S.filter fun x => f x = y))
    (by rw [← mul_sum, he, sum_const, card_univ, smul_eq_mul])
  exact ⟨y, hy⟩

variable [Fintype H] [Nonempty H] [DecidableEq β]

/-- A single hash isolates at least half of a family, provided
each point has at most `M/2` potential collisions and each such
collision occurs under at most `1/M` of the hashes. -/
theorem isolate_half (S : Finset α) (N : α → Finset α) (f : H → α → β) {M : ℕ}
    (hm : 0 < M) (hd : ∀ i ∈ S, 2 * #(N i) ≤ M)
    (hc : ∀ i ∈ S, ∀ j ∈ N i, M * #(univ.filter fun h => f h i = f h j) ≤ Fintype.card H) :
    ∃ (h : H) (T : Finset α), T ⊆ S ∧ #S ≤ 2 * #T ∧
      ∀ i ∈ T, ∀ j ∈ N i, f h i ≠ f h j := by
  classical
  let bad (i : α) := (N i).biUnion fun j => univ.filter fun h => f h i = f h j
  have hb (i : α) (hi : i ∈ S) : 2 * #(bad i) ≤ Fintype.card H := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [mul_left_comm]
    have hh : M * #(bad i) ≤ #(N i) * Fintype.card H := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum (hc i hi)
    exact (Nat.mul_le_mul_left 2 hh).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (hd _ hi))
  have he : ∑ h, #(S.filter fun i => h ∈ bad i) = ∑ i ∈ S, #(bad i) := by
    simp only [card_filter]
    rw [sum_comm]
    simp
  obtain ⟨h, _, hh⟩ := exists_le_of_sum_le (univ_nonempty (α := H))
    (f := fun h => 2 * #(S.filter fun i => h ∈ bad i)) (g := fun _ => #S) (by
      rw [← mul_sum, he, mul_sum, sum_const, card_univ, smul_eq_mul, mul_comm,
        ← smul_eq_mul, ← sum_const]
      exact sum_le_sum hb)
  refine ⟨h, S.filter fun i => h ∉ bad i, filter_subset _ _, ?_, ?_⟩
  · have := card_filter_add_card_filter_not (s := S) (fun i => h ∈ bad i)
    omega
  intro i hi j hj hij
  exact (mem_filter.mp hi).2 (mem_biUnion.mpr ⟨_, hj, mem_filter.mpr ⟨mem_univ _, hij⟩⟩)

end Finset

namespace Finset

variable {ι G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- An equal-subset-sums event leaves one coordinate free. -/
private theorem subset_sum_one [Fintype ι] [DecidableEq ι] {S T : Finset ι} {i : ι}
    (hi : i ∈ S) (hj : i ∉ T) :
    Fintype.card G * #(univ.filter fun h : ι → G => ∑ j ∈ S, h j = ∑ j ∈ T, h j) ≤
      Fintype.card (ι → G) := by
  classical
  let C := univ.filter fun h : ι → G => ∑ j ∈ S, h j = ∑ j ∈ T, h j
  let f (p : G × C) := p.2.val + Pi.single i p.1
  have hx (p : G × C) : ∑ j ∈ S, f p j = (∑ j ∈ T, f p j) + p.1 := by
    have he := (mem_filter.mp p.2.property).2
    simp only [f, Pi.add_apply, Pi.single_apply, sum_add_distrib, sum_ite_eq', hi, hj, he,
      ↓reduceIte, add_zero]
  have hf : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, v⟩ he
    have hh := hx (a, u)
    rw [he, hx] at hh
    have hab : b = a := add_left_cancel hh
    subst b
    exact Prod.ext rfl (Subtype.ext (add_right_cancel he))
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem subset_sum_collision [Fintype ι] [DecidableEq ι] {S T : Finset ι} (hne : S ≠ T) :
    Fintype.card G * #(univ.filter fun h : ι → G => ∑ j ∈ S, h j = ∑ j ∈ T, h j) ≤
      Fintype.card (ι → G) := by
  by_cases hl : S ⊆ T
  · obtain ⟨i, hi, hj⟩ := not_subset.mp (show ¬ T ⊆ S from fun hh => hne (Subset.antisymm hl hh))
    simpa only [fun h : ι → G => (eq_comm (a := ∑ j ∈ T, h j) (b := ∑ j ∈ S, h j))] using
      subset_sum_one (G := G) hi hj
  obtain ⟨i, hi, hj⟩ := not_subset.mp hl
  exact subset_sum_one hi hj

omit [DecidableEq G] in
/-- Choose two offsets so that many given pairs land on the same
element of a prescribed set. -/
theorem align_offsets {α : Type*} (S : Finset α) (A : Finset G) (x y : α → G) :
    ∃ (u v : G) (T : Finset α), T ⊆ S ∧ #S * #A ≤ Fintype.card G ^ 2 * #T ∧
      ∀ i ∈ T, u + x i = v + y i ∧ u + x i ∈ A := by
  classical
  let f (p : α × G) := (p.2 - x p.1, p.2 - y p.1)
  obtain ⟨⟨u, v⟩, hh⟩ := large_fiber (S ×ˢ A) f
  let T := (S ×ˢ A).filter fun p => f p = (u, v)
  have hit {i : α} {a : G} (hi : (i, a) ∈ T) : a = u + x i ∧ a = v + y i := by
    have he := Prod.mk.inj (mem_filter.mp hi).2
    exact ⟨sub_eq_iff_eq_add.mp he.1, sub_eq_iff_eq_add.mp he.2⟩
  refine ⟨u, v, T.image Prod.fst, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · rw [card_image_of_injOn]
    · rwa [card_product, Fintype.card_prod, ← sq] at hh
    rintro ⟨i, a⟩ hi ⟨j, b⟩ hj (he : i = j)
    subst j
    exact Prod.ext rfl ((hit hi).1.trans (hit hj).1.symm)
  intro i hi
  obtain ⟨⟨j, a⟩, hj, rfl⟩ := mem_image.mp hi
  exact ⟨(hit hj).1.symm.trans (hit hj).2,
    (hit hj).1 ▸ (mem_product.mp (mem_filter.mp hj).1).2⟩

end Finset
