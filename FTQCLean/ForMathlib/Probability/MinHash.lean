/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp

/-!
# MinHash: collision probability equals Jaccard similarity

For a permutation `σ` of the universe `Fin n`, the *min-hash* of a set `A` is its element `x`
with the smallest `σ x` (`MinHash.IsArgMin A σ x`). Broder's theorem: for a uniformly random
permutation,

  `P(minhash A = minhash B) = |A ∩ B| / |A ∪ B|`,

the Jaccard similarity of `A` and `B` (`MinHash.prob_collision`). This makes min-hashing a
locality-sensitive hash family for the Jaccard distance.

**Proof.** The min-hashes agree iff the argmin of `σ` over `A ∪ B` lies in `A ∩ B`
(`MinHash.collision_iff`). By symmetry (`σ ↦ σ * swap x y`), every element of `S = A ∪ B` is the
argmin for the same number of permutations (`MinHash.card_fiber_eq`), hence for `n! / |S|` of
them (`MinHash.card_fiber_mul`).

## References

* A. Z. Broder, *On the resemblance and containment of documents*, Compression and Complexity
  of Sequences (1997), 21–29.
* A. Z. Broder, M. Charikar, A. M. Frieze, M. Mitzenmacher, *Min-wise independent
  permutations*, J. Comput. System Sci. 60 (2000), 630–659.
-/

open Finset

namespace MinHash

variable {n : ℕ}

/-- `x` is the min-hash of `S` under `σ`. -/
def IsArgMin (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (x : Fin n) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, σ x ≤ σ y

instance (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Decidable (IsArgMin S σ x) := by
  unfold IsArgMin; infer_instance

theorem argmin_unique {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (hx : IsArgMin S σ x) (hy : IsArgMin S σ y) : x = y :=
  σ.injective (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

theorem exists_argmin {S : Finset (Fin n)} (hS : S.Nonempty) (σ : Equiv.Perm (Fin n)) :
    ∃ x, IsArgMin S σ x := by
  obtain ⟨x, hx, h⟩ := exists_min_image S σ hS
  exact ⟨x, hx, h⟩

/-- The min-hashes of `A` and `B` agree. -/
def Collide (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x, IsArgMin A σ x ∧ IsArgMin B σ x

instance (A B : Finset (Fin n)) : DecidablePred (Collide A B) := fun σ => by
  unfold Collide; infer_instance

/-- The min-hashes agree iff the min-hash of `A ∪ B` lies in `A ∩ B`. -/
theorem collision_iff (A B : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Collide A B σ ↔ ∃ x ∈ A ∩ B, IsArgMin (A ∪ B) σ x := by
  constructor
  · rintro ⟨x, hA, hB⟩
    refine ⟨x, mem_inter.2 ⟨hA.1, hB.1⟩, mem_union_left _ hA.1, fun y hy => ?_⟩
    rcases mem_union.1 hy with hy | hy
    · exact hA.2 y hy
    · exact hB.2 y hy
  · rintro ⟨x, hx, -, h⟩
    rw [mem_inter] at hx
    exact ⟨x, ⟨hx.1, fun y hy => h y (mem_union_left _ hy)⟩,
      ⟨hx.2, fun y hy => h y (mem_union_right _ hy)⟩⟩

/-- The permutations whose min-hash of `S` is `x`. -/
def fiber (S : Finset (Fin n)) (x : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => IsArgMin S σ x

theorem swap_mem {S : Finset (Fin n)} {x y z : Fin n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    Equiv.swap x y z ∈ S := by
  rw [Equiv.swap_apply_def]
  split_ifs
  · exact hy
  · exact hx
  · exact hz

/-- **Symmetry**: every element of `S` is the min-hash equally often. -/
theorem card_fiber_eq {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S) :
    (fiber S x).card = (fiber S y).card := by
  refine card_equiv (Equiv.mulRight (Equiv.swap x y)) fun σ => ?_
  change σ ∈ univ.filter _ ↔ σ * Equiv.swap x y ∈ univ.filter _
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  unfold IsArgMin
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
  refine ⟨fun h => ⟨hy, fun z hz => h.2 _ (swap_mem hx hy hz)⟩, fun h => ⟨hx, fun z hz => ?_⟩⟩
  have := h.2 (Equiv.swap x y z) (swap_mem hx hy hz)
  rwa [Equiv.swap_apply_self] at this

/-- The fibers partition all `n!` permutations. -/
theorem sum_card_fiber {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x ∈ S, (fiber S x).card = n.factorial := by
  rw [← card_biUnion]
  · convert (Fintype.card_perm (α := Fin n)).trans (by rw [Fintype.card_fin])
    rw [← card_univ]
    congr 1
    ext σ
    simp only [mem_biUnion, fiber, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨x, hx⟩ := exists_argmin hS σ
    exact ⟨x, hx.1, hx⟩
  · intro x _ y _ hxy
    simp only [Function.onFun, fiber]
    rw [disjoint_filter]
    exact fun σ _ hx hy => hxy (argmin_unique hx hy)

/-- Each element of `S` is the min-hash for exactly `n! / |S|` permutations. -/
theorem card_fiber_mul {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    (fiber S x).card * S.card = n.factorial := by
  rw [← sum_card_fiber ⟨x, hx⟩, sum_congr rfl fun y hy => card_fiber_eq hy hx, sum_const,
    smul_eq_mul, mul_comm]

/-- The number of permutations under which the min-hashes of `A` and `B` collide. -/
theorem card_collide {A B : Finset (Fin n)} {x : Fin n} (hx : x ∈ A ∪ B) :
    (univ.filter (Collide A B)).card = (A ∩ B).card * (fiber (A ∪ B) x).card := by
  have : univ.filter (Collide A B) = (A ∩ B).biUnion (fiber (A ∪ B)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, collision_iff, mem_biUnion, fiber]
  rw [this, card_biUnion]
  · rw [sum_congr rfl fun y hy => card_fiber_eq (inter_subset_union hy) hx, sum_const,
      smul_eq_mul]
  · intro y _ z _ hyz
    simp only [Function.onFun, fiber]
    rw [disjoint_filter]
    exact fun σ _ hy hz => hyz (argmin_unique hy hz)

/-- **Broder's theorem**: the min-hash collision probability is the Jaccard similarity. -/
theorem prob_collision {A B : Finset (Fin n)} (h : (A ∪ B).Nonempty) :
    ((univ.filter (Collide A B)).card : ℝ) / n.factorial = (A ∩ B).card / (A ∪ B).card := by
  obtain ⟨x, hx⟩ := h
  have h1 := card_fiber_mul hx
  have hpos : (0 : ℝ) < (A ∪ B).card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [card_collide hx, div_eq_div_iff hfac.ne' hpos.ne', ← h1]
  push_cast
  rw [mul_assoc]

end MinHash
