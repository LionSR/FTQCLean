/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.PermCount
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Placing a configuration while avoiding previously used subsets

A counting argument suffices even when the forbidden sets have
unequal sizes. Spending one extra factor of the ground set size
lets us simultaneously meet the average cost of a prescribed
footprint, for arbitrary nonnegative integer prices.
-/

open Finset

namespace Equiv.Perm

variable {B ι κ : Type*} [Fintype B] [Fintype ι] [Fintype κ]
  {s r : ℕ}

/-- Avoid all targets for a configuration with arbitrary edge sizes.
Only a common lower bound on the orbit sizes is required. -/
theorem avoid_layers (A : ι → Finset B) (D : κ → Finset B)
    (hs : ∀ i, s ≤ (Fintype.card B).choose #(A i))
    (hh : Fintype.card ι * Fintype.card κ < s) :
    ∃ σ : Perm B, ∀ i j, (A i).map σ.toEmbedding ≠ D j := by
  classical
  let bad (p : ι × κ) := univ.filter fun σ : Perm B => (A p.1).map σ.toEmbedding = D p.2
  let N := Fintype.card B
  have hb (p : ι × κ) : #(bad p) * s ≤ N.factorial := by
    refine (Nat.mul_le_mul_left _ (hs p.1)).trans ?_
    by_cases ht : #(D p.2) = #(A p.1)
    · have hi : bad p ⊆ univ.filter fun σ : Perm B => ∀ x ∈ A p.1, σ x ∈ D p.2 := by
        intro σ hσ
        refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
        rw [← (mem_filter.mp hσ).2]
        exact mem_map.mpr ⟨x, hx, rfl⟩
      have he := card_mapsTo_mul_choose (A p.1) (D p.2)
      rw [ht, Nat.choose_self, mul_one] at he
      exact (Nat.mul_le_mul_right _ (card_le_card hi)).trans_eq he
    have he : bad p = ∅ := filter_eq_empty_iff.mpr fun σ _ hσ => ht (by rw [← hσ, card_map])
    simp [he]
  let F := univ.biUnion bad
  have hlt : #F < Fintype.card (Perm B) := by
    rw [Fintype.card_perm]
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    have h₁ : #F ≤ ∑ i, #(bad i) := card_biUnion_le
    refine (Nat.mul_le_mul_right _ h₁).trans_lt ?_
    rw [sum_mul]
    refine (sum_le_sum (fun i _ => hb i)).trans_lt ?_
    rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul, mul_comm _ N.factorial]
    exact Nat.mul_lt_mul_of_pos_left hh (Nat.factorial_pos _)
  obtain ⟨σ, hσ⟩ := exists_mem_notMem_of_card_lt_card (s := F) (t := univ)
    (by rwa [card_univ])
  exact ⟨σ, fun i j h => hσ.2 (mem_biUnion.mpr
    ⟨(i, j), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)⟩

/-- No subset of the given configuration is sent to a forbidden
target. The sets being moved need only have a common size. -/
theorem avoid (A : ι → Finset B) (D : κ → Finset B) (hs : ∀ i, #(A i) = s)
    (hh : Fintype.card ι * Fintype.card κ < (Fintype.card B).choose s) :
    ∃ σ : Perm B, ∀ i j, (A i).map σ.toEmbedding ≠ D j := by
  exact avoid_layers A D (fun i => by rw [hs]) hh

/-- Placing a translated copy of the specified footprint with at
most its mean cost. For each shift reserve the corresponding
inverse translates of all forbidden subsets. -/
theorem avoid_with_prices [NeZero r] (A : ι → Finset (Fin r)) (D : κ → Finset (Fin r))
    (P : Finset (Fin r)) (c : Fin r → ℕ) (hs : ∀ i, #(A i) = s)
    (hh : Fintype.card ι * (Fintype.card κ * r) < r.choose s) :
    ∃ σ : Perm (Fin r), (∀ i j, (A i).map σ.toEmbedding ≠ D j) ∧
      r * (∑ x ∈ P, c (σ x)) ≤ #P * ∑ j, c j := by
  let target (p : κ × Fin r) := (D p.1).map (Equiv.addRight p.2).symm.toEmbedding
  obtain ⟨σ, hσ⟩ := avoid A target hs (by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hh)
  let value (j : Fin r) := ∑ x ∈ P, c (σ x + j)
  have ht : (∑ j, value j) = #P * ∑ j, c j := by
    unfold value
    rw [sum_comm]
    have hi (x : Fin r) : (∑ j, c (σ x + j)) = ∑ j, c j :=
      Fintype.sum_equiv (Equiv.addLeft (σ x)) _ _ fun _ => rfl
    simp only [hi, sum_const, smul_eq_mul]
  have he : ∃ j, r * value j ≤ #P * ∑ j, c j := by
    by_contra! h
    have hi := sum_lt_sum_of_nonempty univ_nonempty fun j _ => h j
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, ht] at hi
    exact lt_irrefl _ hi
  obtain ⟨j, hj⟩ := he
  refine ⟨σ.trans (Equiv.addRight j), fun i k h => hσ i (k, j) ?_, hj⟩
  unfold target
  dsimp only
  rw [← h, map_map]
  congr 1
  ext x
  apply congrArg Fin.val
  exact ((Equiv.addRight j).symm_apply_apply (σ x)).symm

private theorem increasing {m k n : ℕ} (hm : m ≤ k) (hk : k ≤ n / 2) :
    n.choose m ≤ n.choose k := by
  induction hm with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

omit [Fintype B] in
/-- **Avoid arbitrary subsets while embedding into an allowed
pool.** The number of choices is priced at the *lightest* edge.
The other edges may have any sizes up to half the pool. -/
theorem avoid_into {τ : Type*} [Fintype τ] (A : ι → Finset τ) (D : κ → Finset B)
    (U : Finset B) {q : ℕ} (hu : q ≤ #U) (ht : Fintype.card τ ≤ q)
    (hs : ∀ i, s ≤ #(A i)) (hw : ∀ i, #(A i) ≤ q / 2)
    (hh : Fintype.card ι * Fintype.card κ < q.choose s) :
    ∃ f : τ ↪ B, (∀ j, f j ∈ U) ∧ ∀ i j, (A i).map f ≠ D j := by
  classical
  have hu' : q ≤ Fintype.card ↥U := by rwa [Fintype.card_coe]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (ht.trans hu')
  let v : ↥U ↪ B := Function.Embedding.subtype _
  let target (j : κ) := (D j).preimage v v.injective.injOn
  obtain ⟨σ, hσ⟩ := avoid_layers (fun i => (A i).map e) target
    (s := q.choose s) (fun i => by
      rw [card_map]
      exact (increasing (hs i) (hw i)).trans (Nat.choose_le_choose _ hu')) hh
  refine ⟨(e.trans σ.toEmbedding).trans v, fun j => (σ (e j)).property, fun i j h => hσ i j ?_⟩
  unfold target
  rw [← h, ← map_map, preimage_map, map_map]

end Equiv.Perm
