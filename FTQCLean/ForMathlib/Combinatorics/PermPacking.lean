/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.PermAvoid
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Sqrt

/-!
# Packing copies of a uniform hypergraph with controlled degree

Embed many copies by permutations so that no edge is repeated
or forbidden. Track the use of a specified set of vertices and
keep its maximum occupancy close to the average.
-/

open Finset

namespace Equiv.Perm

variable {r m s : ℕ} {ι κ : Type*}

/-- A collection of copies with disjoint edge sets. -/
structure Avoids (F : Finset (Perm (Fin r))) (A : ι → Finset (Fin r))
    (D : κ → Finset (Fin r)) : Prop where
  clean : ∀ σ ∈ F, ∀ i j, (A i).map σ.toEmbedding ≠ D j
  distinct : ∀ σ ∈ F, ∀ τ ∈ F, ∀ i j, (A i).map σ.toEmbedding =
    (A j).map τ.toEmbedding → σ = τ

/-- How often the footprint covers a vertex. -/
def hits (F : Finset (Perm (Fin r))) (P : Finset (Fin r)) (j : Fin r) :=
  #(F.filter fun σ => j ∈ P.map σ.toEmbedding)

theorem hits_sum (F : Finset (Perm (Fin r))) (P : Finset (Fin r)) :
    ∑ j, hits F P j = #F * #P := by
  simp only [hits, card_filter]
  rw [sum_comm]
  have hh (σ : Perm (Fin r)) : (∑ j, if j ∈ P.map σ.toEmbedding then 1 else 0) = #P := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, card_map]
  simp only [hh, sum_const, smul_eq_mul]

private theorem hits_energy {F : Finset (Perm (Fin r))} {σ : Perm (Fin r)}
    (hσ : σ ∉ F) (P : Finset (Fin r)) :
    (∑ j, (hits (insert σ F) P j) ^ 2) =
      (∑ j, (hits F P j) ^ 2) + 2 * (∑ x ∈ P, hits F P (σ x)) + #P := by
  have hi (j : Fin r) : hits (insert σ F) P j ^ 2 =
      hits F P j ^ 2 + (if j ∈ P.map σ.toEmbedding then 2 * hits F P j + 1 else 0) := by
    by_cases h : j ∈ P.map σ.toEmbedding
    · simp only [hits, filter_insert, h, ↓reduceIte, card_insert_of_notMem
        (show σ ∉ F.filter fun τ => j ∈ P.map τ.toEmbedding by simp [hσ])]
      ring
    simp only [hits, filter_insert, h, ↓reduceIte, add_zero]
  simp only [hi, sum_add_distrib]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_map]
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_one, add_assoc,
    Equiv.coe_toEmbedding]

/-- Maximum occupancy from an integral second moment. -/
theorem hits_cap {F : Finset (Perm (Fin r))} {P : Finset (Fin r)}
    (hh : r * ∑ j, (hits F P j) ^ 2 ≤ (#F * #P) ^ 2 + r * (#F * #P)) (i : Fin r) :
    r * hits F P i ≤ #F * #P + r * ((#F * #P).sqrt + 1) := by
  let c := #F * #P
  let d (j : Fin r) : ℤ := r * (hits F P j : ℤ) - c
  have he : (∑ j, d j ^ 2) ≤ (r : ℤ) ^ 2 * c := by
    have h : (r : ℤ) * (∑ j, (hits F P j : ℤ) ^ 2) ≤ (c : ℤ) ^ 2 + r * (c : ℤ) := by
      exact_mod_cast hh
    have hs : (∑ j, (hits F P j : ℤ)) = (c : ℤ) := by exact_mod_cast hits_sum F P
    simp only [d, sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul, hs]
    linarith [mul_le_mul_of_nonneg_left h (Int.natCast_nonneg r)]
  have hi := (single_le_sum (s := univ) (fun j _ => sq_nonneg (d j)) (mem_univ i)).trans he
  have hu : (c : ℤ) ≤ ((c.sqrt : ℤ) + 1) ^ 2 := by
    exact_mod_cast (show c ≤ (c.sqrt + 1) ^ 2 by nlinarith [Nat.sqrt_le_add c])
  have hl : d i ≤ r * ((c.sqrt : ℤ) + 1) := by
    have ht : d i ^ 2 ≤ (r * ((c.sqrt : ℤ) + 1)) ^ 2 := by
      rw [mul_pow]
      exact hi.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    nlinarith [show 0 ≤ (r : ℤ) * (c.sqrt + 1 : ℤ) by positivity]
  have hc : (r : ℤ) * hits F P i ≤ (c : ℤ) + r * ((c.sqrt : ℤ) + 1) := by
    unfold d at hl
    linarith
  exact_mod_cast hc

variable [Fintype ι] [Fintype κ] [NeZero r]

/-- Use the extra factor only when controlling a nonempty footprint. -/
def factor (P : Finset (Fin r)) := if P = ∅ then 1 else r

private theorem next (A : ι → Finset (Fin r)) (D : κ → Finset (Fin r))
    (P : Finset (Fin r)) (c : Fin r → ℕ) (hs : ∀ i, #(A i) = s)
    (hh : Fintype.card ι * (Fintype.card κ * factor P) < r.choose s) :
    ∃ σ : Perm (Fin r), (∀ i j, (A i).map σ.toEmbedding ≠ D j) ∧
      r * (∑ x ∈ P, c (σ x)) ≤ #P * ∑ j, c j := by
  by_cases he : P = ∅
  · rw [factor, ite_eq_left he, mul_one] at hh
    obtain ⟨σ, hσ⟩ := avoid A D hs (by rwa [Fintype.card_fin])
    exact ⟨σ, hσ, by simp [he]⟩
  rw [factor, ite_eq_right he] at hh
  exact avoid_with_prices A D P c hs hh

/-- **Packing with a load guarantee.** The average use of each
vertex is `m |P| / r`. The excess at any vertex is bounded by
`⌊√(m |P|)⌋+1`. For simple packing take `P = ∅`. -/
theorem pack [Nonempty ι] (A : ι → Finset (Fin r)) (D : κ → Finset (Fin r))
    (P : Finset (Fin r)) (hs : ∀ i, #(A i) = s)
    (hh : Fintype.card ι * ((Fintype.card κ + m * Fintype.card ι) * factor P) ≤ r.choose s) :
    ∃ F : Finset (Perm (Fin r)), #F = m ∧ Avoids F A D ∧
      ∀ j, r * hits F P j ≤ m * #P + r * ((m * #P).sqrt + 1) := by
  suffices he : ∃ F : Finset (Perm (Fin r)), #F = m ∧ Avoids F A D ∧
      r * ∑ j, hits F P j ^ 2 ≤ (m * #P) ^ 2 + r * (m * #P) by
    obtain ⟨F, rfl, hf, he⟩ := he
    exact ⟨F, rfl, hf, hits_cap he⟩
  have hv : 0 < factor P := by
    unfold factor
    split
    · exact zero_lt_one
    exact NeZero.pos _
  have hi : 0 < Fintype.card ι := Fintype.card_pos
  induction m with
  | zero =>
    exact ⟨∅, rfl, ⟨by simp, by simp⟩, by simp [hits]⟩
  | succ m ih =>
    have hl : Fintype.card ι * ((Fintype.card κ + m * Fintype.card ι) * factor P) <
        r.choose s := lt_of_lt_of_le (by gcongr; omega) hh
    obtain ⟨F, hf, hF, he⟩ := ih hl.le
    let D' : κ ⊕ (↥F × ι) → Finset (Fin r) :=
      Sum.elim D (fun p => (A p.2).map p.1.val.toEmbedding)
    obtain ⟨σ, hσ, hc⟩ := next A D' P (hits F P) hs (by
      rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, hf])
    have hne (i : ι) (τ : Perm (Fin r)) (ht : τ ∈ F) (j : ι) :
        (A i).map σ.toEmbedding ≠ (A j).map τ.toEmbedding :=
      hσ i (.inr (⟨τ, ht⟩, j))
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hn : σ ∉ F := fun h => hne i σ h i rfl
    refine ⟨insert σ F, by rw [card_insert_of_notMem hn, hf], ⟨?_, ?_⟩, ?_⟩
    · intro τ hτ j k
      rcases mem_insert.mp hτ with rfl | ht
      · exact hσ j (.inl k)
      exact hF.clean τ ht j k
    · intro τ hτ μ hμ j k heq
      rcases mem_insert.mp hτ with rfl | ht <;> rcases mem_insert.mp hμ with rfl | hm
      · rfl
      · exact (hne j μ hm k heq).elim
      · exact (hne k τ ht j heq.symm).elim
      exact hF.distinct τ ht μ hm j k heq
    rw [hits_energy hn]
    rw [hits_sum, hf] at hc
    linarith [Nat.zero_le (#P ^ 2)]

end Equiv.Perm
