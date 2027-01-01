/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.StepLower

/-!
# The sites with three distinct non-singleton columns

A rank-`r` one-error stabilizer has at least `n-2r` sites on
which every column has weight at least two, with all the columns
distinct. Keep their original coordinates so that commutation
on the *whole* code can still be used.
-/

open Finset

namespace Symp.Checks

variable {ι κ α : Type*} [Fintype κ] {g : κ → Symp ι F2}

/-- Non-singleton column labels on a specified subset. -/
structure Clean (g : κ → Symp ι F2) (U : Finset ι) : Prop where
  size : ∀ i ∈ U, ∀ t, 2 ≤ #(labels g (i, t))
  unique : ∀ p q : ι × Fin 3, p.1 ∈ U → q.1 ∈ U → labels g p = labels g q → p = q

theorem labels_injective {p q : ι × Fin 3} (he : labels g p = labels g q) :
    columns g p = columns g q := by
  funext j
  have hh := congrArg (j ∈ ·) he
  simp only [labels, mem_filter, mem_univ, true_and] at hh
  rcases F2.eq_zero_or_eq_one (columns g p j) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (columns g q j) with hy | hy <;> simp_all

theorem Separate.many_clean [Fintype ι] (h : Separate g) :
    ∃ U, Clean g U ∧ Fintype.card ι ≤ #U + Fintype.card κ := by
  classical
  let P (i : ι) := ∀ t, 2 ≤ #(labels g (i, t))
  refine ⟨univ.filter P, ⟨fun _ hi => (mem_filter.mp hi).2,
    fun _ _ _ _ he => h.2 (labels_injective he)⟩, ?_⟩
  have hi (i : ι) :
      (if P i then 0 else 1 : ℕ) ≤ ∑ t, (2 - hammingNorm (columns g (i, t))) := by
    split
    · exact Nat.zero_le _
    rename_i ht
    unfold P at ht
    push Not at ht
    obtain ⟨t, ht⟩ := ht
    change hammingNorm (columns g (i, t)) < 2 at ht
    exact le_trans (b := 2 - hammingNorm (columns g (i, t))) (by omega)
      (single_le_sum (f := fun t => 2 - hammingNorm (columns g (i, t)))
        (fun _ _ => Nat.zero_le _) (mem_univ t))
  have ha := sum_le_sum (s := univ) fun i _ => hi i
  have hb := h.deficit 2
  rw [Fintype.sum_prod_type] at hb
  have he : F2.WeightFloor.saving (Fintype.card κ) 2 = Fintype.card κ + 2 := by
    simp [F2.WeightFloor.saving, sum_range_succ, add_comm]
  have hm : #(univ.filter P) + ∑ i, (if P i then 0 else 1 : ℕ) = Fintype.card ι := by
    rw [card_filter, ← sum_add_distrib]
    simpa using sum_congr (s₁ := univ) (f := fun i => (if P i then 1 else 0 : ℕ) +
      if P i then 0 else 1) (g := fun _ => 1) rfl (fun i _ => by split <;> simp_all)
  omega

theorem clean_of_restriction [Fintype α] (f : α ↪ ι)
    (h : Separate (fun j => comap f (g j))) :
    ∃ U, Clean g U ∧ Fintype.card α ≤ #U + Fintype.card κ := by
  classical
  have he (i : α) (t : Fin 3) :
      labels (fun j => comap f (g j)) (i, t) = labels g (f i, t) := by
    fin_cases t <;> rfl
  obtain ⟨U, hu, hc⟩ := h.many_clean
  refine ⟨U.map f, ⟨?_, ?_⟩, by rwa [card_map]⟩
  · intro i hi t
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    rw [← he]
    exact hu.size _ ha _
  rintro ⟨i, t⟩ ⟨j, s⟩ hi hj ht
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hj
  rw [← he, ← he] at ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.unique _ _ ha hb ht)
  rfl

end Symp.Checks

namespace StabCode

open Symp.Checks

/-- Retain all but at most twice the redundancy on an arbitrary
generating basis, with joint separation of the retained columns. -/
theorem IsBasis.many_clean {ι : Type*} [Fintype ι] {S : StabCode ι}
    {M : Fin S.rank → Pauli ι} (hM : S.IsBasis M) (hd : S.DistGE 3) :
    ∃ U, Clean (fun j => (M j).toSymp) U ∧ Fintype.card ι ≤ #U + 2 * S.rank := by
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  obtain ⟨U, hu, hc⟩ := clean_of_restriction (g := fun j => (M j).toSymp) f
    (separate_iff.mpr (hM.isGeneratedBy.free_restriction hd f hf))
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact ⟨U, hu, by have := S.rank_add_numLogical; omega⟩

end StabCode
