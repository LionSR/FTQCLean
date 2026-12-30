/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.LetterCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Simultaneous equations in independent rows

The same observation may test different arguments in different rows.
A description fixes these arguments and the desired outcomes before
the rows are chosen. Count the choices for which some description with
many nonzero arguments passes all equations.
-/

open Matrix Finset

namespace Reliability.Observation

noncomputable section

variable {K ι τ X : Type*} [Field K] [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Row arguments different from zero. -/
def active (a : τ → ι → K) : Finset τ := {i | a i ≠ 0}

/-- All row choices that pass the specified equations. -/
def solutions (a : τ → ι → K) (c : τ → K) : Finset (τ → ι → K) :=
  Fintype.piFinset fun i ↦ {v | v ⬝ᵥ a i = c i}

theorem mem_solutions {M a : τ → ι → K} {c : τ → K} :
    M ∈ solutions a c ↔ ∀ i, M i ⬝ᵥ a i = c i := by
  simp [solutions, Fintype.mem_piFinset]

theorem solutions_bound (a : τ → ι → K) (c : τ → K) :
    #(solutions a c) * Fintype.card K ^ #(active a) ≤ Fintype.card (τ → ι → K) := by
  have hc : Fintype.card K ^ #(active a) =
      ∏ i : τ, if a i ≠ 0 then Fintype.card K else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  rw [hc, solutions, Fintype.card_piFinset, ← prod_mul_distrib]
  calc
    _ ≤ ∏ _i : τ, Fintype.card (ι → K) := by
      refine prod_le_prod fun i _ ↦ ?_
      split
      · exact Letters.affine_fibre (a i) (c i) (by assumption)
      rw [mul_one]
      exact card_le_univ _
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fun (α := τ)]

variable (s : Finset X) (a : X → τ → ι → K) (c : X → τ → K)

/-- The undesired matrices over the whole prescribed list. -/
def exceptional (n : ℕ) : Finset (τ → ι → K) :=
  (s.filter fun x ↦ n ≤ #(active (a x))).biUnion fun x ↦ solutions (a x) (c x)

theorem exceptional_bound (n : ℕ) :
    #(exceptional s a c n) * Fintype.card K ^ n ≤
      s.card * Fintype.card (τ → ι → K) := by
  let t := s.filter fun x ↦ n ≤ #(active (a x))
  calc
    _ ≤ (∑ x ∈ t, #(solutions (a x) (c x))) * Fintype.card K ^ n :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _x ∈ t, Fintype.card (τ → ι → K) := by
      rw [sum_mul]
      refine sum_le_sum fun x hx ↦ ?_
      refine le_trans (Nat.mul_le_mul_left _ ?_) (solutions_bound (a x) (c x))
      exact Nat.pow_le_pow_right Fintype.card_pos (mem_filter.mp hx).2
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))

omit [DecidableEq ι] [DecidableEq τ] in
/-- The list may exhaust all fault descriptions up to the chosen budget.
All rows use the same choice of description. -/
theorem exists_rows (n : ℕ) (h : s.card < Fintype.card K ^ n) :
    ∃ M : τ → ι → K, ∀ x ∈ s, (∀ i, M i ⬝ᵥ a x i = c x i) → #(active (a x)) < n := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M ∉ exceptional s a c n := by
    by_contra! hmem
    have hu : exceptional s a c n = univ := eq_univ_of_forall hmem
    have hb := exceptional_bound s a c n
    rw [hu, card_univ, Nat.mul_comm] at hb
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right h Fintype.card_pos)) hb
  refine ⟨M, ?_⟩
  intro x hx he
  by_contra! hn
  exact hM (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx, hn⟩, mem_solutions.mpr he⟩)

omit [DecidableEq K] [DecidableEq ι] [DecidableEq τ] in
/-- When every row is used in the count, some passing row has zero
argument in every column, even when only the sum was observed. -/
theorem one_row (h : s.card < Fintype.card K ^ Fintype.card τ) :
    ∃ M : τ → ι → K, ∀ x ∈ s, (∀ i, M i ⬝ᵥ a x i = c x i) → ∃ i, a x i = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_rows s a c _ h
  refine ⟨M, ?_⟩
  intro x hx he
  by_contra! hn
  have hall : active (a x) = univ :=
    eq_univ_of_forall fun i ↦ mem_filter.mpr ⟨mem_univ _, hn i⟩
  have ha := hM x hx he
  rw [hall, card_univ] at ha
  exact (Nat.lt_irrefl _) ha

end

end Reliability.Observation
