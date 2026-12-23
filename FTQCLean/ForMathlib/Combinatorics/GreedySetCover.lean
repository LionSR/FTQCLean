/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max

/-!
# Greedy set cover is an `O(log n)`-approximation

Let `U` be a finite universe with `n = |U|` elements and `S : ι → Finset α` a finite family of
sets. The greedy algorithm repeatedly picks a set covering the most uncovered elements
(`GreedySetCover.pick`); `R j` is the set of elements still uncovered after `j` steps.

* `GreedySetCover.card_step_le`: if some `k` sets cover `U`, each greedy step covers at least a
  `1/k` fraction of the uncovered elements, so `|R (j+1)| ≤ (1 - 1/k) |R j|`.
* `GreedySetCover.card_R_le`: `|R j| ≤ n (1 - 1/k)^j ≤ n e^{-j/k}`.
* `GreedySetCover.covers`: the first `j` greedy sets together with `R j` cover `U`.

**Theorem** (`GreedySetCover.greedy_cover`; Johnson 1974, Lovász 1975, Chvátal 1979). If `U`
has a cover by `k` sets, then the greedy algorithm covers `U` with at most `k ln n + 1` sets.

## References

* D. S. Johnson, *Approximation algorithms for combinatorial problems*, J. Comput. System Sci.
  9 (1974).
* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. 13 (1975).
* V. Chvátal, *A greedy heuristic for the set-covering problem*, Math. Oper. Res. 4 (1979).
-/

open Finset Real

namespace GreedySetCover

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [Nonempty ι] (S : ι → Finset α)

/-- A set covering the most elements of `R`. -/
noncomputable def pick (R : Finset α) : ι :=
  (exists_max_image univ (fun i => #(R ∩ S i)) univ_nonempty).choose

theorem pick_max (R : Finset α) (i : ι) : #(R ∩ S i) ≤ #(R ∩ S (pick S R)) :=
  (exists_max_image univ (fun i => #(R ∩ S i)) univ_nonempty).choose_spec.2 i (mem_univ i)

/-- The uncovered elements after `j` greedy steps. -/
noncomputable def R (U : Finset α) : ℕ → Finset α
  | 0 => U
  | j + 1 => R U j \ S (pick S (R U j))

/-- The `j`-th greedy choice. -/
noncomputable def choice (U : Finset α) (j : ℕ) : ι := pick S (R S U j)

theorem R_subset (U : Finset α) : ∀ j, R S U j ⊆ U
  | 0 => subset_rfl
  | j + 1 => sdiff_subset.trans (R_subset U j)

/-- **One greedy step** removes at least a `1/k` fraction of the uncovered elements. -/
theorem card_step_le (U : Finset α) {F : Finset ι} (hF : U ⊆ F.biUnion S) (hk : 0 < #F) (j : ℕ) :
    (#(R S U (j + 1)) : ℝ) ≤ (1 - 1 / #F) * #(R S U j) := by
  set Rj := R S U j
  set c := pick S Rj
  have hsub : Rj ⊆ F.biUnion S := (R_subset S U j).trans hF
  -- pigeonhole: `|Rj| ≤ ∑_{i ∈ F} |Rj ∩ S i| ≤ |F| · |Rj ∩ S c|`
  have h1 : #Rj ≤ #F * #(Rj ∩ S c) := by
    calc #Rj = #(F.biUnion fun i => Rj ∩ S i) := by
          congr 1; ext x
          simp only [mem_biUnion, mem_inter]
          constructor
          · intro hx
            obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hsub hx)
            exact ⟨i, hi, hx, hxi⟩
          · rintro ⟨i, -, hx, -⟩; exact hx
      _ ≤ ∑ i ∈ F, #(Rj ∩ S i) := card_biUnion_le
      _ ≤ ∑ _i ∈ F, #(Rj ∩ S c) := sum_le_sum fun i _ => pick_max S Rj i
      _ = #F * #(Rj ∩ S c) := by rw [sum_const, smul_eq_mul]
  have h2 : #(R S U (j + 1)) + #(Rj ∩ S c) = #Rj := by
    change #(Rj \ S c) + #(Rj ∩ S c) = #Rj
    rw [← card_union_of_disjoint (disjoint_sdiff_inter Rj (S c)), sdiff_union_inter]
  have hk' : (0 : ℝ) < #F := by exact_mod_cast hk
  have h1' : (#Rj : ℝ) ≤ #F * #(Rj ∩ S c) := by exact_mod_cast h1
  have h2' : (#(R S U (j + 1)) : ℝ) + #(Rj ∩ S c) = #Rj := by exact_mod_cast h2
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have : (#Rj : ℝ) / #F ≤ #(Rj ∩ S c) := by rw [div_le_iff₀ hk']; linarith
  linarith

/-- **Geometric decay**: `|R j| ≤ n (1 - 1/k)^j`. -/
theorem card_R_le (U : Finset α) {F : Finset ι} (hF : U ⊆ F.biUnion S) (hk : 0 < #F) :
    ∀ j, (#(R S U j) : ℝ) ≤ #U * (1 - 1 / #F) ^ j
  | 0 => by simp [R]
  | j + 1 => by
    have hk' : (1 : ℝ) ≤ #F := by exact_mod_cast hk
    have hq : 0 ≤ 1 - 1 / (#F : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hk'
    calc (#(R S U (j + 1)) : ℝ) ≤ (1 - 1 / #F) * #(R S U j) := card_step_le S U hF hk j
      _ ≤ (1 - 1 / #F) * (#U * (1 - 1 / #F) ^ j) :=
          mul_le_mul_of_nonneg_left (card_R_le U hF hk j) hq
      _ = #U * (1 - 1 / #F) ^ (j + 1) := by ring

/-- The greedy sets chosen so far, together with the uncovered elements, cover `U`. -/
theorem covers (U : Finset α) : ∀ j, U ⊆ R S U j ∪ (range j).biUnion fun l => S (choice S U l)
  | 0 => by simp [R]
  | j + 1 => by
    intro x hx
    rcases mem_union.mp (covers U j hx) with h | h
    · by_cases hc : x ∈ S (choice S U j)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j, by simp, hc⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hc⟩)
    · obtain ⟨l, hl, hxl⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨l, by simp at hl ⊢; omega, hxl⟩)

/-- **Greedy set cover**: if `k` sets cover `U` (with `|U| = n ≥ 1`), the first `j ≤ k ln n + 1`
greedy sets cover `U`. -/
theorem greedy_cover (U : Finset α) (hU : U.Nonempty) {F : Finset ι} (hF : U ⊆ F.biUnion S) :
    ∃ j : ℕ, (j : ℝ) ≤ #F * log #U + 1 ∧ U ⊆ (range j).biUnion fun l => S (choice S U l) := by
  have hk : 0 < #F := by
    obtain ⟨x, hx⟩ := hU
    obtain ⟨i, hi, -⟩ := mem_biUnion.mp (hF hx)
    exact card_pos.mpr ⟨i, hi⟩
  have hk' : (0 : ℝ) < #F := by exact_mod_cast hk
  have hn : (0 : ℝ) < #U := by exact_mod_cast hU.card_pos
  set j := ⌊(#F : ℝ) * log #U⌋₊ + 1
  have hlog : 0 ≤ (#F : ℝ) * log #U :=
    mul_nonneg hk'.le (log_nonneg (by exact_mod_cast hU.card_pos))
  refine ⟨j, ?_, ?_⟩
  · simp only [j]; push_cast; linarith [Nat.floor_le hlog]
  · -- `|R j| < 1`
    have hRj := card_R_le S U hF hk j
    have hlt : (#U : ℝ) * (1 - 1 / #F) ^ j < 1 := by
      have hexp : (1 - 1 / (#F : ℝ)) ^ j ≤ exp (-(j / #F)) := by
        have h1 : 1 - 1 / (#F : ℝ) ≤ exp (-(1 / #F)) := by
          have := add_one_le_exp (-(1 / (#F : ℝ))); linarith
        have h0 : 0 ≤ 1 - 1 / (#F : ℝ) := by
          rw [sub_nonneg, div_le_one hk']; exact_mod_cast hk
        calc (1 - 1 / (#F : ℝ)) ^ j ≤ exp (-(1 / #F)) ^ j := pow_le_pow_left₀ h0 h1 j
          _ = exp (-(j / #F)) := by rw [← exp_natCast_mul]; ring_nf
      have hjF : log #U < j / #F := by
        rw [lt_div_iff₀ hk']
        have := Nat.lt_floor_add_one ((#F : ℝ) * log #U)
        simp only [j]; push_cast; linarith
      calc (#U : ℝ) * (1 - 1 / #F) ^ j ≤ #U * exp (-(j / #F)) :=
            mul_le_mul_of_nonneg_left hexp hn.le
        _ < #U * exp (-log #U) := by
            apply mul_lt_mul_of_pos_left _ hn
            exact exp_lt_exp.mpr (by linarith)
        _ = 1 := by rw [exp_neg, exp_log hn]; field_simp
    have hempty : R S U j = ∅ := by
      rw [← card_eq_zero]
      have : (#(R S U j) : ℝ) < 1 := lt_of_le_of_lt hRj hlt
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    have := covers S U j
    rwa [hempty, empty_union] at this

end GreedySetCover
