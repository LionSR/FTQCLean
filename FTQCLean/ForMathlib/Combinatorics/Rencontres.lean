/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Derangements.Exponential

/-!
# Rencontres numbers

The *rencontres number* `D(n, k)` is the number of permutations of `n` letters with exactly `k`
fixed points.

## Main results

* `Rencontres.card_fix_eq`: the permutations whose fixed-point set is exactly `S` are the
  derangements of the complement of `S`, so there are `d(n - |S|)` of them.
* `Rencontres.card_card_fix_eq` (**rencontres formula**): `D(n, k) = C(n, k) d(n - k)`.
* `Rencontres.sum_choose_mul_numDerangements`: `∑ₖ C(n, k) d(n - k) = n!`.
* `Rencontres.tendsto_rencontres` (**Poisson limit**): the probability that a uniformly random
  permutation of `n` letters has exactly `k` fixed points tends to `e⁻¹ / k!`.

## References

* P. R. de Montmort, *Essay d'analyse sur les jeux de hazard* (1708).
* J. Riordan, *An Introduction to Combinatorial Analysis*, Wiley (1958), Chapter 3.
-/

open Finset Equiv Filter Topology

namespace Rencontres

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The set of fixed points of a permutation. -/
def fix (σ : Perm α) : Finset α := univ.filter fun a => σ a = a

lemma mem_fix {σ : Perm α} {a : α} : a ∈ fix σ ↔ σ a = a := by
  simp [fix]

/-- The permutations with fixed-point set exactly `S` correspond to the derangements of `Sᶜ`. -/
def fixEquiv (S : Finset α) :
    {σ : Perm α // fix σ = S} ≃ derangements {a // a ∉ S} :=
  (Equiv.subtypeEquivRight fun σ => by
    rw [Finset.ext_iff]
    refine forall_congr' fun a => ?_
    rw [mem_fix, not_not, Function.mem_fixedPoints, Function.IsFixedPt]
    exact Iff.comm).trans (derangements.subtypeEquiv (· ∉ S)).symm

/-- `d(n - |S|)` permutations have fixed-point set exactly `S`. -/
theorem card_fix_eq (S : Finset α) :
    #(univ.filter fun σ : Perm α => fix σ = S) = numDerangements (Fintype.card α - #S) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fixEquiv S),
    card_derangements_eq_numDerangements, Fintype.card_subtype, filter_not, filter_mem_eq_inter,
    univ_inter, card_sdiff_of_subset (subset_univ S), card_univ]

/-- **The rencontres formula.** Exactly `C(n, k) d(n - k)` permutations have `k` fixed points. -/
theorem card_card_fix_eq (k : ℕ) :
    #(univ.filter fun σ : Perm α => #(fix σ) = k) =
      (Fintype.card α).choose k * numDerangements (Fintype.card α - k) := by
  rw [card_eq_sum_card_fiberwise (f := fix) (t := powersetCard k univ)
    (fun σ hσ => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hσ).2⟩)]
  have : ∀ S ∈ powersetCard k (univ : Finset α),
      #((univ.filter fun σ : Perm α => #(fix σ) = k).filter fun σ => fix σ = S) =
        numDerangements (Fintype.card α - k) := by
    intro S hS
    rw [filter_filter, ← (mem_powersetCard.1 hS).2, ← card_fix_eq S]
    congr 1
    refine filter_congr fun σ _ => ⟨fun h => h.2, fun h => ⟨by rw [h], h⟩⟩
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- `∑ₖ C(n, k) d(n - k) = n!`. -/
theorem sum_choose_mul_numDerangements (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * numDerangements (n - k) = n.factorial := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n))))
    (f := fun σ => #(fix σ)) (t := range (n + 1))
    (fun σ _ => mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))))
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  rw [card_card_fix_eq, Fintype.card_fin]

/-- **Poisson limit.** The proportion of permutations of `n` letters with exactly `k` fixed points
tends to `e⁻¹ / k!`. -/
theorem tendsto_rencontres (k : ℕ) :
    Tendsto (fun n => ((n.choose k * numDerangements (n - k) : ℕ) : ℝ) / n.factorial) atTop
      (𝓝 (Real.exp (-1) / k.factorial)) := by
  have h := (numDerangements_tendsto_inv_e.comp (tendsto_sub_atTop_nat k)).div_const
    (k.factorial : ℝ)
  refine h.congr' (eventually_atTop.2 ⟨k, fun n hn => ?_⟩)
  have hf := Nat.choose_mul_factorial_mul_factorial hn
  have h1 : (n.factorial : ℝ) = n.choose k * (k.factorial * (n - k).factorial) := by
    rw [← hf]; push_cast; ring
  have h2 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : (0 : ℝ) < (n - k).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hn
  simp only [Function.comp_apply]
  rw [h1]
  push_cast
  field_simp

end Rencontres
