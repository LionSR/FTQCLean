/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Inclusion-exclusion over supersets in the Boolean lattice of finite sets

For a function `W` from the finite subsets of a finite type to an additive commutative group,
put `E Υ = ∑ Z ⊇ Υ, W Z`. Möbius inversion on the Boolean lattice recovers `W` from `E`, and
more generally recovers the partial sums of `W` over the sets with a prescribed trace on a
subset `C`. No sign condition on `W` is needed, which is what makes the identity usable for
operator-valued weights (amplitudes), where the monotone union bound is not available.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Claim 15.8 and
eq. (15.74).

## Main statements

* `Finset.sum_inter_eq_eq_sum_Icc`: the sum of `W` over the sets `Ω` with `Ω ∩ C = Ξ` is the
  alternating sum of `E Υ` over `Ξ ⊆ Υ ⊆ C` (Gottesman, Claim 15.8).
* `Finset.eq_sum_superset_neg_one_pow_smul`: the case `C = univ`, Möbius inversion proper.
-/

namespace Finset

variable {α G : Type*} [Fintype α] [DecidableEq α] [AddCommGroup G]

/-- Inclusion-exclusion relative to a subset `C`: the sum of `W` over all sets whose
intersection with `C` is `Ξ` equals the alternating sum, over the sets `Υ` between `Ξ` and `C`,
of the superset sums `∑ Z ⊇ Υ, W Z`. If `Ξ` is not contained in `C` both sides vanish
(Gottesman, Claim 15.8, p. 314). -/
theorem sum_inter_eq_eq_sum_Icc (W : Finset α → G) (C Ξ : Finset α) :
    ∑ Ω with Ω ∩ C = Ξ, W Ω
      = ∑ Υ ∈ Icc Ξ C, (-1 : ℤ) ^ (#Υ - #Ξ) • ∑ Z with Υ ⊆ Z, W Z := by
  symm
  calc ∑ Υ ∈ Icc Ξ C, (-1 : ℤ) ^ (#Υ - #Ξ) • ∑ Z with Υ ⊆ Z, W Z
      = ∑ Υ ∈ Icc Ξ C, ∑ Z with Υ ⊆ Z, (-1 : ℤ) ^ (#Υ - #Ξ) • W Z := by
        simp_rw [smul_sum]
    _ = ∑ Z, ∑ Υ ∈ Icc Ξ (Z ∩ C), (-1 : ℤ) ^ (#Υ - #Ξ) • W Z := by
        apply sum_comm'
        intro Υ Z
        simp only [mem_filter, mem_univ, true_and, mem_Icc, subset_inter_iff]
        tauto
    _ = ∑ Z, (if Z ∩ C = Ξ then (1 : ℤ) else 0) • W Z := by
        refine sum_congr rfl fun Z _ => ?_
        rw [← sum_smul]
        congr 1
        by_cases hΞ : Ξ ⊆ Z ∩ C
        · have hd : ∀ V ∈ ((Z ∩ C) \ Ξ).powerset, Disjoint Ξ V := fun V hV =>
            disjoint_left.mpr fun x hx hxV => (mem_sdiff.mp (mem_powerset.mp hV hxV)).2 hx
          rw [Icc_eq_image_powerset hΞ, sum_image]
          · have hpow : ∀ V ∈ ((Z ∩ C) \ Ξ).powerset,
                (-1 : ℤ) ^ (#(Ξ ∪ V) - #Ξ) = (-1) ^ #V := by
              intro V hV
              rw [card_union_of_disjoint (hd V hV), Nat.add_sub_cancel_left]
            rw [sum_congr rfl hpow, sum_powerset_neg_one_pow_card]
            have hiff : (Z ∩ C) \ Ξ = ∅ ↔ Z ∩ C = Ξ := by
              rw [sdiff_eq_empty_iff_subset]
              exact ⟨fun h => Subset.antisymm h hΞ, fun h => h.subset⟩
            simp only [hiff]
          · intro V hV V' hV' h
            have h' := congrArg (· \ Ξ) h
            simpa [union_sdiff_cancel_left (hd V (mem_coe.mp hV)),
              union_sdiff_cancel_left (hd V' (mem_coe.mp hV'))] using h'
        · have hne : Z ∩ C ≠ Ξ := fun h => hΞ h.ge
          rw [Icc_eq_empty (by simpa using hΞ), sum_empty]
          simp [hne]
    _ = ∑ Ω with Ω ∩ C = Ξ, W Ω := by
        rw [sum_filter]
        refine sum_congr rfl fun Z _ => ?_
        split_ifs <;> simp

/-- Möbius inversion on the Boolean lattice of finite sets: a function `W` is recovered from its
superset sums `∑ Z ⊇ Υ, W Z` by an alternating sum over supersets (Gottesman, Claim 15.8,
p. 314, with the subcircuit equal to the whole circuit). -/
theorem eq_sum_superset_neg_one_pow_smul (W : Finset α → G) (Ξ : Finset α) :
    W Ξ = ∑ Υ with Ξ ⊆ Υ, (-1 : ℤ) ^ (#Υ - #Ξ) • ∑ Z with Υ ⊆ Z, W Z := by
  have h := sum_inter_eq_eq_sum_Icc W univ Ξ
  have h1 : (univ.filter fun Ω : Finset α => Ω ∩ univ = Ξ) = {Ξ} := by
    ext Ω
    simp
  have h2 : Icc Ξ (univ : Finset α) = univ.filter fun Υ => Ξ ⊆ Υ := by
    ext Υ
    simp
  rw [h1, sum_singleton, h2] at h
  exact h

end Finset
