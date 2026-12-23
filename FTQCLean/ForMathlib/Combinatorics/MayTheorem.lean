/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# May's theorem: majority rule is the only fair rule for two alternatives

Each voter in a finite electorate `N` reports `1` (prefers `A`), `0` (indifferent) or `-1`
(prefers `B`), i.e. a profile `x : N → SignType`; a social decision rule maps profiles to
`SignType`.

* **Anonymity** (`May.Anonymous`): permuting voters does not change the outcome.
* **Neutrality** (`May.Neutral`): swapping the roles of `A` and `B` flips the outcome.
* **Positive responsiveness** (`May.PosResponsive`): if the outcome favours or ties `A` and
  some voters move towards `A` (and none away), the outcome becomes strictly `A`.

**Theorem** (`May.may`; May 1952). A rule with these three properties is **majority rule**:
`F x = sign (∑ᵢ xᵢ)`.

## References

* K. O. May, *A set of independent necessary and sufficient conditions for simple majority
  decision*, Econometrica 20 (1952).
-/

open Finset

namespace May

variable {N : Type*} [Fintype N]

/-- Anonymity. -/
def Anonymous (F : (N → SignType) → SignType) : Prop :=
  ∀ (x : N → SignType) (σ : Equiv.Perm N), F (x ∘ σ) = F x

/-- Neutrality. -/
def Neutral (F : (N → SignType) → SignType) : Prop := ∀ x, F (-x) = -F x

/-- Positive responsiveness. -/
def PosResponsive (F : (N → SignType) → SignType) : Prop :=
  ∀ x y, x ≤ y → x ≠ y → 0 ≤ F x → F y = 1

/-- Profiles with the same vote counts are permutations of each other. -/
theorem exists_perm {x y : N → SignType} (h : ∀ s, #{i | x i = s} = #{i | y i = s}) :
    ∃ σ : Equiv.Perm N, y ∘ σ = x := by
  have e : ∀ s, {a // x a = s} ≃ {b // y b = s} := fun s =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h s])
  exact ⟨Equiv.ofFiberEquiv e, funext fun a => Equiv.ofFiberEquiv_map e a⟩

theorem eq_of_counts {F : (N → SignType) → SignType} (hA : Anonymous F) {x y : N → SignType}
    (h : ∀ s, #{i | x i = s} = #{i | y i = s}) : F x = F y := by
  obtain ⟨σ, hσ⟩ := exists_perm h
  rw [← hσ, hA]

/-- The vote margin. -/
theorem sum_eq_counts (x : N → SignType) :
    ∑ i, (x i : ℤ) = #{i | x i = 1} - #{i | x i = -1} := by
  have h : ∀ i, (x i : ℤ) = (if x i = 1 then 1 else 0) - (if x i = -1 then 1 else 0) := by
    intro i
    generalize x i = s
    cases s <;> decide
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib]
  simp only [sum_boole]

theorem counts_neg (x : N → SignType) (s : SignType) :
    #{i | (-x) i = s} = #{i | x i = -s} := by
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
  exact neg_eq_iff_eq_neg

/-- **Ties**: a balanced profile yields indifference. -/
theorem tie {F : (N → SignType) → SignType} (hA : Anonymous F) (hN : Neutral F)
    {x : N → SignType} (hx : ∑ i, (x i : ℤ) = 0) : F x = 0 := by
  rw [sum_eq_counts] at hx
  have hc : ∀ s, #{i | (-x) i = s} = #{i | x i = s} := by
    intro s
    rw [counts_neg]
    cases s
    · simp
    · change #{i | x i = 1} = #{i | x i = -1}; omega
    · change #{i | x i = -1} = #{i | x i = 1}; omega
  have h := eq_of_counts hA hc
  rw [hN] at h
  generalize F x = a at h ⊢
  cases a <;> simp_all

/-- **Majority wins**: a positive margin yields `A`. -/
theorem pos_margin {F : (N → SignType) → SignType} (hA : Anonymous F) (hN : Neutral F)
    (hP : PosResponsive F) {x : N → SignType} (hx : 0 < ∑ i, (x i : ℤ)) : F x = 1 := by
  classical
  have hm := sum_eq_counts x
  set P : Finset N := {i | x i = 1}
  have hle : (∑ i, (x i : ℤ)).toNat ≤ #P := by omega
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_card_eq hle
  set z : N → SignType := fun i => if i ∈ Q then 0 else x i
  have hzx : z ≤ x := fun i => by
    simp only [z]
    split_ifs with hi
    · have : x i = 1 := (mem_filter.mp (hQP hi)).2
      rw [this]; exact le_of_lt (by decide : (0 : SignType) < 1)
    · exact le_rfl
  have hQne : Q.Nonempty := by
    rw [← card_pos, hQ]; omega
  obtain ⟨q, hq⟩ := hQne
  have hzne : z ≠ x := fun h => by
    have := congr_fun h q
    simp only [z, hq, ↓reduceIte] at this
    rw [(mem_filter.mp (hQP hq)).2] at this
    exact absurd this (by decide)
  have hzsum : ∑ i, (z i : ℤ) = 0 := by
    have hsplit : ∑ i, (z i : ℤ) = ∑ i, (x i : ℤ) - ∑ i ∈ Q, (x i : ℤ) := by
      rw [← sum_add_sum_compl Q (fun i => (z i : ℤ)), ← sum_add_sum_compl Q (fun i => (x i : ℤ))]
      have h1 : ∑ i ∈ Q, (z i : ℤ) = 0 :=
        sum_eq_zero fun i hi => by simp [z, hi]
      have h2 : ∑ i ∈ Qᶜ, (z i : ℤ) = ∑ i ∈ Qᶜ, (x i : ℤ) :=
        sum_congr rfl fun i hi => by simp [z, mem_compl.mp hi]
      rw [h1, h2]; ring
    have hQsum : ∑ i ∈ Q, (x i : ℤ) = #Q := by
      rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp (hQP hi)).2]]
      simp
    rw [hsplit, hQsum, hQ]
    omega
  exact hP z x hzx hzne (tie hA hN hzsum ▸ le_rfl)

/-- **May's theorem**: an anonymous, neutral, positively responsive rule is majority rule. -/
theorem may {F : (N → SignType) → SignType} (hA : Anonymous F) (hN : Neutral F)
    (hP : PosResponsive F) (x : N → SignType) : F x = SignType.sign (∑ i, (x i : ℤ)) := by
  rcases lt_trichotomy (∑ i, (x i : ℤ)) 0 with h | h | h
  · have hneg : 0 < ∑ i, ((-x) i : ℤ) := by
      simp only [Pi.neg_apply, SignType.coe_neg, sum_neg_distrib]
      omega
    have := pos_margin hA hN hP hneg
    rw [hN] at this
    rw [sign_neg h]
    generalize F x = a at this ⊢
    cases a <;> simp_all
  · rw [h, sign_zero]; exact tie hA hN h
  · rw [sign_pos h]; exact pos_margin hA hN hP h

end May
