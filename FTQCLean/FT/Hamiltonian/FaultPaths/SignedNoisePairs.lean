/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoiseDeclared
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weights of boxes with non-adjacent children: two inequalities

`SignedNoise.Declared.weight` gives a box of level `k + 1` the weight
`∑_{T ⊆ kids, T has a non-adjacent pair} 2 ^ #T ∏_{c ∈ T} w c`. Two estimates make this weight
usable (`docs/research/baths/quantum_dephasing_bath.md`, route B, "the probabilistic part"):

* `SignedNoise.Declared.sum_nonAdj_le`: **the weight is at most
  `4 exp (2 ∑ w) ∑_{c ≠ c' not adjacent} w c w c'`**, a sum over pairs.
* `SignedNoise.Declared.sq_sum_le`: **if the weights are in `[0, 1]` and every child has at most `Δ`
  adjacent ones, then `(∑ w)² ≤ (1 + Δ) ∑ w + ∑_{c ≠ c' not adjacent} w c w c'`.** So a large total
  weight forces a large sum over non-adjacent pairs.
-/

open Finset

namespace SignedNoise

namespace Declared

variable {β : Type*} [DecidableEq β] (adj : β → β → Prop) [DecidableRel adj]

/-- The sum over the ordered pairs of different children that are not adjacent. -/
def pairSum (B : Finset β) (w : β → ℝ) : ℝ :=
  ∑ c ∈ B, ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c', w c * w c'

variable {adj}

/-- The sets that contain two given elements are those that contain them and any subset of the
rest. -/
theorem sum_superset_pair (B : Finset β) {c c' : β} (hc : c ∈ B) (hc' : c' ∈ B) (hne : c ≠ c')
    (w : β → ℝ) :
    ∑ T ∈ B.powerset with c ∈ T ∧ c' ∈ T, 2 ^ #T * ∏ d ∈ T, w d =
      4 * (w c * w c') * ∏ d ∈ (B.erase c).erase c', (1 + 2 * w d) := by
  have hcB' : c ∉ (B.erase c).erase c' := fun h => by simp at h
  have hc'B' : c' ∉ (B.erase c).erase c' := fun h => by simp at h
  rw [prod_one_add, mul_sum]
  refine sum_nbij' (fun T => (T.erase c).erase c') (fun U => insert c (insert c' U)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨h1, -⟩ := mem_filter.1 hT
    exact mem_powerset.2 fun d hd => by
      simp only [mem_erase] at hd ⊢
      exact ⟨hd.1, hd.2.1, mem_powerset.1 h1 hd.2.2⟩
  · intro U hU
    have hU' := mem_powerset.1 hU
    refine mem_filter.2 ⟨mem_powerset.2 fun d hd => ?_, mem_insert_self _ _,
      mem_insert_of_mem (mem_insert_self _ _)⟩
    rcases mem_insert.1 hd with rfl | hd
    · exact hc
    rcases mem_insert.1 hd with rfl | hd
    · exact hc'
    exact (mem_erase.1 (mem_erase.1 (hU' hd)).2).2
  · intro T hT
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hT
    ext d
    simp only [mem_insert, mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨-, -, h⟩) <;> assumption
    · intro h
      by_cases e : d = c
      · exact Or.inl e
      by_cases e' : d = c'
      · exact Or.inr (Or.inl e')
      exact Or.inr (Or.inr ⟨e', e, h⟩)
  · intro U hU
    have hU' := mem_powerset.1 hU
    have h1 : c ∉ U := fun h => hcB' (hU' h)
    have h2 : c' ∉ U := fun h => hc'B' (hU' h)
    ext d
    simp only [mem_erase, mem_insert]
    constructor
    · rintro ⟨e', e, (rfl | rfl | h)⟩
      · exact absurd rfl e
      · exact absurd rfl e'
      · exact h
    · intro h
      exact ⟨fun e => h2 (e ▸ h), fun e => h1 (e ▸ h), Or.inr (Or.inr h)⟩
  · intro T hT
    obtain ⟨-, h2, h3⟩ := mem_filter.1 hT
    have hT' : T = insert c (insert c' ((T.erase c).erase c')) := by
      ext d
      simp only [mem_insert, mem_erase]
      constructor
      · intro h
        by_cases e : d = c
        · exact Or.inl e
        by_cases e' : d = c'
        · exact Or.inr (Or.inl e')
        exact Or.inr (Or.inr ⟨e', e, h⟩)
      · rintro (rfl | rfl | ⟨-, -, h⟩) <;> assumption
    have hU1 : c ∉ insert c' ((T.erase c).erase c') := by
      simp only [mem_insert, mem_erase]; tauto
    have hU2 : c' ∉ (T.erase c).erase c' := by simp
    have e1 : #T = #((T.erase c).erase c') + 2 := by
      conv_lhs => rw [hT']
      rw [card_insert_of_notMem hU1, card_insert_of_notMem hU2]
    have e2 : ∏ d ∈ T, w d = w c * (w c' * ∏ d ∈ (T.erase c).erase c', w d) := by
      conv_lhs => rw [hT']
      rw [prod_insert hU1, prod_insert hU2]
    rw [e1, e2, prod_mul_distrib, prod_const, pow_add]
    ring

/-- **The weight of a box is at most a sum over non-adjacent pairs.** -/
theorem sum_nonAdj_le (B : Finset β) {w : β → ℝ} (hw : ∀ c ∈ B, 0 ≤ w c) :
    ∑ T ∈ B.powerset with NonAdjPair adj T, 2 ^ #T * ∏ c ∈ T, w c ≤
      4 * Real.exp (2 * ∑ c ∈ B, w c) * pairSum adj B w := by
  classical
  have hT : ∀ T ∈ B.powerset, 0 ≤ 2 ^ #T * ∏ c ∈ T, w c := fun T hT =>
    mul_nonneg (by positivity) (prod_nonneg fun c hc => hw c (mem_powerset.1 hT hc))
  -- every set with a non-adjacent pair is counted by one of its pairs
  have h0 : ∑ T ∈ B.powerset with NonAdjPair adj T, 2 ^ #T * ∏ c ∈ T, w c ≤
      ∑ T ∈ B.powerset, ∑ c ∈ B, ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c',
        if c ∈ T ∧ c' ∈ T then 2 ^ #T * ∏ d ∈ T, w d else 0 := by
    rw [sum_filter]
    refine sum_le_sum fun T hTm => ?_
    have hnn : ∀ c ∈ B, ∀ c' ∈ B.filter (fun c' => c ≠ c' ∧ ¬ adj c c'),
        0 ≤ if c ∈ T ∧ c' ∈ T then 2 ^ #T * ∏ d ∈ T, w d else 0 := fun c _ c' _ => by
      split_ifs
      · exact hT T hTm
      · exact le_rfl
    split_ifs with hp
    · obtain ⟨c, hc, c', hc', hne, hadj⟩ := hp
      have hcB := mem_powerset.1 hTm hc
      have hc'B := mem_powerset.1 hTm hc'
      calc 2 ^ #T * ∏ d ∈ T, w d
          = if c ∈ T ∧ c' ∈ T then 2 ^ #T * ∏ d ∈ T, w d else 0 := by
            simp only [hc, hc', and_self, ↓reduceIte]
        _ ≤ ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c',
              if c ∈ T ∧ c' ∈ T then 2 ^ #T * ∏ d ∈ T, w d else 0 :=
            single_le_sum (hnn c hcB) (mem_filter.2 ⟨hc'B, hne, hadj⟩)
        _ ≤ _ := single_le_sum (f := fun c => ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c',
              if c ∈ T ∧ c' ∈ T then 2 ^ #T * ∏ d ∈ T, w d else 0)
            (fun e he => sum_nonneg (hnn e he)) hcB
    · exact sum_nonneg fun c hc => sum_nonneg (hnn c hc)
  have h1 : ∑ T ∈ B.powerset with NonAdjPair adj T, 2 ^ #T * ∏ c ∈ T, w c ≤
      ∑ c ∈ B, ∑ c' ∈ B with c ≠ c' ∧ ¬ adj c c',
        ∑ T ∈ B.powerset with c ∈ T ∧ c' ∈ T, 2 ^ #T * ∏ d ∈ T, w d := by
    refine h0.trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c' _ => ?_
    rw [sum_filter]
  refine h1.trans ?_
  unfold pairSum
  rw [mul_sum]
  refine sum_le_sum fun c hc => ?_
  rw [mul_sum]
  refine sum_le_sum fun c' hc' => ?_
  obtain ⟨hc'B, hne, -⟩ := mem_filter.1 hc'
  rw [sum_superset_pair B hc hc'B hne]
  have hprod : ∏ d ∈ (B.erase c).erase c', (1 + 2 * w d) ≤ Real.exp (2 * ∑ c ∈ B, w c) := by
    calc ∏ d ∈ (B.erase c).erase c', (1 + 2 * w d)
        ≤ ∏ d ∈ (B.erase c).erase c', Real.exp (2 * w d) :=
          Finset.prod_le_prod₀ (fun d hd => by
            have := hw d (mem_erase.1 (mem_erase.1 hd).2).2; positivity)
            fun d _ => by linarith [Real.add_one_le_exp (2 * w d)]
      _ = Real.exp (2 * ∑ d ∈ (B.erase c).erase c', w d) := by rw [← Real.exp_sum, mul_sum]
      _ ≤ Real.exp (2 * ∑ c ∈ B, w c) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          exact sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (erase_subset _ _))
            fun d hd _ => hw d hd
  have hww : 0 ≤ w c * w c' := mul_nonneg (hw c hc) (hw c' hc'B)
  nlinarith [Real.exp_pos (2 * ∑ c ∈ B, w c)]

/-- **A large total weight forces a large sum over non-adjacent pairs.** -/
theorem sq_sum_le (B : Finset β) {w : β → ℝ} (hw0 : ∀ c ∈ B, 0 ≤ w c) (hw1 : ∀ c ∈ B, w c ≤ 1)
    {Δ : ℕ} (hΔ : ∀ c ∈ B, #(B.filter fun c' => c ≠ c' ∧ adj c c') ≤ Δ) :
    (∑ c ∈ B, w c) ^ 2 ≤ (1 + Δ) * ∑ c ∈ B, w c + pairSum adj B w := by
  rw [sq, sum_mul_sum, pairSum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  rw [← sum_filter_add_sum_filter_not B (fun c' => c ≠ c' ∧ ¬ adj c c')]
  have hcard : #(B.filter fun c' => ¬ (c ≠ c' ∧ ¬ adj c c')) ≤ 1 + Δ := by
    calc #(B.filter fun c' => ¬ (c ≠ c' ∧ ¬ adj c c'))
        ≤ #(insert c (B.filter fun c' => c ≠ c' ∧ adj c c')) := by
          refine card_le_card fun c' hc' => ?_
          simp only [mem_filter, mem_insert, not_and, not_not] at hc' ⊢
          by_cases e : c = c'
          · exact Or.inl e.symm
          · exact Or.inr ⟨hc'.1, e, hc'.2 e⟩
      _ ≤ #(B.filter fun c' => c ≠ c' ∧ adj c c') + 1 := card_insert_le _ _
      _ ≤ 1 + Δ := by have := hΔ c hc; omega
  have hbound : ∑ c' ∈ B.filter (fun c' => ¬ (c ≠ c' ∧ ¬ adj c c')), w c * w c' ≤
      (1 + Δ) * w c := by
    calc ∑ c' ∈ B.filter (fun c' => ¬ (c ≠ c' ∧ ¬ adj c c')), w c * w c'
        ≤ ∑ c' ∈ B.filter (fun c' => ¬ (c ≠ c' ∧ ¬ adj c c')), w c * 1 :=
          sum_le_sum fun c' hc' =>
            mul_le_mul_of_nonneg_left (hw1 c' (mem_filter.1 hc').1) (hw0 c hc)
      _ = (#(B.filter fun c' => ¬ (c ≠ c' ∧ ¬ adj c c')) : ℝ) * w c := by
          rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (1 + Δ) * w c := by
          refine mul_le_mul_of_nonneg_right ?_ (hw0 c hc)
          exact_mod_cast hcard
  linarith

end Declared

end SignedNoise
