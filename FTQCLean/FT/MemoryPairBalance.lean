/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemoryLayerTrade
import FTQCLean.FT.Noise.PairRisk
import FTQCLean.Stabilizer.LayerPivots

/-!
# A quadratic penalty for sacrificing single faults

In a minimax memory with `np ≤ 1`, sacrificing `a` singletons
forces the decoder to save an additional `choose (a+1) 2`
pairs among the surviving sites. This sharpens the linear
address bound even with arbitrary correlated local faults.
-/

open Finset QCode Symp IsLocalStochastic

namespace IsLocalStochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {p δ : ℝ} {b n a : ℕ}

theorem choose_complement (ha : a ≤ n) :
    n.choose 2 + (a + 1).choose 2 = (n - a).choose 2 + a * n := by
  have aux (m : ℕ) : m.choose 2 * 2 + m = m * m := by
    rw [twice_choose, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  have he := Nat.sub_add_cancel ha
  have h₁ := congrArg (· ^ 2) he
  have h₂ := congrArg (a * ·) he
  linarith only [aux n, aux (a + 1), aux (n - a), he, h₁, h₂]

/-- Losing `a` singles forces at least `b + a(a+1)/2` good
pairs among the other sites, with no shape assumption. -/
theorem EventBudget.surplus [DecidablePred P] (h : EventBudget P p δ)
    (hp : 0 ≤ p) (he : δ < 1) (hn : Fintype.card ι * p ≤ 1)
    (hu : δ + b * p ^ 2 < ((Fintype.card ι).choose 2 + 1) * p ^ 2)
    {B : Finset ι} (hb : ∀ i ∈ B, P {i}) :
    b + (#B + 1).choose 2 ≤ #((Bᶜ.powersetCard 2).filter fun U => ¬P U) := by
  let D := Bᶜ.powersetCard 2
  let H := D.filter P
  have hw : ((#Bᶜ - 1 : ℕ) : ℝ) * p ^ 2 ≤ p := by
    have hx : ((#Bᶜ - 1 : ℕ) : ℝ) * p ≤ 1 :=
      (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (card_le_univ _))) hp).trans hn
    linarith only [mul_le_mul_of_nonneg_right hx hp]
  have hc := h.mixed_pairs he hp hb (H := H) (filter_subset _ _) (fun _ hU =>
    (mem_filter.mp hU).2) (sq_nonneg p) le_rfl hw hp le_rfl
  have hh : #B * Fintype.card ι + #H + b ≤ (Fintype.card ι).choose 2 := by
    have ht : ((#B : ℝ) * Fintype.card ι + #H + b) * p ^ 2 <
        ((Fintype.card ι).choose 2 + 1) * p ^ 2 := by
      linarith only [hc, hu, mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (#B : ℝ) * p)]
    have := lt_of_mul_lt_mul_right ht (sq_nonneg p)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hv : #H + #(D.filter fun U => ¬P U) = (Fintype.card ι - #B).choose 2 := by
    rw [show #H + #(D.filter fun U => ¬P U) = #D from card_filter_add_card_filter_not P]
    unfold D
    rw [card_powersetCard, card_compl]
  have hx := choose_complement (card_le_univ B)
  change _ ≤ #(D.filter fun U => ¬P U)
  omega

end IsLocalStochastic

namespace StabCode.Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {S : StabCode ι} {b n a k : ℕ} {p δ : ℝ}

/-- The surviving singles and pairs form a simultaneous
correction promise, entirely within the surviving sites. -/
theorem ObstructionCover.subgraph (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (he : δ < 1) (hn : Fintype.card ι * p ≤ 1)
    (hu : δ + b * p ^ 2 < ((Fintype.card ι).choose 2 + 1) * p ^ 2) :
    ∃ (X : Finset ι) (A : Finset (Finset ι)), A ⊆ X.powersetCard 2 ∧
      b + (Fintype.card ι - #X + 1).choose 2 ≤ #A ∧ S.CorrectsFamily (X.supportBall 1 ∪ A) := by
  classical
  let B := univ.filter fun i => P {i}
  let A := (Bᶜ.powersetCard 2).filter fun U => ¬P U
  refine ⟨Bᶜ, A, filter_subset _ _, ?_, ?_⟩
  · rw [card_compl, Nat.sub_sub_self (card_le_univ B)]
    exact hc.surplus hp he hn hu (fun _ hi => (mem_filter.mp hi).2)
  have hh (U) (hU : U ∈ Bᶜ.supportBall 1 ∪ A) : ¬P U := by
    rcases mem_union.mp hU with hU | hU
    · obtain ⟨hi, ht⟩ := mem_supportBall.mp hU
      rcases eq_or_lt_of_le ht with hx | hx
      · obtain ⟨i, rfl⟩ := card_eq_one.mp hx
        exact fun hh => mem_compl.mp (hi (mem_singleton_self _))
          (mem_filter.mpr ⟨mem_univ _, hh⟩)
      exact hc.forces hp he hn (t := 0) (by simpa) (by omega)
    exact (mem_filter.mp hU).2
  exact fun U hU V hV => h U V (hh U hU) (hh V hV)

end StabCode.Memory
