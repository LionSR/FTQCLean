/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MemoryAnswerRank
import FTQCLean.FT.Noise.PairCoverRisk
import FTQCLean.Stabilizer.StarRigidity

/-!
# One-site reduction of optimal mandatory-answer risk

With at most `6n-4` addresses, even a degenerate memory that
can sacrifice singleton faults must pay the two-error risk on
`n-1` sites. The result holds at all rates. The proof uses an
edge cover if every singleton survives, and a mixed singleton
and pair witness otherwise.
-/

open Finset IsLocalStochastic Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {A : Finset (Finset ι)} {X : Finset ι} {n a g d : ℕ}

/-- The low-rank pivot bound guarantees enough unused pairs
for an edge cover of the surviving graph. -/
theorem CorrectsFamily.edge_cover_add (h : S.CorrectsFamily (univ.supportBall 1 ∪ A))
    (ha : A ⊆ (univ : Finset ι).powersetCard 2) (hn : 18 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι)
    (hd : d = 0 ∨ (8 * d + 2 ≤ Fintype.card ι ∧ ∀ z ∈ S.hat, weight z ≠ 1)) :
    2 * #A + Fintype.card ι + 2 * d ≤ 2 * (Fintype.card ι - 1) + #(A.biUnion id) := by
  obtain ⟨i, hi⟩ := h.degree ha (by simpa) (by rw [card_univ]; omega)
  rw [card_univ] at hi
  have hh := pair_degree (A := A) (fun U hu => (mem_powersetCard.mp (ha hu)).2) i
  have ht := card_le_univ (A.biUnion id)
  rcases hd with he | ⟨he, hf⟩
  · omega
  have hb : S.LayerBudget 1 #A := ⟨A, ha, le_rfl, h⟩
  have := hb.without_fixed hn hr hf
  omega

private theorem sacrificed_cost (hn : 128 ≤ n) (ha : 0 < a) (hx : a ≤ n)
    (hg : g ≤ (n - a).choose 2) (hu : g + 4 ≤ 6 * n)
    (hd : 8 * d ≤ n) (hl : 3 * a < n → g + 2 + d ≤ n) :
    (n - 1).choose 2 + d ≤ a * (n - 2) + ((n - a).choose 2 - g) := by
  have ht : 2 * g + 3 * a + 2 + 2 * d ≤ 2 * n + a * a := by
    rcases lt_or_ge (3 * a) n with h | h
    · have := hl h
      rcases (by omega : a = 1 ∨ 2 ≤ a) with he | he
      · rw [he]; omega
      nlinarith
    have : 43 ≤ a := by omega
    nlinarith
  have twice (m : ℕ) : m.choose 2 * 2 + m = m * m := by
    rw [twice_choose, Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_self _)]
  have h₁ := Nat.sub_add_cancel hx
  have h₂ := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have h₃ := Nat.sub_add_cancel (by omega : 2 ≤ n)
  have hs := congrArg (· ^ 2) h₁
  have hs' := congrArg (· ^ 2) h₂
  have hm := congrArg (a * ·) h₁
  have hm' := congrArg (a * ·) h₃
  have hw := Nat.sub_add_cancel hg
  linarith only [twice (n - 1), twice (n - a), h₁, h₂, hs, hs', hm, hm', hw, ht]

theorem CorrectsFamily.sacrificed_add (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hn : 128 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) (hx : #X < Fintype.card ι)
    (hd : d = 0 ∨ (8 * d + 2 ≤ Fintype.card ι ∧ ∀ z ∈ S.hat, weight z ≠ 1)) :
    (Fintype.card ι - 1).choose 2 + d ≤
      (Fintype.card ι - #X) * (Fintype.card ι - 2) + ((#X).choose 2 - #A) := by
  have hh : #A ≤ 2 ^ S.rank := (card_le_card subset_union_right).trans h.packing
  have he := Nat.sub_sub_self hx.le
  have hb := card_le_card ha
  rw [card_powersetCard] at hb
  suffices h₁ : (Fintype.card ι - 1).choose 2 + d ≤
      (Fintype.card ι - #X) * (Fintype.card ι - 2) +
        ((Fintype.card ι - (Fintype.card ι - #X)).choose 2 - #A) by rwa [he] at h₁
  have hb' : 8 * d ≤ Fintype.card ι := by rcases hd with h | h <;> omega
  apply sacrificed_cost hn (by omega) (by omega) (by rwa [he]) (by omega) hb'
  intro hl
  rcases hd with h₀ | ⟨h₀, hf⟩
  case inr =>
    by_contra! hv
    obtain ⟨z, hz, hw⟩ := h.force_site ha (by omega) (by omega) (by omega)
    exact hf z hz hw
  obtain ⟨i, hi⟩ := h.degree ha (by omega) (by omega)
  have hm := pair_degree (A := A) (fun U hu => (mem_powersetCard.mp (ha hu)).2) i
  have hs : A.biUnion id ⊆ X := by
    intro j hj
    obtain ⟨U, hu, hv⟩ := mem_biUnion.mp hj
    exact (mem_powersetCard.mp (ha hu)).1 hv
  have := card_le_card hs
  omega

namespace Memory

variable {P : Finset ι → Prop} {p δ : ℝ}

/-- An all-rate, low-rank converse with no distance or purity
assumption. -/
theorem ObstructionCover.star_lower_add (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : δ < 1) (hn : 128 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι)
    (hd : d = 0 ∨ (8 * d + 2 ≤ Fintype.card ι ∧ ∀ z ∈ S.hat, weight z ≠ 1)) :
    pairPrice (Fintype.card ι - 1) p + d * pairShare (Fintype.card ι - 1) p ≤ δ := by
  classical
  let B := univ.filter fun i => P {i}
  let D := Bᶜ.powersetCard 2
  let A := D.filter fun U => ¬P U
  have ha : A ⊆ Bᶜ.powersetCard 2 := filter_subset _ _
  have hh (U) (hU : U ∈ Bᶜ.supportBall 1 ∪ A) : ¬P U := by
    rcases mem_union.mp hU with hU | hU
    · obtain ⟨hi, ht⟩ := mem_supportBall.mp hU
      rcases eq_or_lt_of_le ht with hx | hx
      · obtain ⟨i, rfl⟩ := card_eq_one.mp hx
        exact fun hh => mem_compl.mp (hi (mem_singleton_self _))
          (mem_filter.mpr ⟨mem_univ _, hh⟩)
      intro hbad
      have := hc.point he hp hp' hbad
      rw [show #U = 0 by omega, pow_zero] at this
      exact he.not_ge this
    exact (mem_filter.mp hU).2
  have hg : S.CorrectsFamily (Bᶜ.supportBall 1 ∪ A) :=
    fun U hU V hV => h U V (hh U hU) (hh V hV)
  rcases B.eq_empty_or_nonempty with hz | hz
  · have hx : Bᶜ = (univ : Finset ι) := by rw [hz, compl_empty]
    rw [hx] at ha hg
    apply hc.edge_cover_add he hp (by omega) ha _ (hg.edge_cover_add ha (by omega) hr hd)
    intro U hu hU
    by_contra hh
    exact hU (mem_filter.mpr ⟨by unfold D; rwa [hx], hh⟩)
  let H := D.filter P
  have hB := card_pos.mpr hz
  have hX : #Bᶜ < Fintype.card ι := by rw [card_compl]; have := card_le_univ B; omega
  have hw := hg.sacrificed_add ha hn hr hX hd
  have hl : #H + #A = (#Bᶜ).choose 2 :=
    (card_filter_add_card_filter_not P).trans (card_powersetCard _ _)
  rw [show Fintype.card ι - #Bᶜ = #B by
    rw [card_compl, Nat.sub_sub_self (card_le_univ _)], ← hl, Nat.add_sub_cancel] at hw
  exact hc.sacrifice_add he hp (by omega) (fun _ hi => (mem_filter.mp hi).2) hz
    (filter_subset _ _) (fun _ hu => (mem_filter.mp hu).2) hw

theorem ObstructionCover.star_lower (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : δ < 1) (hn : 128 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) :
    pairPrice (Fintype.card ι - 1) p ≤ δ := by
  simpa using h.star_lower_add hc hp hp' he hn hr (d := 0) (.inl rfl)

/-- A quantitative penalty for forbidding all one-site checks.
At low rate the extra cost is at least `floor((n-2)/8) p²`. -/
theorem ObstructionCover.unfixed (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : δ < 1) (hn : 128 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) (hf : ∀ z ∈ S.hat, weight z ≠ 1) :
    pairPrice (Fintype.card ι - 1) p +
      (((Fintype.card ι - 2) / 8 : ℕ) : ℝ) * pairShare (Fintype.card ι - 1) p ≤ δ :=
  h.star_lower_add hc hp hp' he hn hr (.inr ⟨by omega, hf⟩)

/-- At all positive rates, equality below saturation forces a
weight-one stabilizer even without a specified distance. -/
theorem ObstructionCover.fixed (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 < p) (hp' : p ≤ 1) (he : δ < 1) (hn : 128 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) (ht : δ ≤ pairPrice (Fintype.card ι - 1) p) :
    ∃ z ∈ S.hat, weight z = 1 := by
  by_contra! hf
  have hh := h.star_lower_add hc hp.le hp' he hn hr (d := 1) (.inr ⟨by omega, hf⟩)
  have := pairShare_pos (by omega : 2 ≤ Fintype.card ι - 1) hp
  norm_num at hh
  linarith

theorem answerRank_star_all (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (he : δ < 1)
    (hn : 128 ≤ n) (hr : 2 ^ answerRank n p δ + 4 ≤ 6 * n) :
    pairPrice (n - 1) p ≤ δ := by
  obtain ⟨S, hs, P, h, hc⟩ := answerRank_attained n p hδ
  simpa using h.star_lower hc hp hp' he (by simpa) (by simpa [hs])

end Memory
end StabCode
