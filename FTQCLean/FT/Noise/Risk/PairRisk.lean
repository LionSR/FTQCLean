/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.MinimalRisk

/-!
# A sharp alternative between single failures and double failures

Suppose all singletons in `B` and a family of pairs outside
`B` can fail. If the number of pairs plus `(n-1)|B|` is at least
`n choose 2`, the worst-case risk is no smaller than the sharp
two-fault tail. No constraint on the rate other than nonnegativity
is used in the lower bound.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {p x y ε : ℝ} {n : ℕ}
  {P : Finset X → Prop} {B : Finset X} {H : Finset (Finset X)}

/-- The one- and two-set factorial moment prices, before clipping at one. -/
noncomputable def pairPrice (n : ℕ) (p : ℝ) :=
  min (n.choose 2 * p ^ 2) (n * p / 2)

theorem twice_choose (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  cases n with
  | zero => decide
  | succ n => simpa using (Nat.add_one_mul_choose_eq n 1).symm

/-- Uniform mass that fits both the first and second moments. -/
noncomputable def pairShare (n : ℕ) (p : ℝ) :=
  min (p ^ 2) (p / ((n - 1 : ℕ) : ℝ))

theorem pairShare_pos (hn : 2 ≤ n) (hp : 0 < p) : 0 < pairShare n p := by
  have : 0 < n - 1 := by omega
  unfold pairShare
  positivity

/-- Equal-mass witness for the two-set minimax price. -/
theorem pairShare_bound (hn : 2 ≤ n) (hp : 0 ≤ p) :
    0 ≤ pairShare n p ∧ pairShare n p ≤ p ^ 2 ∧ ((n - 1 : ℕ) : ℝ) * pairShare n p ≤ p ∧
      pairPrice n p ≤ n.choose 2 * pairShare n p := by
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast (by omega : 0 < n - 1)
  unfold pairShare
  refine ⟨by positivity, min_le_left _ _, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  change pairPrice n p ≤ n.choose 2 * min (p ^ 2) (p / m)
  unfold pairPrice
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  have he : (n.choose 2 : ℝ) * 2 = n * m := by unfold m; exact_mod_cast twice_choose n
  apply min_le_min le_rfl
  rw [← mul_div_assoc, le_div_iff₀ hm]
  nlinarith [congrArg (· * p) he]

/-- The per-pair and per-singleton masses can be allocated on
disjoint sets of locations. -/
private theorem weighted_sets (H : Finset (Finset X)) (R : Finset X) (x : ℝ) :
    ∑ S with R ⊆ S, (if S ∈ H then x else 0) = #({S ∈ H | R ⊆ S}) * x := by
  rw [← sum_filter, filter_filter]
  rw [show univ.filter (fun S => R ⊆ S ∧ S ∈ H) = H.filter (R ⊆ ·) by ext; simp [and_comm]]
  rw [sum_const, nsmul_eq_mul]

/-- Equal-mass test for a family with a bound on the number of
extensions of each nonempty set. The event need not be monotone. -/
theorem EventBudget.same_price (hP : EventBudget P p ε) (he : ε < 1) (hx : 0 ≤ x)
    (hf : ∀ U ∈ H, P U)
    (hh : ∀ R : Finset X, R.Nonempty → #({S ∈ H | R ⊆ S}) * x ≤ p ^ R.card) :
    #H * x ≤ ε := by
  classical
  let w (S : Finset X) := if S ∈ H then x else 0
  have hw (S) : 0 ≤ w S := by unfold w; split <;> simp [hx]
  have hm := hP.unnormalized he hw (fun R hr =>
    (weighted_sets H R x).trans_le (hh R hr))
  have hi := sum_le_sum_of_subset_of_nonneg
    (show H ⊆ univ.filter P from fun _ h => mem_filter.mpr ⟨mem_univ _, hf _ h⟩)
    (fun U _ _ => hw U)
  refine le_trans (le_of_eq ?_) (hi.trans hm)
  rw [sum_congr rfl (show ∀ U ∈ H, w U = x from fun U hu => ite_eq_left hu),
    sum_const, nsmul_eq_mul]

private theorem weighted_le {t : ℕ} (hs : H ⊆ B.powersetCard t)
    (hx : 0 ≤ x) {R : Finset X} (hr : R.Nonempty)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ t → ((B.card - i).choose (t - i) : ℝ) * x ≤ p ^ i)
    (hp : 0 ≤ p) : ∑ S with R ⊆ S, (if S ∈ H then x else 0) ≤ p ^ R.card := by
  rw [weighted_sets]
  rcases (H.filter (R ⊆ ·)).eq_empty_or_nonempty with he | he
  · rw [he, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨U, hu⟩ := he
  obtain ⟨hm, hh⟩ := mem_filter.mp hu
  obtain ⟨hv, ht⟩ := mem_powersetCard.mp (hs hm)
  have hl : R.card ≤ t := (card_le_card hh).trans_eq ht
  apply le_trans _ (h _ (card_pos.mpr hr) hl)
  apply mul_le_mul_of_nonneg_right _ hx
  rw [← card_filter_powersetCard_subset R B t (hh.trans hv) hl]
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))

private theorem weighted_zero {t : ℕ} (hs : H ⊆ B.powersetCard t)
    {R : Finset X} (hr : ¬R ⊆ B) (x : ℝ) :
    ∑ S with R ⊆ S, (if S ∈ H then x else 0) = 0 := by
  refine sum_eq_zero fun S hS => ite_eq_right (fun hi => ?_)
  exact hr ((mem_filter.mp hS).2.trans (mem_powersetCard.mp (hs hi)).1)

/-- A joint test on singletons in a sacrificed region and
pairs wholly outside that region. Independent nonnegative
prices may be used on the two components. -/
theorem EventBudget.mixed_pairs (hP : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hb : ∀ i ∈ B, P {i}) (hs : H ⊆ (Bᶜ).powersetCard 2) (hf : ∀ U ∈ H, P U)
    (hx : 0 ≤ x) (hx' : x ≤ p ^ 2) (hm : ((#Bᶜ - 1 : ℕ) : ℝ) * x ≤ p)
    (hy' : 0 ≤ y) (hy : y ≤ p) : #B * y + #H * x ≤ ε := by
  classical
  let W := B.powersetCard 1
  let w (S : Finset X) := (if S ∈ W then y else 0) + if S ∈ H then x else 0
  have hw (S) : 0 ≤ w S := by unfold w; split_ifs <;> positivity
  have hw' (R : Finset X) (hr : R.Nonempty) : ∑ S with R ⊆ S, w S ≤ p ^ R.card := by
    unfold w
    rw [sum_add_distrib]
    by_cases hl : R ⊆ B
    · have ht : ¬R ⊆ Bᶜ := by
        obtain ⟨i, hi⟩ := hr
        exact fun h => mem_compl.mp (h hi) (hl hi)
      rw [weighted_zero hs ht, add_zero]
      apply weighted_le (B := B) (t := 1) (Subset.refl _) hy' hr _ hp
      intro i hi hu
      rw [show i = 1 by omega]
      simpa using hy
    rw [weighted_zero (B := B) (t := 1) (Subset.refl _) hl, zero_add]
    apply weighted_le hs hx hr _ hp
    intro i hi hu
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right, pow_one]
      exact hm
    simpa using hx'
  have hh := hP.unnormalized he hw hw'
  have hh' : ∑ S, w S ≤ ε := by
    refine le_trans (le_of_eq ?_) hh
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split
    · rfl
    next hu =>
      have hv : U ∉ W := by
        intro hm
        obtain ⟨hl, ht⟩ := mem_powersetCard.mp hm
        obtain ⟨i, rfl⟩ := card_eq_one.mp ht
        exact hu (hb i (hl (mem_singleton_self _)))
      simp [w, hv, show U ∉ H from fun hm => hu (hf _ hm)]
  simp only [w, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, W, card_powersetCard, Nat.choose_one_right] at hh'
  exact hh'

theorem EventBudget.pairs (hP : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 2 ≤ Fintype.card X) (hb : ∀ i ∈ B, P {i})
    (hs : H ⊆ (Bᶜ).powersetCard 2) (hf : ∀ U ∈ H, P U)
    (hc : (Fintype.card X).choose 2 ≤ B.card * (Fintype.card X - 1) + H.card) :
    pairPrice (Fintype.card X) p ≤ ε := by
  let x := pairShare (Fintype.card X) p
  obtain ⟨hx, hx', hy, hq⟩ := pairShare_bound hn hp
  let y := ((Fintype.card X - 1 : ℕ) : ℝ) * x
  have hy' : 0 ≤ y := by unfold y; positivity
  have hh' := hP.mixed_pairs he hp hb hs hf hx hx'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Nat.sub_le_sub_right (card_le_univ Bᶜ) 1)) hx).trans hy) hy' hy
  refine hq.trans (le_trans ?_ hh')
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) hx
  rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc] at h
  exact h

/-- Upper bound from the first two factorial moments. -/
theorem Count.sharp_two_le (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    sharp n 2 p ≤ pairPrice n p := by
  apply le_min
  · simpa [bound, sharp] using minimum hn hp hp' _ (by decide : 2 ≤ 2)
  simpa [bound, sharp] using minimum hn hp hp' _ (by decide : 1 ≤ 2)

/-- A trade between losing singleton supports and gaining pairs.
The numerical condition uses just the number of successful pairs
outside the bad singletons. -/
theorem EventBudget.trade [DecidablePred P] (hP : EventBudget P p ε)
    (he : ε < 1) (hp : 0 ≤ p) (hn : 2 ≤ Fintype.card X) (hb : ∀ i ∈ B, P {i})
    (hg : #((Bᶜ).powersetCard 2 |>.filter fun U => ¬P U) * 2 ≤ B.card * B.card - B.card) :
    pairPrice (Fintype.card X) p ≤ ε := by
  let D := (Bᶜ).powersetCard 2
  let H := D.filter P
  apply hP.pairs (B := B) (H := H) he hp hn hb (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hx : #H + #(D.filter fun U => ¬P U) = ((Bᶜ).card).choose 2 := by
    rw [show #H + #(D.filter fun U => ¬P U) = #D from card_filter_add_card_filter_not P]
    exact card_powersetCard _ _
  have hc := twice_choose (Bᶜ).card
  have ht := twice_choose (Fintype.card X)
  rw [Nat.mul_sub, mul_one] at hc ht
  have ho := Nat.le_mul_self B.card
  have hi := Nat.le_mul_self (Bᶜ).card
  have hl := Nat.le_mul_self (Fintype.card X)
  have heq : (Bᶜ).card + B.card = Fintype.card X := by
    rw [card_compl]; have := card_le_univ B; omega
  have ha : B.card * (Fintype.card X - 1) + B.card = B.card * Fintype.card X := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith)]
  change #(D.filter fun U => ¬P U) * 2 ≤ _ at hg
  have hsq := congrArg (· ^ 2) heq
  have hmx := congrArg (B.card * ·) heq
  have h₁ : ((Bᶜ).card).choose 2 * 2 + (Bᶜ).card = (Bᶜ).card * (Bᶜ).card := by omega
  have h₂ : (Fintype.card X).choose 2 * 2 + Fintype.card X =
      Fintype.card X * Fintype.card X := by omega
  have h₃ : #(D.filter fun U => ¬P U) * 2 + B.card ≤ B.card * B.card := by omega
  linarith

end IsLocalStochastic
