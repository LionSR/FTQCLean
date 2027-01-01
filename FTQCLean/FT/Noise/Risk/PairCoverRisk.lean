/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.PairRisk
import FTQCLean.ForMathlib.Combinatorics.PairCover

/-!
# The one-site reduction of the two-fault tail

A new all-rate test. If all successful pairs can be covered by
an edge cover of at most `n-1` pairs, the remaining pairs have
enough capacity to realize the two-fault tail of a block on one
fewer site. A second bound handles the case where one or more
singletons can fail.
-/

open Finset

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {p ε : ℝ} {n d : ℕ}
  {P : Finset X → Prop} {H G : Finset (Finset X)} {B : Finset X}

/-- Every vertex has at least one incident pair removed, so
even the first-order local constraints permit the same uniform
witness as in the smaller block. -/
theorem EventBudget.degree_pairs_add (h : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 2 ≤ n) (hh : ∀ U ∈ H, #U = 2) (hf : ∀ U ∈ H, P U)
    (hm : n.choose 2 + d ≤ #H) (hd : ∀ i, #(H.filter (i ∈ ·)) ≤ n - 1) :
    pairPrice n p + d * pairShare n p ≤ ε := by
  let x := pairShare n p
  obtain ⟨hx, hx', hy, hq⟩ := pairShare_bound hn hp
  have hm' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm) hx
  rw [Nat.cast_add, add_mul] at hm'
  refine (add_le_add hq le_rfl).trans (hm'.trans (h.same_price he hx hf ?_))
  intro R hr
  rcases (H.filter (R ⊆ ·)).eq_empty_or_nonempty with hc | hc
  · rw [hc, card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨U, hu⟩ := hc
  obtain ⟨hu, hs⟩ := mem_filter.mp hu
  have ht := (card_le_card hs).trans_eq (hh U hu)
  have hv := card_pos.mpr hr
  rcases (by omega : #R = 1 ∨ #R = 2) with hr | hr
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hr
    simp only [card_singleton, pow_one, singleton_subset_iff]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd i)) hx).trans hy
  have hi : H.filter (R ⊆ ·) ⊆ {R} := by
    intro V hV
    obtain ⟨hV, hs⟩ := mem_filter.mp hV
    exact mem_singleton.mpr (eq_of_subset_of_card_le hs ((hh V hV).trans_le hr.ge)).symm
  have hv : (#(H.filter (R ⊆ ·)) : ℝ) ≤ 1 := by
    exact_mod_cast ((card_le_card hi).trans_eq (card_singleton _))
  rw [hr]
  exact (mul_le_of_le_one_left hx hv).trans hx'

/-- If the saved pairs extend to an edge cover within budget,
the complement is a uniform lower-bound witness for every rate. -/
theorem EventBudget.edge_cover_add (h : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 3 ≤ Fintype.card X) (hg : G ⊆ (univ : Finset X).powersetCard 2)
    (hf : ∀ U ∈ (univ : Finset X).powersetCard 2, U ∉ G → P U)
    (hc : 2 * #G + Fintype.card X + 2 * d ≤ 2 * (Fintype.card X - 1) + #(G.biUnion id)) :
    pairPrice (Fintype.card X - 1) p + d * pairShare (Fintype.card X - 1) p ≤ ε := by
  have hv := card_le_univ (G.biUnion id)
  obtain ⟨A, ha, hs, hw, hh⟩ := extend_pair_cover (by omega : 2 ≤ Fintype.card X)
    (k := Fintype.card X - 1 - d) hg (by omega)
  let H := (univ : Finset X).powersetCard 2 \ A
  refine h.degree_pairs_add he hp (by omega) (H := H)
    (fun U hu => (mem_powersetCard.mp (mem_sdiff.mp hu).1).2)
    (fun U hu => hf U (mem_sdiff.mp hu).1 fun hv => (mem_sdiff.mp hu).2 (hs hv)) ?_ ?_
  · unfold H
    rw [card_sdiff_of_subset ha, card_powersetCard, card_univ]
    have hi : (Fintype.card X).choose 2 =
        Fintype.card X - 1 + (Fintype.card X - 1).choose 2 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card X),
        Nat.choose_one_right] using Nat.choose_succ_succ (Fintype.card X - 1) 1
    omega
  intro i
  obtain ⟨V, hv, hi⟩ := hh i
  let D := ((univ : Finset X).powersetCard 2).filter (i ∈ ·)
  have hd : #D = Fintype.card X - 1 := by
    simpa [D] using card_filter_powersetCard_subset {i} (univ : Finset X) 2
      (subset_univ _) (by simp)
  have hm : V ∈ D := mem_filter.mpr ⟨ha hv, hi⟩
  rw [← hd, ← card_erase_of_mem hm]
  apply card_le_card
  intro U hu
  obtain ⟨hu, hi⟩ := mem_filter.mp hu
  obtain ⟨hu, hn⟩ := mem_sdiff.mp hu
  exact mem_erase.mpr ⟨fun he => hn (he.symm ▸ hv), mem_filter.mpr ⟨hu, hi⟩⟩

/-- With a nonempty set of sacrificed sites the pair price is
charged on the complement, and the single-site price is charged
on the sacrificed set. -/
theorem EventBudget.sacrifice_add (h : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 3 ≤ Fintype.card X) (hb : ∀ i ∈ B, P {i}) (hB : B.Nonempty)
    (hs : H ⊆ (Bᶜ).powersetCard 2) (hf : ∀ U ∈ H, P U)
    (hc : (Fintype.card X - 1).choose 2 + d ≤ #B * (Fintype.card X - 2) + #H) :
    pairPrice (Fintype.card X - 1) p + d * pairShare (Fintype.card X - 1) p ≤ ε := by
  obtain ⟨hx, hx', hy, hq⟩ := pairShare_bound (show 2 ≤ Fintype.card X - 1 by omega) hp
  rw [show Fintype.card X - 1 - 1 = Fintype.card X - 2 by omega] at hy
  have hl : #Bᶜ - 1 ≤ Fintype.card X - 2 := by
    rw [card_compl]
    have := card_pos.mpr hB
    omega
  have hh := h.mixed_pairs he hp hb hs hf hx hx'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hx).trans hy) (by positivity) hy
  refine (add_le_add hq le_rfl).trans (le_trans ?_ hh)
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) hx
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, add_mul, add_mul, mul_assoc] at hm
  exact hm

theorem EventBudget.edge_cover (h : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 3 ≤ Fintype.card X) (hg : G ⊆ (univ : Finset X).powersetCard 2)
    (hf : ∀ U ∈ (univ : Finset X).powersetCard 2, U ∉ G → P U)
    (hc : 2 * #G + Fintype.card X ≤ 2 * (Fintype.card X - 1) + #(G.biUnion id)) :
    pairPrice (Fintype.card X - 1) p ≤ ε := by
  simpa using h.edge_cover_add he hp hn hg hf (d := 0) (by simpa)

theorem EventBudget.sacrifice (h : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p)
    (hn : 3 ≤ Fintype.card X) (hb : ∀ i ∈ B, P {i}) (hB : B.Nonempty)
    (hs : H ⊆ (Bᶜ).powersetCard 2) (hf : ∀ U ∈ H, P U)
    (hc : (Fintype.card X - 1).choose 2 ≤ #B * (Fintype.card X - 2) + #H) :
    pairPrice (Fintype.card X - 1) p ≤ ε := by
  simpa using h.sacrifice_add he hp hn hb hB hs hf (d := 0) (by simpa)

end IsLocalStochastic
