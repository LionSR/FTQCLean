/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.UpwardLYM
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Group.Action.Defs

/-!
# Equality cases of the local LYM inequality and of Sperner's theorem

Let `α` have `n` elements.

* **Local LYM, equality.** If `𝒜` is `r`-uniform with `r < n` and `|𝒜| (n - r) = |∂⁺ 𝒜| (r + 1)`,
  then `𝒜` is empty or the whole layer. In the double count of pairs `A ⊂ B`, every `B ∈ ∂⁺ 𝒜`
  must have all its `r`-subsets in `𝒜`. So `𝒜` is closed under exchanging one element, and
  exchanges connect any two `r`-sets.
* **Sperner, equality.** An antichain of the maximal size `C(n, ⌊n/2⌋)` is a middle layer. By LYM
  every member has size `⌊n/2⌋` or `⌈n/2⌉`. For odd `n` the two layers interact through the upper
  shadow, and the local equality case finishes the proof.

These are the equality cases listed as a TODO in `Mathlib.Combinatorics.SetFamily.LYM`.
-/

open Finset Nat
open scoped FinsetFamily

namespace SpernerEq

variable {α : Type*} [DecidableEq α] [Fintype α] {𝒜 : Finset (Finset α)} {r : ℕ}

omit [Fintype α] in
/-- Exchange-closed nonempty `r`-uniform families contain every `r`-set. -/
theorem eq_of_exchange (h𝒜 : (𝒜 : Set (Finset α)).Sized r) {A₀ : Finset α} (hA₀ : A₀ ∈ 𝒜)
    (hex : ∀ A ∈ 𝒜, ∀ x ∉ A, ∀ y ∈ A, (insert x A).erase y ∈ 𝒜) {C : Finset α}
    (hC : #C = r) : C ∈ 𝒜 := by
  suffices ∀ k, ∀ A ∈ 𝒜, #(C \ A) = k → C ∈ 𝒜 from this _ A₀ hA₀ rfl
  intro k
  induction k with
  | zero =>
    intro A hA hk
    have hCA : C ⊆ A := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)
    have : C = A := eq_of_subset_of_card_le hCA (by rw [h𝒜 hA, hC])
    exact this ▸ hA
  | succ k ih =>
    intro A hA hk
    obtain ⟨x, hx⟩ : (C \ A).Nonempty := card_pos.1 (by omega)
    rw [mem_sdiff] at hx
    have hAC : #(A \ C) = #(C \ A) := by
      have h1 := card_sdiff_add_card_inter A C
      have h2 := card_sdiff_add_card_inter C A
      rw [inter_comm] at h2
      rw [h𝒜 hA] at h1
      omega
    obtain ⟨y, hy⟩ : (A \ C).Nonempty := card_pos.1 (by omega)
    rw [mem_sdiff] at hy
    refine ih _ (hex A hA x hx.2 y hy.1) ?_
    have : C \ (insert x A).erase y = (C \ A).erase x := by
      ext z
      simp only [mem_sdiff, mem_erase, mem_insert]
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨fun e => ?_, hz, fun hzA => h ⟨fun e => ?_, Or.inr hzA⟩⟩
        · exact h ⟨fun e' => hy.2 (e' ▸ e ▸ hz), Or.inl e⟩
        · exact hy.2 (e ▸ hz)
      · rintro ⟨hzx, hz, hzA⟩
        refine ⟨hz, ?_⟩
        rintro ⟨-, e | e⟩
        · exact hzx e
        · exact hzA e
    rw [this, card_erase_of_mem (mem_sdiff.2 hx), hk]
    rfl

/-- **Local LYM, equality case.** If `𝒜` is `r`-uniform, `r < n` and
`|𝒜| (n - r) = |∂⁺ 𝒜| (r + 1)`, then `𝒜` is empty or the full layer. -/
theorem eq_empty_or_eq_of_card_mul_eq (h𝒜 : (𝒜 : Set (Finset α)).Sized r)
    (heq : #𝒜 * (Fintype.card α - r) = #(∂⁺ 𝒜) * (r + 1)) :
    𝒜 = ∅ ∨ 𝒜 = powersetCard r univ := by
  rcases 𝒜.eq_empty_or_nonempty with h | ⟨A₀, hA₀⟩
  · exact Or.inl h
  right
  have hup := h𝒜.upShadow
  -- each `A ∈ 𝒜` has at least `n - r` upper neighbours in `∂⁺ 𝒜`
  have habove : ∀ A ∈ 𝒜, Fintype.card α - r ≤ #((∂⁺ 𝒜).bipartiteAbove (· ⊆ ·) A) := by
    intro A hA
    have himg : (univ \ A).image (fun x => insert x A) ⊆ (∂⁺ 𝒜).bipartiteAbove (· ⊆ ·) A := by
      intro B hB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
      rw [mem_bipartiteAbove]
      exact ⟨insert_mem_upShadow hA (mem_sdiff.1 hx).2, subset_insert _ _⟩
    refine le_trans ?_ (card_le_card himg)
    rw [card_image_of_injOn, card_sdiff_of_subset (subset_univ _), card_univ, h𝒜 hA]
    intro x hx y hy hxy
    have hxA := (mem_sdiff.1 hx).2
    have : x ∈ insert y A := by
      have h := mem_insert_self x A
      simp only at hxy
      rwa [hxy] at h
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd h hxA
  -- each `B ∈ ∂⁺ 𝒜` has at most `r + 1` lower neighbours
  have hbelow : ∀ B ∈ ∂⁺ 𝒜, #(𝒜.bipartiteBelow (· ⊆ ·) B) ≤ r + 1 := by
    intro B hB
    have hsub : 𝒜.bipartiteBelow (· ⊆ ·) B ⊆ powersetCard r B := by
      intro A hA
      rw [mem_bipartiteBelow] at hA
      exact mem_powersetCard.2 ⟨hA.2, h𝒜 hA.1⟩
    refine (card_le_card hsub).trans ?_
    rw [card_powersetCard, hup hB, Nat.choose_succ_self_right]
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := 𝒜) (t := ∂⁺ 𝒜)
    (r := (· ⊆ ·))
  have hsum1 : #𝒜 * (Fintype.card α - r) ≤ ∑ A ∈ 𝒜, #((∂⁺ 𝒜).bipartiteAbove (· ⊆ ·) A) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum habove
  -- so every `B ∈ ∂⁺ 𝒜` has exactly `r + 1` lower neighbours
  have hfull : ∀ B ∈ ∂⁺ 𝒜, #(𝒜.bipartiteBelow (· ⊆ ·) B) = r + 1 := by
    have hle := sum_le_sum hbelow
    rw [sum_const, smul_eq_mul] at hle
    have hge : #(∂⁺ 𝒜) * (r + 1) ≤ ∑ B ∈ ∂⁺ 𝒜, #(𝒜.bipartiteBelow (· ⊆ ·) B) := by
      rw [← heq, ← hdc]
      exact hsum1
    have := (sum_eq_sum_iff_of_le hbelow).1 (le_antisymm (by
      rw [sum_const, smul_eq_mul]
      exact hle) (by rw [sum_const, smul_eq_mul]; exact hge))
    exact this
  -- hence `𝒜` is exchange-closed
  have hex : ∀ A ∈ 𝒜, ∀ x ∉ A, ∀ y ∈ A, (insert x A).erase y ∈ 𝒜 := by
    intro A hA x hx y hy
    have hB := insert_mem_upShadow hA hx
    have hsub : 𝒜.bipartiteBelow (· ⊆ ·) (insert x A) ⊆ powersetCard r (insert x A) := by
      intro A' hA'
      rw [mem_bipartiteBelow] at hA'
      exact mem_powersetCard.2 ⟨hA'.2, h𝒜 hA'.1⟩
    have heq' : 𝒜.bipartiteBelow (· ⊆ ·) (insert x A) = powersetCard r (insert x A) := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [hfull _ hB, card_powersetCard, card_insert_of_notMem hx, h𝒜 hA,
        Nat.choose_succ_self_right]
    have hmem : (insert x A).erase y ∈ powersetCard r (insert x A) := by
      rw [mem_powersetCard]
      refine ⟨erase_subset _ _, ?_⟩
      rw [card_erase_of_mem (mem_insert_of_mem hy), card_insert_of_notMem hx, h𝒜 hA]
      rfl
    rw [← heq', mem_bipartiteBelow] at hmem
    exact hmem.1
  ext C
  constructor
  · intro hC
    exact mem_powersetCard.2 ⟨subset_univ _, h𝒜 hC⟩
  · intro hC
    exact eq_of_exchange h𝒜 hA₀ hex (mem_powersetCard.1 hC).2

theorem choose_lt_succ {n k : ℕ} (hk : 2 * k + 2 ≤ n) : n.choose k < n.choose (k + 1) := by
  have h := choose_succ_right_eq n k
  have hpos : 0 < n.choose k := choose_pos (by omega)
  by_contra hle
  push Not at hle
  have : n.choose k * (n - k) ≤ n.choose k * (k + 1) := by
    rw [← h]
    exact Nat.mul_le_mul_right _ hle
  have := Nat.le_of_mul_le_mul_left this hpos
  omega

/-- `C(n, k) < C(n, ⌊n/2⌋)` unless `k` is `⌊n/2⌋` or `⌈n/2⌉`. -/
theorem choose_lt_middle {n k : ℕ} (hk : k ≤ n) (h1 : k ≠ n / 2) (h2 : k ≠ n - n / 2) :
    n.choose k < n.choose (n / 2) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · exact (choose_lt_succ (by omega)).trans_le (choose_le_middle _ _)
  · rw [← choose_symm hk]
    exact (choose_lt_succ (by omega)).trans_le (choose_le_middle _ _)

omit [DecidableEq α] in
/-- In a maximum antichain every member has size `⌊n/2⌋` or `⌈n/2⌉`. -/
theorem card_mem_middle (h𝒜 : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜))
    (hcard : #𝒜 = (Fintype.card α).choose (Fintype.card α / 2)) {A : Finset α} (hA : A ∈ 𝒜) :
    #A = Fintype.card α / 2 ∨ #A = Fintype.card α - Fintype.card α / 2 := by
  by_contra hne
  push Not at hne
  set n := Fintype.card α
  have hpos : ∀ B : Finset α, (0 : ℚ) < n.choose #B := fun B =>
    Nat.cast_pos.2 (choose_pos (card_le_univ B))
  have hlt : ∑ _B ∈ 𝒜, ((n.choose (n / 2) : ℕ) : ℚ)⁻¹ < ∑ B ∈ 𝒜, ((n.choose #B : ℕ) : ℚ)⁻¹ := by
    refine sum_lt_sum (fun B _ => ?_) ⟨A, hA, ?_⟩
    · exact inv_anti₀ (hpos B) (by exact_mod_cast choose_le_middle _ _)
    · exact inv_strictAnti₀ (hpos A)
        (by exact_mod_cast choose_lt_middle (card_le_univ A) hne.1 hne.2)
  have hlym := lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) h𝒜
  rw [sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ (by
    exact_mod_cast (choose_pos (Nat.div_le_self _ _)).ne')] at hlt
  exact absurd (hlt.trans_le hlym) (lt_irrefl _)

omit [DecidableEq α] in
/-- **Sperner's theorem, equality case.** An antichain of size `C(n, ⌊n/2⌋)` is the layer of size
`⌊n/2⌋` or the layer of size `⌈n/2⌉`. -/
theorem eq_middle_layer (h𝒜 : IsAntichain (· ⊆ ·) (SetLike.coe 𝒜))
    (hcard : #𝒜 = (Fintype.card α).choose (Fintype.card α / 2)) :
    𝒜 = powersetCard (Fintype.card α / 2) univ ∨
      𝒜 = powersetCard (Fintype.card α - Fintype.card α / 2) univ := by
  classical
  set n := Fintype.card α with hn
  set m := n / 2
  have hmid := fun A (hA : A ∈ 𝒜) => card_mem_middle h𝒜 hcard hA
  have hlayer : ∀ k, (𝒜.filter (#· = k)) ⊆ powersetCard k univ := fun k A hA =>
    mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hA).2⟩
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- even: a single middle layer
    have hm : n - m = m := by omega
    left
    refine eq_of_subset_of_card_le (fun A hA => mem_powersetCard.2 ⟨subset_univ _, ?_⟩) ?_
    · rcases hmid A hA with h | h
      · exact h
      · rw [h, hm]
    · rw [card_powersetCard, card_univ, hcard]
  · -- odd: `n = 2m + 1`
    have hm : m = t := by omega
    have hm' : n - m = m + 1 := by omega
    set 𝒜₀ := 𝒜.filter (#· = m)
    set 𝒜₁ := 𝒜.filter (#· = m + 1)
    have hsplit : #𝒜₀ + #𝒜₁ = #𝒜 := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun A _ h0 h1 => by omega)]
      congr 1
      ext A
      simp only [mem_union, mem_filter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hA
        rcases hmid A hA with h | h
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr ⟨hA, by rw [h, hm']⟩
    have hsized0 : (𝒜₀ : Set (Finset α)).Sized m := fun A hA => (mem_filter.1 hA).2
    have hdisj : Disjoint (∂⁺ 𝒜₀) 𝒜₁ := by
      rw [Finset.disjoint_left]
      intro B hB hB1
      obtain ⟨A, hA, a, ha, rfl⟩ := mem_upShadow_iff.1 hB
      have hne : A ≠ insert a A := fun e => ha (e ▸ mem_insert_self a A)
      exact h𝒜 (mem_filter.1 hA).1 (mem_filter.1 hB1).1 hne (subset_insert _ _)
    have hsub : ∂⁺ 𝒜₀ ∪ 𝒜₁ ⊆ powersetCard (m + 1) univ := by
      intro B hB
      rcases mem_union.1 hB with h | h
      · exact mem_powersetCard.2 ⟨subset_univ _, hsized0.upShadow h⟩
      · exact hlayer _ h
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_powersetCard, card_univ, ← hn] at hle
    have hsym : n.choose (m + 1) = n.choose m := by
      rw [← choose_symm (by omega : m + 1 ≤ n)]
      congr 1
      omega
    have hloc := UpwardLYM.card_mul_le_card_upShadow_mul hsized0
    rw [← hn, hm'] at hloc
    have hloc' := Nat.le_of_mul_le_mul_right hloc (Nat.succ_pos m)
    have heq : #𝒜₀ * (n - m) = #(∂⁺ 𝒜₀) * (m + 1) := by
      rw [hm']
      congr 1
      omega
    rcases eq_empty_or_eq_of_card_mul_eq hsized0 heq with h0 | h0
    · right
      refine eq_of_subset_of_card_le (fun A hA => mem_powersetCard.2 ⟨subset_univ _, ?_⟩) ?_
      · rcases hmid A hA with h | h
        · have : A ∈ 𝒜₀ := mem_filter.2 ⟨hA, h⟩
          rw [h0] at this
          exact absurd this (notMem_empty _)
        · exact h
      · rw [card_powersetCard, card_univ, hcard, hm', hsym]
    · left
      have hsub' : powersetCard m univ ⊆ 𝒜 := by
        rw [← h0]
        exact filter_subset _ _
      refine (eq_of_subset_of_card_le hsub' ?_).symm
      rw [card_powersetCard, card_univ, hcard]

end SpernerEq
