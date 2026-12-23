/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Sidon sets

A finite set `A ⊆ ℕ` is a **Sidon set** if all pairwise sums `a + b` (`a ≤ b`) are distinct;
equivalently all positive differences `a - b` are distinct.

* `SidonSets.diff_inj`: positive differences of a Sidon set are distinct.
* `SidonSets.card_mul_pred_le`: if `A ⊆ [0, n)` is Sidon with `k` elements then
  `k (k - 1) ≤ 2 (n - 1)`, so `k ≲ √(2n)`.
* `SidonSets.lindstrom`: the window bound (Erdős–Turán 1941, Lindström 1969): for every
  `m ≥ 1`,
  `k² m ≤ (n + m - 1)(m - 1) + (n + m - 1) k`.
  Choosing `m ≈ n^{3/4}` gives `k ≤ √n + O(n^{1/4})`, the correct leading term.

The window bound counts, over the `n + m - 1` windows of length `m`, the ordered pairs of
elements in a common window: a pair at distance `δ < m` lies in `m - δ` windows and distinct
pairs have distinct distances, so the count is at most `m (m - 1)`; Cauchy–Schwarz on the
window occupancies, which sum to `k m`, gives the bound.

## References

* P. Erdős, P. Turán, *On a problem of Sidon in additive number theory*, J. London Math. Soc.
  16 (1941).
* B. Lindström, *An inequality for B₂-sequences*, J. Combin. Theory 6 (1969).
-/

namespace SidonSets

open Finset

/-- `A` is a Sidon set. -/
def IsSidon (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

variable {A : Finset ℕ}

/-- Positive differences of a Sidon set are distinct. -/
theorem diff_inj (hA : IsSidon A) {a b c d : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (hab : b < a) (hcd : d < c) (h : a - b = c - d) : a = c ∧ b = d := by
  rcases hA a ha d hd c hc b hb (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · omega

/-- The ordered pairs `(a, b)` of `A` with `b < a`. -/
def P (A : Finset ℕ) : Finset (ℕ × ℕ) := A.offDiag.filter fun p => p.2 < p.1

theorem two_mul_card_P (A : Finset ℕ) : 2 * (P A).card = A.card * A.card - A.card := by
  rw [← offDiag_card]
  have hsplit : A.offDiag = P A ∪ A.offDiag.filter fun p => p.1 < p.2 := by
    ext p
    simp only [P, mem_union, mem_filter, mem_offDiag]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_gt_of_ne h3 with h | h
      · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
      · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  have hdisj : Disjoint (P A) (A.offDiag.filter fun p => p.1 < p.2) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [P, mem_filter] at hp hp'
    omega
  have hswap : (A.offDiag.filter fun p => p.1 < p.2).card = (P A).card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      simp only [P, coe_filter, Set.mem_ofPred_eq, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
    · intro p hp
      simp only [P, coe_filter, Set.mem_ofPred_eq, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
  rw [hsplit, card_union_of_disjoint hdisj, hswap]
  ring

theorem diff_injOn (hA : IsSidon A) : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (P A) := by
  intro p hp q hq h
  simp only [P, coe_filter, mem_offDiag, Set.mem_ofPred_eq] at hp hq
  obtain ⟨h1, h2⟩ := diff_inj hA hp.1.1 hp.1.2.1 hq.1.1 hq.1.2.1 hp.2 hq.2 h
  exact Prod.ext h1 h2

/-- **The difference bound.** A Sidon set in `[0, n)` with `k` elements has
`k (k - 1) ≤ 2 (n - 1)`. -/
theorem card_mul_pred_le (hA : IsSidon A) {n : ℕ} (hn : ∀ a ∈ A, a < n) :
    A.card * (A.card - 1) ≤ 2 * (n - 1) := by
  have hmap : ∀ p ∈ P A, p.1 - p.2 ∈ Ico 1 n := by
    intro p hp
    simp only [P, mem_filter, mem_offDiag] at hp
    have := hn _ hp.1.1
    rw [mem_Ico]; omega
  have := card_le_card_of_injOn _ hmap (diff_injOn hA)
  rw [Nat.card_Ico] at this
  have h2 := two_mul_card_P A
  have : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_one]
  omega

/-- `∑_{1 ≤ δ < m} (m - δ)`, doubled, is `m (m - 1)`. -/
theorem two_mul_sum_Ico (m : ℕ) : 2 * ∑ δ ∈ Ico 1 m, (m - δ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [sum_Ico_succ_top (by omega : 1 ≤ m)]
    have : ∑ δ ∈ Ico 1 m, (m + 1 - δ) = ∑ δ ∈ Ico 1 m, (m - δ) + (m - 1) := by
      rw [← Nat.card_Ico 1 m, card_eq_sum_ones, ← sum_add_distrib]
      refine sum_congr rfl fun δ hδ => ?_
      rw [mem_Ico] at hδ; omega
    rw [this, Nat.add_sub_cancel_left, mul_add, mul_add, ih]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

/-- The occupancy of the window `(t - m, t]`. -/
def occ (A : Finset ℕ) (m t : ℕ) : ℕ := (A.filter fun a => a ≤ t ∧ t < a + m).card

theorem sum_occ {n m : ℕ} (hn : ∀ a ∈ A, a < n) :
    ∑ t ∈ range (n + m - 1), occ A m t = A.card * m := by
  simp_rw [occ, card_eq_sum_ones, sum_filter]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have han := hn a ha
  rw [← sum_filter, ← card_eq_sum_ones, one_mul]
  have : (range (n + m - 1)).filter (fun t => a ≤ t ∧ t < a + m) = Ico a (a + m) := by
    ext t; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem sum_occ_pairs (hA : IsSidon A) {n m : ℕ} :
    ∑ t ∈ range (n + m - 1), occ A m t * (occ A m t - 1) ≤ m * (m - 1) := by
  classical
  have hocc : ∀ t, occ A m t * (occ A m t - 1) =
      (A.offDiag.filter fun p => (p.1 ≤ t ∧ t < p.1 + m) ∧ (p.2 ≤ t ∧ t < p.2 + m)).card := by
    intro t
    rw [occ, Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext p; simp only [mem_offDiag, mem_filter]; tauto
  simp_rw [hocc, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  -- each ordered pair lies in at most `m - |a - b|` windows
  have hpair : ∀ p ∈ A.offDiag, ∑ t ∈ range (n + m - 1),
      (if (p.1 ≤ t ∧ t < p.1 + m) ∧ (p.2 ≤ t ∧ t < p.2 + m) then 1 else 0) ≤
        m - (max p.1 p.2 - min p.1 p.2) := by
    intro p _
    rw [← sum_filter, ← card_eq_sum_ones]
    calc _ ≤ (Ico (max p.1 p.2) (min p.1 p.2 + m)).card := by
          refine card_le_card fun t ht => ?_
          simp only [mem_filter, mem_range, mem_Ico] at ht ⊢
          omega
      _ = _ := by rw [Nat.card_Ico]; omega
  refine (sum_le_sum hpair).trans ?_
  -- split into the two orientations
  have hsplit : A.offDiag = P A ∪ (P A).image Prod.swap := by
    ext p
    simp only [P, mem_union, mem_filter, mem_offDiag, mem_image, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.lt_or_gt_of_ne h3 with h | h
      · exact Or.inr ⟨p.2, p.1, ⟨⟨h2, h1, fun e => h3 e.symm⟩, h⟩, rfl⟩
      · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · rintro (⟨h, -⟩ | ⟨a, b, ⟨⟨h1, h2, h3⟩, -⟩, rfl⟩)
      · exact h
      · exact ⟨h2, h1, fun e => h3 e.symm⟩
  have hdisj : Disjoint (P A) ((P A).image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
    simp only [P, mem_filter, Prod.fst_swap, Prod.snd_swap] at hp hq
    omega
  rw [hsplit, sum_union hdisj, sum_image (fun p _ q _ h => Prod.swap_injective h)]
  have hsym : ∀ p : ℕ × ℕ, m - (max p.swap.1 p.swap.2 - min p.swap.1 p.swap.2) =
      m - (max p.1 p.2 - min p.1 p.2) := fun p => by
    simp only [Prod.fst_swap, Prod.snd_swap, max_comm, min_comm]
  simp_rw [hsym]
  have hone : ∑ p ∈ P A, (m - (max p.1 p.2 - min p.1 p.2)) ≤ ∑ δ ∈ Ico 1 m, (m - δ) := by
    have heq : ∀ p ∈ P A, m - (max p.1 p.2 - min p.1 p.2) = m - (p.1 - p.2) := by
      intro p hp
      simp only [P, mem_filter] at hp
      rw [max_eq_left hp.2.le, min_eq_right hp.2.le]
    rw [sum_congr rfl heq, ← sum_image (f := fun δ => m - δ) (diff_injOn hA)]
    calc ∑ δ ∈ (P A).image (fun p => p.1 - p.2), (m - δ)
        = ∑ δ ∈ ((P A).image (fun p => p.1 - p.2)).filter (· < m), (m - δ) := by
          rw [sum_filter_of_ne]
          intro δ _ h
          by_contra hlt
          exact h (by omega)
      _ ≤ ∑ δ ∈ Ico 1 m, (m - δ) := by
          refine sum_le_sum_of_subset fun δ hδ => ?_
          simp only [mem_filter, mem_image, P, mem_offDiag] at hδ
          obtain ⟨⟨p, ⟨-, hp⟩, rfl⟩, hlt⟩ := hδ
          rw [mem_Ico]; omega
  have := two_mul_sum_Ico m
  omega

/-- **The Erdős–Turán–Lindström window bound.** If `A ⊆ [0, n)` is a Sidon set with `k`
elements, then for every `m ≥ 1`, `k² m ≤ (n + m - 1)(m - 1) + (n + m - 1) k`. -/
theorem lindstrom (hA : IsSidon A) {n m : ℕ} (hn : ∀ a ∈ A, a < n) (hm : 1 ≤ m) :
    A.card ^ 2 * m ≤ (n + m - 1) * (m - 1) + (n + m - 1) * A.card := by
  set W := n + m - 1
  have hcs := sq_sum_le_card_mul_sum_sq (s := range W) (f := occ A m)
  rw [sum_occ hn, card_range] at hcs
  have hsq : ∑ t ∈ range W, occ A m t ^ 2 ≤ m * (m - 1) + A.card * m := by
    have h1 : ∑ t ∈ range W, occ A m t ^ 2 =
        ∑ t ∈ range W, occ A m t * (occ A m t - 1) + ∑ t ∈ range W, occ A m t := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rcases Nat.eq_zero_or_pos (occ A m t) with h | h
      · rw [h]; simp
      · rw [sq, Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h)]
    rw [h1, sum_occ hn]
    exact Nat.add_le_add_right (sum_occ_pairs hA) _
  have key : m * (A.card ^ 2 * m) ≤ m * (W * (m - 1) + W * A.card) := by
    calc m * (A.card ^ 2 * m) = (A.card * m) ^ 2 := by ring
      _ ≤ W * ∑ t ∈ range W, occ A m t ^ 2 := hcs
      _ ≤ W * (m * (m - 1) + A.card * m) := Nat.mul_le_mul_left _ hsq
      _ = m * (W * (m - 1) + W * A.card) := by ring
  exact Nat.le_of_mul_le_mul_left key (by omega)

end SidonSets
