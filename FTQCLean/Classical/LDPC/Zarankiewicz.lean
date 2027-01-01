/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.Design
import Mathlib.Algebra.Order.Chebyshev

/-!
# Tanner graphs without 4-cycles: the Reiman bound

A parity-check matrix whose Tanner graph has girth at least `6` (no `4`-cycles) is the same thing
as a family of checks `B` in which any two checks share at most one bit
(`DesignLDPC.IsPartialLinear`). This file bounds how dense such a matrix can be: this is the
**Zarankiewicz problem** for `K_{2,2}`.

**Theorem** (`DesignLDPC.sum_choose_two_le`). Each pair of bits lies in at most one check, so
`∑_b C(|b|, 2) ≤ C(n, 2)`. Dually (`DesignLDPC.sum_choose_two_deg_le`), two checks share at most one
bit, so `∑_x C(deg x, 2) ≤ C(m, 2)` where `deg x` is the number of checks on bit `x`.

**Corollaries.**

* **Reiman's bound** (`DesignLDPC.card_edges_sq_le`): the number of ones `e` of an `m × n`
  parity-check matrix with no `4`-cycle satisfies `e² ≤ m (e + n (n - 1))`, so `e = O(m + n√m)`.
* **Regular codes** (`DesignLDPC.card_mul_le_of_row_weight`,
  `DesignLDPC.card_mul_le_of_col_weight`):
  with row weight `k`, `m k (k - 1) ≤ n (n - 1)`; with column weight `j`, `n j (j - 1) ≤ m (m - 1)`.
* **Neighbourhood bounds** (`DesignLDPC.card_ge_of_deg`, `DesignLDPC.card_ge_of_card`): in a
  `(j, k)`-regular LDPC code of girth `6`, `n ≥ j (k - 1) + 1` and `m ≥ k (j - 1) + 1`.

## References

* I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. 9 (1958).
* R. G. Gallager, *Low-Density Parity-Check Codes*, MIT Press (1963).
-/

open Finset

namespace DesignLDPC

variable {X : Type*} [Fintype X]

/-- Each pair of bits lies in at most one check: `∑_b C(|b|, 2) ≤ C(n, 2)`. -/
theorem sum_choose_two_le {B : Finset (Finset X)} (hB : IsPartialLinear B) :
    ∑ b ∈ B, (#b).choose 2 ≤ (Fintype.card X).choose 2 := by
  classical
  have hdisj : (B : Set (Finset X)).PairwiseDisjoint (fun b => b.powersetCard 2) := by
    intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [mem_powersetCard] at hs hs'
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hs.2
    exact hne (hB b hb b' hb' p q hpq (hs.1 (by simp)) (hs.1 (by simp)) (hs'.1 (by simp))
      (hs'.1 (by simp)))
  calc ∑ b ∈ B, (#b).choose 2 = ∑ b ∈ B, #(b.powersetCard 2) := by simp [card_powersetCard]
    _ = #(B.biUnion fun b => b.powersetCard 2) := (card_biUnion hdisj).symm
    _ ≤ #((univ : Finset X).powersetCard 2) := by
        refine card_le_card fun s hs => ?_
        obtain ⟨b, -, hs⟩ := mem_biUnion.mp hs
        rw [mem_powersetCard] at hs ⊢
        exact ⟨subset_univ _, hs.2⟩
    _ = (Fintype.card X).choose 2 := by rw [card_powersetCard, card_univ]

/-- The number of checks on bit `x`. -/
def deg [DecidableEq X] (B : Finset (Finset X)) (x : X) : ℕ := #(B.filter (x ∈ ·))

/-- Dually, two checks share at most one bit: `∑_x C(deg x, 2) ≤ C(m, 2)`. -/
theorem sum_choose_two_deg_le [DecidableEq X] {B : Finset (Finset X)} (hB : IsPartialLinear B) :
    ∑ x, (deg B x).choose 2 ≤ (#B).choose 2 := by
  have hdisj : ((univ : Finset X) : Set X).PairwiseDisjoint
      (fun x => (B.filter (x ∈ ·)).powersetCard 2) := by
    rintro x - y - hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [mem_powersetCard] at hs hs'
    obtain ⟨b, b', hbb, rfl⟩ := card_eq_two.mp hs.2
    have h1 := mem_filter.mp (hs.1 (by simp : b ∈ ({b, b'} : Finset _)))
    have h2 := mem_filter.mp (hs.1 (by simp : b' ∈ ({b, b'} : Finset _)))
    have h3 := mem_filter.mp (hs'.1 (by simp : b ∈ ({b, b'} : Finset _)))
    have h4 := mem_filter.mp (hs'.1 (by simp : b' ∈ ({b, b'} : Finset _)))
    exact hbb (hB b h1.1 b' h2.1 x y hne h1.2 h3.2 h2.2 h4.2)
  calc ∑ x, (deg B x).choose 2 = ∑ x, #((B.filter (x ∈ ·)).powersetCard 2) := by
        simp [deg, card_powersetCard]
    _ = #((univ : Finset X).biUnion fun x => (B.filter (x ∈ ·)).powersetCard 2) :=
        (card_biUnion hdisj).symm
    _ ≤ #(B.powersetCard 2) := by
        refine card_le_card fun s hs => ?_
        obtain ⟨x, -, hs⟩ := mem_biUnion.mp hs
        rw [mem_powersetCard] at hs ⊢
        exact ⟨hs.1.trans (filter_subset _ _), hs.2⟩
    _ = (#B).choose 2 := card_powersetCard _ _

theorem two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd]

/-- **Reiman's bound.** The number of ones `e = ∑_b |b|` of a parity-check matrix with `m`
checks, `n` bits and no `4`-cycle satisfies `e² ≤ m (e + n (n - 1))`. -/
theorem card_edges_sq_le {B : Finset (Finset X)} (hB : IsPartialLinear B) :
    (∑ b ∈ B, #b) ^ 2 ≤ #B * (∑ b ∈ B, #b + Fintype.card X * (Fintype.card X - 1)) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => #b)
  have h2 := sum_choose_two_le hB
  have h3 : ∑ b ∈ B, #b ^ 2 = ∑ b ∈ B, #b + 2 * ∑ b ∈ B, (#b).choose 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [two_mul_choose_two]
    rcases Nat.eq_zero_or_pos #b with h | h
    · simp [h]
    · obtain ⟨c, hc⟩ : ∃ c, #b = c + 1 := ⟨#b - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]; ring
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  rw [h3, ← two_mul_choose_two]
  omega

/-- With row weight `k` (every check has `k` bits), `m k (k - 1) ≤ n (n - 1)`. -/
theorem card_mul_le_of_row_weight {B : Finset (Finset X)} (hB : IsPartialLinear B) {k : ℕ}
    (hk : ∀ b ∈ B, #b = k) :
    #B * (k * (k - 1)) ≤ Fintype.card X * (Fintype.card X - 1) := by
  have h := sum_choose_two_le hB
  rw [sum_congr rfl fun b hb => by rw [hk b hb], sum_const, smul_eq_mul] at h
  rw [← two_mul_choose_two, ← two_mul_choose_two]
  nlinarith

/-- With column weight `j` (every bit is in `j` checks), `n j (j - 1) ≤ m (m - 1)`. -/
theorem card_mul_le_of_col_weight [DecidableEq X] {B : Finset (Finset X)}
    (hB : IsPartialLinear B) {j : ℕ}
    (hj : ∀ x, deg B x = j) :
    Fintype.card X * (j * (j - 1)) ≤ #B * (#B - 1) := by
  have h := sum_choose_two_deg_le hB
  rw [sum_congr rfl fun x _ => by rw [hj x], sum_const, smul_eq_mul, card_univ] at h
  rw [← two_mul_choose_two, ← two_mul_choose_two]
  nlinarith

/-- **Neighbourhood bound on bits.** If bit `x` is in `j` checks, each with at least `k` bits,
then `n ≥ j (k - 1) + 1`: the checks through `x` meet only in `x`. -/
theorem card_ge_of_deg [DecidableEq X] {B : Finset (Finset X)}
    (hB : IsPartialLinear B) {j k : ℕ} (x : X)
    (hj : deg B x = j) (hk : ∀ b ∈ B, x ∈ b → k ≤ #b) :
    j * (k - 1) + 1 ≤ Fintype.card X := by
  set T := {b ∈ B | x ∈ b}
  have hdisj : (T : Set (Finset X)).PairwiseDisjoint (fun b => b.erase x) := by
    intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [mem_erase] at hy hy'
    have hb := mem_filter.mp (mem_coe.mp hb)
    have hb' := mem_filter.mp (mem_coe.mp hb')
    exact hne (hB b hb.1 b' hb'.1 x y (Ne.symm hy.1) hb.2 hy.2 hb'.2 hy'.2)
  have h1 : j * (k - 1) ≤ #((B.filter (x ∈ ·)).biUnion fun b => b.erase x) := by
    rw [card_biUnion hdisj]
    calc j * (k - 1) = ∑ _b ∈ B.filter (x ∈ ·), (k - 1) := by
          rw [sum_const, smul_eq_mul, ← hj, deg]
      _ ≤ _ := by
          refine sum_le_sum fun b hb => ?_
          have hb := mem_filter.mp hb
          rw [card_erase_of_mem hb.2]
          exact Nat.sub_le_sub_right (hk b hb.1 hb.2) 1
  have h2 : #((B.filter (x ∈ ·)).biUnion fun b => b.erase x) ≤ #((univ : Finset X).erase x) := by
    refine card_le_card fun y hy => ?_
    obtain ⟨b, -, hy⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1, mem_univ _⟩
  rw [card_erase_of_mem (mem_univ _), card_univ] at h2
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

omit [Fintype X] in
/-- **Neighbourhood bound on checks.** If check `b` has `k` bits, each in at least `j` checks,
then `m ≥ k (j - 1) + 1`: two checks through different bits of `b` other than `b` itself are
distinct. -/
theorem card_ge_of_card [DecidableEq X] {B : Finset (Finset X)}
    (hB : IsPartialLinear B) {j k : ℕ} {b : Finset X}
    (hb : b ∈ B) (hk : #b = k) (hj : ∀ y ∈ b, j ≤ deg B y) :
    k * (j - 1) + 1 ≤ #B := by
  have hdisj : (b : Set X).PairwiseDisjoint (fun y => (B.filter (y ∈ ·)).erase b) := by
    intro y hy z hz hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [mem_erase, mem_filter] at hc hc'
    exact hc.1 (hB c hc.2.1 b hb y z hne hc.2.2 hc'.2.2 (mem_coe.mp hy) (mem_coe.mp hz))
  have h1 : k * (j - 1) ≤ #(b.biUnion fun y => (B.filter (y ∈ ·)).erase b) := by
    rw [card_biUnion hdisj]
    calc k * (j - 1) = ∑ _y ∈ b, (j - 1) := by rw [sum_const, smul_eq_mul, hk]
      _ ≤ _ := by
          refine sum_le_sum fun y hy => ?_
          rw [card_erase_of_mem (mem_filter.mpr ⟨hb, hy⟩)]
          exact Nat.sub_le_sub_right (hj y hy) 1
  have h2 : #(b.biUnion fun y => (B.filter (y ∈ ·)).erase b) ≤ #(B.erase b) := by
    refine card_le_card fun c hc => ?_
    obtain ⟨y, -, hc⟩ := mem_biUnion.mp hc
    rw [mem_erase, mem_filter] at hc
    exact mem_erase.mpr ⟨hc.1, hc.2.1⟩
  rw [card_erase_of_mem hb] at h2
  have : 0 < #B := card_pos.mpr ⟨b, hb⟩
  omega

end DesignLDPC
