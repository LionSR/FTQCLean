/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp

/-!
# Apportionment

`h` seats are divided among states with populations `p i`; state `i`'s exact *quota* is
`q i = h p i / P` with `P = ∑ p`.

**Jefferson's (D'Hondt's) divisor method** gives `⌊p i / d⌋` seats for a divisor `d > 0` chosen
so that the seats add up to `h`.

* `Apportionment.jefferson_lower_quota`: it never gives a state fewer than `⌊q i⌋` seats;
* `Apportionment.jefferson_house_monotone`: enlarging the house never costs a state a seat;
* `Apportionment.jefferson_upper_quota_fails`: but it may exceed `⌈q i⌉` (populations
  `(4, 1, 1)`, three seats: the large state takes all three although its quota is `2`).

**Hamilton's (largest remainder) method** gives every state `⌊q i⌋` seats and the leftover
seats to the largest fractional parts (`Apportionment.IsHamilton`). It satisfies quota
(`Apportionment.hamilton_quota`), but suffers the **Alabama paradox**
(`Apportionment.alabama`): with populations `(6, 6, 2)` the small state gets `2` of `10` seats
but only `1` of `11`.

By the Balinski–Young theorem no method has both properties; we do not prove that here.

## References

* M. L. Balinski, H. P. Young, *Fair Representation*, Yale University Press, 1982.
-/

open Finset

namespace Apportionment

variable {k : ℕ} (p : Fin k → ℕ)

/-- The quota of state `i` in a house of `h` seats. -/
def quota (h : ℕ) (i : Fin k) : ℚ := h * p i / ∑ j, p j

/-- `a` is a Jefferson apportionment of `h` seats with divisor `d`. -/
def IsJefferson (h : ℕ) (a : Fin k → ℕ) (d : ℚ) : Prop :=
  0 < d ∧ (∀ i, a i = ⌊(p i : ℚ) / d⌋₊) ∧ ∑ i, a i = h

/-- **Lower quota.** -/
theorem jefferson_lower_quota (hP : 0 < ∑ j, p j) {h : ℕ} {a : Fin k → ℕ} {d : ℚ}
    (hJ : IsJefferson p h a d) (i : Fin k) : ⌊quota p h i⌋₊ ≤ a i := by
  obtain ⟨hd, ha, hsum⟩ := hJ
  have hP' : (0 : ℚ) < ∑ j, (p j : ℚ) := by exact_mod_cast hP
  have hhd : (h : ℚ) ≤ (∑ j, (p j : ℚ)) / d := by
    rw [← hsum, Nat.cast_sum, sum_div]
    exact sum_le_sum fun j _ => by rw [ha j]; exact Nat.floor_le (by positivity)
  rw [ha i]
  refine Nat.floor_le_floor ?_
  unfold quota
  push_cast
  rw [div_le_div_iff₀ hP' hd]
  rw [le_div_iff₀ hd] at hhd
  nlinarith [(Nat.cast_nonneg (p i) : (0 : ℚ) ≤ p i)]

/-- **House monotonicity** of Jefferson's method. -/
theorem jefferson_house_monotone {h h' : ℕ} {a a' : Fin k → ℕ} {d d' : ℚ}
    (hJ : IsJefferson p h a d) (hJ' : IsJefferson p h' a' d') (hh : h < h') (i : Fin k) :
    a i ≤ a' i := by
  obtain ⟨hd, ha, hsum⟩ := hJ
  obtain ⟨hd', ha', hsum'⟩ := hJ'
  have hdd : d' < d := by
    by_contra hle
    rw [not_lt] at hle
    have : ∑ i, a' i ≤ ∑ i, a i := sum_le_sum fun j _ => by
      rw [ha j, ha' j]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_left (by positivity) hd hle)
    omega
  rw [ha i, ha' i]
  exact Nat.floor_le_floor (div_le_div_of_nonneg_left (by positivity) hd' hdd.le)

/-- **Jefferson's method violates upper quota.** -/
theorem jefferson_upper_quota_fails :
    IsJefferson ![4, 1, 1] 3 ![3, 0, 0] (5 / 4) ∧ quota ![4, 1, 1] 3 0 = 2 := by
  refine ⟨⟨by norm_num, fun i => ?_, by simp [Fin.sum_univ_three]⟩, ?_⟩
  · fin_cases i <;> norm_num [eq_comm (a := (0 : ℕ)), eq_comm (a := (3 : ℕ)), Nat.floor_eq_iff]
  · simp [quota, Fin.sum_univ_three]; norm_num

/-- `a` is a Hamilton (largest remainder) apportionment of `h` seats. -/
def IsHamilton (h : ℕ) (a : Fin k → ℕ) : Prop :=
  (∀ i, a i = ⌊quota p h i⌋₊ ∨ a i = ⌊quota p h i⌋₊ + 1) ∧ ∑ i, a i = h ∧
    ∀ i j, a i = ⌊quota p h i⌋₊ + 1 → a j = ⌊quota p h j⌋₊ →
      Int.fract (quota p h j) ≤ Int.fract (quota p h i)

theorem quota_nonneg (h : ℕ) (i : Fin k) : 0 ≤ quota p h i := by unfold quota; positivity

theorem sum_quota (hP : 0 < ∑ j, p j) (h : ℕ) : ∑ i, quota p h i = h := by
  have hP' : (∑ j, (p j : ℚ)) ≠ 0 := by exact_mod_cast hP.ne'
  simp only [quota, ← sum_div, ← mul_sum]
  push_cast
  field_simp

theorem fract_quota (h : ℕ) (i : Fin k) :
    Int.fract (quota p h i) = quota p h i - ⌊quota p h i⌋₊ := by
  rw [Int.fract, ← Int.natCast_floor_eq_floor (quota_nonneg p h i)]
  push_cast; ring

/-- **Hamilton's method satisfies quota**: `⌊q i⌋ ≤ a i ≤ ⌈q i⌉`. -/
theorem hamilton_quota (hP : 0 < ∑ j, p j) {h : ℕ} {a : Fin k → ℕ} (hH : IsHamilton p h a)
    (i : Fin k) : ⌊quota p h i⌋₊ ≤ a i ∧ a i ≤ ⌈quota p h i⌉₊ := by
  obtain ⟨hb, hs, hr⟩ := hH
  refine ⟨by rcases hb i with h' | h' <;> omega, ?_⟩
  rcases hb i with hi | hi
  · rw [hi]; exact Nat.floor_le_ceil _
  by_cases hfi : 0 < Int.fract (quota p h i)
  · rw [hi, Nat.add_one_le_iff, Nat.lt_ceil]
    rw [fract_quota] at hfi; linarith
  exfalso
  have hfi0 : Int.fract (quota p h i) = 0 := le_antisymm (not_lt.1 hfi) (Int.fract_nonneg _)
  set E := univ.filter fun j => a j = ⌊quota p h j⌋₊ + 1
  set Z := univ.filter fun j => 0 < Int.fract (quota p h j)
  -- every state with a positive remainder got an extra seat
  have hZE : Z ⊆ E := fun j hj => by
    simp only [Z, E, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hb j with h' | h'
    · have := hr i j hi h'; linarith
    · exact h'
  have hiE : i ∈ E := by simp [E, hi]
  have hiZ : i ∉ Z := by simp [Z, hfi0]
  have hcard : Z.card < E.card :=
    card_lt_card ((ssubset_iff_of_subset hZE).2 ⟨i, hiE, hiZ⟩)
  -- the remainders add up to the number of extra seats
  have ha : ∀ j, (a j : ℚ) = ⌊quota p h j⌋₊ + if j ∈ E then 1 else 0 := fun j => by
    rcases hb j with h' | h'
    · have : j ∉ E := by simp [E, h']
      rw [ite_eq_right this, h']; ring
    · have : j ∈ E := by simp [E, h']
      rw [ite_eq_left this, h']; push_cast; ring
  have hfr : ∑ j, Int.fract (quota p h j) = E.card := by
    have h1 : (∑ j, (a j : ℚ)) = h := by exact_mod_cast hs
    simp only [ha, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      mul_one] at h1
    simp only [fract_quota, sum_sub_distrib, sum_quota p hP]
    linarith
  have hle : ∑ j, Int.fract (quota p h j) ≤ Z.card := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_le_sum fun j _ => ?_
    split_ifs with hj
    · exact (Int.fract_lt_one _).le
    · exact le_of_eq (le_antisymm (not_lt.1 hj) (Int.fract_nonneg _))
  have : (Z.card : ℚ) < E.card := by exact_mod_cast hcard
  linarith

/-- **The Alabama paradox.** -/
theorem alabama {a a' : Fin 3 → ℕ} (h10 : IsHamilton ![6, 6, 2] 10 a)
    (h11 : IsHamilton ![6, 6, 2] 11 a') : a 2 = 2 ∧ a' 2 = 1 := by
  have q10 : ∀ i, quota ![6, 6, 2] 10 i = ![30 / 7, 30 / 7, 10 / 7] i := fun i => by
    fin_cases i <;> simp [quota, Fin.sum_univ_three] <;> norm_num
  have q11 : ∀ i, quota ![6, 6, 2] 11 i = ![33 / 7, 33 / 7, 11 / 7] i := fun i => by
    fin_cases i <;> simp [quota, Fin.sum_univ_three] <;> norm_num
  obtain ⟨b, s, r⟩ := h10
  obtain ⟨b', s', r'⟩ := h11
  simp only [q10] at b r
  simp only [q11] at b' r'
  have f1 : ⌊(30 / 7 : ℚ)⌋₊ = 4 := by norm_num [Nat.floor_eq_iff]
  have f2 : ⌊(10 / 7 : ℚ)⌋₊ = 1 := by norm_num [Nat.floor_eq_iff]
  have f3 : ⌊(33 / 7 : ℚ)⌋₊ = 4 := by norm_num [Nat.floor_eq_iff]
  have f4 : ⌊(11 / 7 : ℚ)⌋₊ = 1 := by norm_num [Nat.floor_eq_iff]
  have g1 : Int.fract (30 / 7 : ℚ) = 2 / 7 := by
    rw [Int.fract, show ⌊(30 / 7 : ℚ)⌋ = 4 by norm_num [Int.floor_eq_iff]]; norm_num
  have g2 : Int.fract (10 / 7 : ℚ) = 3 / 7 := by
    rw [Int.fract, show ⌊(10 / 7 : ℚ)⌋ = 1 by norm_num [Int.floor_eq_iff]]; norm_num
  have g3 : Int.fract (33 / 7 : ℚ) = 5 / 7 := by
    rw [Int.fract, show ⌊(33 / 7 : ℚ)⌋ = 4 by norm_num [Int.floor_eq_iff]]; norm_num
  have g4 : Int.fract (11 / 7 : ℚ) = 4 / 7 := by
    rw [Int.fract, show ⌊(11 / 7 : ℚ)⌋ = 1 by norm_num [Int.floor_eq_iff]]; norm_num
  have b0 := b 0; have b1 := b 1; have b2 := b 2
  have b0' := b' 0; have b1' := b' 1; have b2' := b' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, f1, f2, f3, f4] at b0 b1 b2 b0' b1' b2'
  rw [Fin.sum_univ_three] at s s'
  constructor
  · by_contra hne
    have h2 : a 2 = 1 := by omega
    have hsome : a 0 = 5 ∨ a 1 = 5 := by omega
    rcases hsome with h0 | h0
    · have := r 0 2 (by simp [f1, h0]) (by simp [f2, h2])
      simp [g1, g2] at this; norm_num at this
    · have := r 1 2 (by simp [f1, h0]) (by simp [f2, h2])
      simp [g1, g2] at this; norm_num at this
  · by_contra hne
    have h2 : a' 2 = 2 := by omega
    have hsome : a' 0 = 4 ∨ a' 1 = 4 := by omega
    rcases hsome with h0 | h0
    · have := r' 2 0 (by simp [f4, h2]) (by simp [f3, h0])
      simp [g3, g4] at this; norm_num at this
    · have := r' 2 1 (by simp [f4, h2]) (by simp [f3, h0])
      simp [g3, g4] at this; norm_num at this

end Apportionment
