/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi

/-!
# Binary indices of errors on cyclic registers

Prefix the five lowest binary digits with a one to form the columns
of two check matrices. We count the nonzero bits and the registers
containing at least one such bit.
-/

open Finset

namespace Reliability.RingDigits

abbrev Site := Fin 14
abbrev Bit := ZMod 2
abbrev Check := Fin 6 → Bit

def left : Site → ℕ :=
  ![11, 16, 25, 13, 24, 6, 21, 9, 14, 31, 10, 26, 30, 18]

def right : Site → ℕ :=
  ![27, 8, 17, 28, 29, 4, 7, 15, 5, 19, 23, 12, 20, 22]

/-- Add the constant entry at index zero. -/
def column (x : ℕ) (j : Fin 6) : Bit :=
  if j = 0 ∨ x.testBit (j.val - 1) then 1 else 0

def U (i : Site) : Check := column (left i)
def V (i : Site) : Check := column (right i)

theorem row_weight : ∀ a : Check, a ≠ 0 →
    4 ≤ #{i | ∑ j, a j * U i j ≠ 0} := by
  decide +kernel

theorem symmetry : ∀ i j : Fin 6, ∑ t, U t i * V t j = ∑ t, U t j * V t i := by
  decide +kernel

/-- All columns, indexed by site and choice of matrix. -/
def both (i : Site × Bool) : Check := if i.2 then U i.1 else V i.1

theorem separate : ∀ i j, both i = both j → i = j := by
  decide +kernel

theorem separate_sums : ∀ i j, U i + V i = U j + V j → i = j := by
  decide +kernel

theorem sums_ne : ∀ i, U i + V i ≠ 0 := by
  decide +kernel

/-- A nonempty dependence among the 28 columns has at least four terms. -/
theorem four {s : Finset (Site × Bool)} (hn : s.Nonempty) (hz : ∑ i ∈ s, both i = 0) :
    4 ≤ #s := by
  have one (i) : both i 0 = 1 := by
    unfold both
    split <;> simp [U, V, column]
  have first : (s.card : Bit) = 0 := by
    have e := congrFun hz 0
    simpa [sum_apply, one] using e
  have pos := card_pos.mpr hn
  by_contra ht
  rcases (show #s = 1 ∨ #s = 2 ∨ #s = 3 by omega) with h | h | h
  · rw [h] at first
    exact (by decide : (↑(1 : ℕ) : Bit) ≠ 0) first
  · obtain ⟨i, j, hne, h⟩ := card_eq_two.mp h
    rw [h, sum_pair hne] at hz
    have twice : both j + both j = 0 := by
      ext k
      exact (by decide : ∀ a : Bit, a + a = 0) _
    exact hne (separate i j (add_right_cancel (hz.trans twice.symm)))
  rw [h] at first
  exact (by decide : (↑(3 : ℕ) : Bit) ≠ 0) first

/-- Contributions from the same register are added before the second count. -/
def contribution (a b : Finset Site) (i : Site) : Check :=
  (if i ∈ a then V i else 0) + (if i ∈ b then U i else 0)

/-- At a nonzero register one of the three contributions occurs. -/
theorem contributes (a b : Finset Site) {i : Site} (hi : i ∈ a ∪ b) :
    contribution a b i = U i ∨ contribution a b i = V i ∨
      contribution a b i = U i + V i := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp_all [contribution, add_comm]

theorem three {a b : Finset Site} (hn : (a ∪ b).Nonempty)
    (hz : (∑ i ∈ a, V i) + (∑ i ∈ b, U i) = 0) :
    3 ≤ #(a ∪ b) := by
  have zero : ∑ i ∈ a ∪ b, contribution a b i = 0 := by
    have eq (s : Finset Site) (hs : s ⊆ a ∪ b) :
        (a ∪ b).filter (· ∈ s) = s := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hi ↦ hs hi)
    unfold contribution
    rw [sum_add_distrib, ← sum_filter, ← sum_filter,
      eq a subset_union_left, eq b subset_union_right, hz]
  have pos := card_pos.mpr hn
  have nonzero (i) (hi : i ∈ a ∪ b) : contribution a b i ≠ 0 := by
    rcases contributes a b hi with h | h | h <;> rw [h]
    · exact (by decide +kernel : ∀ j, U j ≠ 0) i
    · exact (by decide +kernel : ∀ j, V j ≠ 0) i
    exact sums_ne i
  have noPair (i j : Site) (h : i ≠ j) (hi : i ∈ a ∪ b) (hj : j ∈ a ∪ b) :
      contribution a b i + contribution a b j ≠ 0 := by
    have all : ∀ s t : Site, s ≠ t →
        ∀ x ∈ [U s, V s, U s + V s], ∀ y ∈ [U t, V t, U t + V t], x + y ≠ 0 := by
      decide +kernel
    apply all i j h
    · simpa only [List.mem_cons, List.not_mem_nil, or_false] using contributes a b hi
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using contributes a b hj
  by_contra h
  rcases (show #(a ∪ b) = 1 ∨ #(a ∪ b) = 2 by omega) with h1 | h2
  · obtain ⟨i, hi⟩ := card_eq_one.mp h1
    rw [hi, sum_singleton] at zero
    exact nonzero i (by rw [hi]; simp) zero
  obtain ⟨i, j, hne, h⟩ := card_eq_two.mp h2
  rw [h, sum_pair hne] at zero
  exact noPair i j hne (by rw [h]; simp) (by rw [h]; simp) zero


/-- The two counts together. -/
theorem counts {a b : Finset Site} (hn : (a ∪ b).Nonempty)
    (hz : (∑ i ∈ a, V i) + (∑ i ∈ b, U i) = 0) :
    4 ≤ #a + #b ∧ 3 ≤ #(a ∪ b) := by
  refine ⟨?_, three hn hz⟩
  let f (i : Site) := (i, false)
  let g (i : Site) := (i, true)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst h
  have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
  have dis : Disjoint (a.image f) (b.image g) := by
    refine disjoint_left.mpr fun i hi hj ↦ ?_
    obtain ⟨j, _, hj'⟩ := mem_image.mp hi
    obtain ⟨k, _, hk'⟩ := mem_image.mp hj
    exact Bool.false_ne_true (congrArg Prod.snd (hj'.trans hk'.symm))
  let s := a.image f ∪ b.image g
  have card : #s = #a + #b := by
    unfold s
    rw [card_union_of_disjoint dis,
      card_image_of_injective _ hf, card_image_of_injective _ hg]
  rw [← card]
  apply four
  · exact card_pos.mp (by rw [card]; exact (card_pos.mpr hn).trans_le (card_union_le a b))
  simp only [s, sum_union dis, sum_image hf.injOn, sum_image hg.injOn]
  exact hz

/-- After division by the common power of two, an error with no
logical shift has first component in the row space of U. -/
theorem no_shift {a b : Finset Site} (hn : (a ∪ b).Nonempty)
    (hz : (∑ i ∈ a, V i) + (∑ i ∈ b, U i) = 0)
    (u : Check) (ha : a = univ.filter (fun i ↦ ∑ j, u j * U i j ≠ 0)) :
    4 ≤ #(a ∪ b) := by
  by_cases hu : u = 0
  · have emp : a = ∅ := by simp [ha, hu]
    have h := (counts hn hz).1
    simpa [emp] using h
  apply le_trans _ (card_le_card (subset_union_left : a ⊆ a ∪ b))
  rw [ha]
  exact row_weight u hu


/-- An erased entry costs one and a wrong retained entry costs two.
Here j ranges over the d possible thresholds and u is the least cost. -/
def penalty (j u : ℕ) (wrong : Prop) [Decidable wrong] : ℕ :=
  if j < 2 * u then 1 else if wrong then 2 else 0

/-- Finite form of the averaging step in generalized minimum distance decoding. -/
theorem penalty_sum {d u v : ℕ} (wrong : Prop) [Decidable wrong] (hu : u ≤ v)
    (hp : wrong → d ≤ u + v) : ∑ j ∈ range d, penalty j u wrong ≤ 2 * v := by
  have good : ∑ j ∈ range d, penalty j u False = min d (2 * u) := by
    have eq : (range d).filter (· < 2 * u) = range (min d (2 * u)) := by
      ext k
      simp
    simp only [penalty, ite_false, ← sum_filter, eq, sum_const, card_range, smul_eq_mul, mul_one]
  by_cases hw : wrong
  · have eq : (∑ j ∈ range d, penalty j u wrong) + (∑ j ∈ range d, penalty j u False)
        = 2 * d := by
      have step (j : ℕ) : penalty j u wrong + penalty j u False = 2 := by
        unfold penalty
        split
        · rfl
        simp
      rw [← sum_add_distrib]
      simp [step, Nat.mul_comm]
    specialize hp hw
    omega
  have eq (j) : penalty j u wrong = penalty j u False := by simp [penalty, hw]
  simp_rw [eq, good]
  omega

/-- A single threshold suffices for the error and erasure decoder.
The functions u and v give the least cost and the true cost. -/
theorem threshold {ι : Type*} [Fintype ι] (u v : ι → ℕ)
    (wrong : ι → Prop) [DecidablePred wrong] {d D : ℕ}
    (hu : ∀ i, u i ≤ v i) (hp : ∀ i, wrong i → d ≤ u i + v i)
    (ht : 2 * (∑ i, v i) < d * D) :
    ∃ j ∈ range d, ∑ i, penalty j (u i) (wrong i) < D := by
  by_contra! h
  have bound : d * D ≤ 2 * ∑ i, v i := by
    calc
      _ = ∑ _j ∈ range d, D := by simp
      _ ≤ ∑ j ∈ range d, ∑ i, penalty j (u i) (wrong i) := sum_le_sum h
      _ = ∑ i, ∑ j ∈ range d, penalty j (u i) (wrong i) := sum_comm
      _ ≤ ∑ i, 2 * v i := sum_le_sum fun i _ ↦ penalty_sum _ (hu i) (hp i)
      _ = _ := (mul_sum ..).symm
  exact ht.not_ge bound


end Reliability.RingDigits
