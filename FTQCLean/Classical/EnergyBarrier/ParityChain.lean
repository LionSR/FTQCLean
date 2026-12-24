/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.Basic

/-!
# A repetition code whose odd states all have energy `L`

For `n : ℕ` the code `ParityChain.checks n` on the `L = n + 1` bits `Fin (n + 1)` has the checks

* `{i, i + 1}` for `i < n` (the chain of the repetition code),
* the set of all bits,
* the complements `[L] \ {i, i + 1}` for `i < n`.

A state `S` of odd weight violates the all-bits check and, for each `i`, exactly one of `{i, i+1}`
and its complement, so its energy is `L`; a state of even weight has energy twice its number of
domain walls (`energy_checks`). Hence, for even `L`, the code is the repetition code of length `L`
(`distance_checks`) and its energy barrier is `L` (`barrier_checks`): every walk passes through a
state of odd weight, and the walk that flips the bits in order meets no even state with more than
one domain wall.
-/

open Finset

namespace EnergyBarrier

namespace ParityChain

variable {n : ℕ}

/-- The chain check `{i, i + 1}`. -/
def pair (i : Fin n) : Finset (Fin (n + 1)) := {i.castSucc, i.succ}

/-- The checks of the code: the chain, the all-bits check and the complements of the chain. -/
def checks (n : ℕ) : Option (Fin n × Bool) → Finset (Fin (n + 1))
  | none => univ
  | some (i, false) => pair i
  | some (i, true) => univ \ pair i

/-- The number of domain walls of `S`: chain checks violated by `S`. -/
def walls (S : Finset (Fin (n + 1))) : ℕ :=
  (univ.filter fun i : Fin n => Odd (pair i ∩ S).card).card

theorem card_pair_inter (i : Fin n) (S : Finset (Fin (n + 1))) :
    (pair i ∩ S).card = (if i.castSucc ∈ S then 1 else 0) + (if i.succ ∈ S then 1 else 0) := by
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases ha : i.castSucc ∈ S <;> by_cases hb : i.succ ∈ S <;>
    simp [pair, insert_inter_of_mem, insert_inter_of_notMem, ha, hb, hne]

theorem odd_card_pair_inter (i : Fin n) (S : Finset (Fin (n + 1))) :
    Odd (pair i ∩ S).card ↔ ¬ (i.castSucc ∈ S ↔ i.succ ∈ S) := by
  rw [card_pair_inter]
  by_cases ha : i.castSucc ∈ S <;> by_cases hb : i.succ ∈ S <;> simp [ha, hb]

/-- The energy of a state: `L = n + 1` if its weight is odd, twice its number of domain walls
otherwise. -/
theorem energy_checks (S : Finset (Fin (n + 1))) :
    energy (checks n) S = if Odd S.card then n + 1 else 2 * walls S := by
  have hterm : ∀ i : Fin n,
      ((if Odd (checks n (some (i, true)) ∩ S).card then 1 else 0) +
        (if Odd (checks n (some (i, false)) ∩ S).card then 1 else 0)) =
      if Odd S.card then 1 else 2 * (if Odd (pair i ∩ S).card then 1 else 0) := by
    intro i
    have hsd : (univ \ pair i) ∩ S = S \ pair i := by ext; simp; tauto
    have hle : (pair i ∩ S).card ≤ S.card := card_le_card inter_subset_right
    have key : Odd (S.card - (pair i ∩ S).card) ↔ ¬ (Odd S.card ↔ Odd (pair i ∩ S).card) := by
      rw [← Nat.not_even_iff_odd, Nat.even_sub' hle]
    simp only [checks, hsd, card_sdiff]
    by_cases h1 : Odd S.card <;> by_cases h2 : Odd (pair i ∩ S).card <;> simp [key, h1, h2]
  simp only [energy, card_filter]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [checks, univ_inter, walls, card_filter]
  by_cases h : Odd S.card
  · simp [h, add_comm]
  · simp only [h, ite_false, zero_add, mul_sum, mul_ite, mul_one, mul_zero]

theorem walls_eq_zero_iff {S : Finset (Fin (n + 1))} :
    walls S = 0 ↔ ∀ i : Fin n, (i.castSucc ∈ S ↔ i.succ ∈ S) := by
  simp [walls, filter_eq_empty_iff, odd_card_pair_inter]

/-- A state with no domain walls is empty or full. -/
theorem eq_empty_or_univ {S : Finset (Fin (n + 1))} (h : walls S = 0) : S = ∅ ∨ S = univ := by
  rw [walls_eq_zero_iff] at h
  have hall : ∀ x : Fin (n + 1), (x ∈ S ↔ (0 : Fin (n + 1)) ∈ S) := by
    intro x
    induction x using Fin.induction with
    | zero => rfl
    | succ i ih => rw [← h i, ih]
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · right; ext x; simp [hall x, h0]
  · left; ext x; simp [hall x, h0]

theorem isCodeword_univ (hn : Odd n) : IsCodeword (checks n) univ := by
  rw [isCodeword_iff_energy_eq_zero, energy_checks]
  have : ¬ Odd (n + 1) := by rw [Nat.not_odd_iff_even]; exact hn.add_one
  simp only [card_univ, Fintype.card_fin, this, ite_false]
  simp [walls_eq_zero_iff]

theorem hasCodeword (hn : Odd n) : HasCodeword (checks n) :=
  ⟨univ, univ_nonempty.ne_empty, isCodeword_univ hn⟩

/-- For odd `n` the code is the repetition code of length `n + 1`: its distance is `n + 1`. -/
theorem distance_checks (hn : Odd n) : distance (checks n) = n + 1 := by
  refine le_antisymm ?_ ?_
  · simpa using distance_le_card univ_nonempty.ne_empty (isCodeword_univ hn)
  · refine le_distance (hasCodeword hn) fun S hS hc => ?_
    rw [isCodeword_iff_energy_eq_zero, energy_checks] at hc
    split_ifs at hc with h
    rcases eq_empty_or_univ (by omega : walls S = 0) with rfl | rfl
    · exact absurd rfl hS
    · simp

/-- The initial segment `{0, …, h - 1}`. -/
def pre (n h : ℕ) : Finset (Fin (n + 1)) := univ.filter fun x => (x : ℕ) < h

theorem card_pre {h : ℕ} (hh : h ≤ n + 1) : (pre n h).card = h := by
  simp [pre, Fin.card_filter_val_lt, hh]

theorem walls_pre_le (h : ℕ) : walls (pre n h) ≤ if h = 0 ∨ n + 1 ≤ h then 0 else 1 := by
  have hsub : (univ.filter fun i : Fin n => Odd (pair i ∩ pre n h).card) ⊆
      univ.filter fun i : Fin n => (i : ℕ) + 1 = h := by
    intro i
    simp only [mem_filter, mem_univ, true_and, odd_card_pair_inter, pre, Fin.val_castSucc,
      Fin.val_succ]
    omega
  refine (card_le_card hsub).trans ?_
  split_ifs with h0
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)).le
    have := i.isLt
    omega
  · refine card_le_one.2 fun i hi j hj => ?_
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact Fin.ext (by omega)

/-- The energy of an initial segment: `n + 1` if its length is odd, at most `2` otherwise, and `0`
if it is empty or full. -/
theorem energy_pre_le {h : ℕ} (hh : h ≤ n + 1) :
    energy (checks n) (pre n h) ≤
      if Odd h then n + 1 else if h = 0 ∨ h = n + 1 then 0 else 2 := by
  rw [energy_checks, card_pre hh]
  have := walls_pre_le (n := n) h
  split_ifs at this ⊢ <;> omega

/-- For odd `n` every walk from the empty state to a nonzero codeword passes through a state of odd
weight, hence of energy `n + 1`. -/
theorem le_of_barrierLE {e : ℕ} (h : BarrierLE (checks n) e) : n + 1 ≤ e := by
  obtain ⟨p, N, h0, hw, hne, -, hen⟩ := h
  by_contra hlt
  have hev : ∀ t ≤ N, Even (p t).card := by
    intro t ht
    by_contra hodd
    have := hen t ht
    rw [energy_checks] at this
    simp only [Nat.not_even_iff_odd.1 hodd, ite_true] at this
    omega
  have hemp : ∀ t ≤ N, p t = ∅ := by
    intro t ht
    induction t with
    | zero => exact h0
    | succ t ih =>
      have hst := hw t (by omega)
      rw [ih (by omega), ← bot_eq_empty, bot_symmDiff] at hst
      have := hev (t + 1) ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hst with h1 | h1
      · exact card_eq_zero.1 h1
      · rw [h1] at this; exact absurd this (by decide)
  exact hne (hemp N le_rfl)

/-- For odd `n` the energy barrier of the code is `n + 1`. -/
theorem barrier_checks (hn : Odd n) : barrier (checks n) = n + 1 := by
  have hwalk : BarrierLE (checks n) (n + 1) := by
    refine ⟨fun t => pre n t, n + 1, by ext; simp [pre], fun t _ => ?_, ?_, ?_, fun t ht => ?_⟩
    · refine (card_le_card fun x hx => ?_).trans (card_singleton (⟨t, by omega⟩ : Fin (n + 1))).le
      simp only [mem_symmDiff, pre, mem_filter, mem_univ, true_and] at hx
      simp only [mem_singleton]
      exact Fin.ext (by simp only; omega)
    · intro h
      have := card_pre (n := n) le_rfl
      change pre n (n + 1) = ∅ at h
      rw [h] at this
      simp at this
    · have : pre n (n + 1) = univ := by
        ext x
        have := x.isLt
        simp [pre]
        omega
      change IsCodeword (checks n) (pre n (n + 1))
      rw [this]
      exact isCodeword_univ hn
    · refine (energy_pre_le ht).trans ?_
      split_ifs <;> omega
  exact le_antisymm (barrier_le hwalk) (le_barrier hwalk fun e he => le_of_barrierLE he)

end ParityChain

end EnergyBarrier
