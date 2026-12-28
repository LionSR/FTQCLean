/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.PowerBudget

/-!
# Optimal and near-optimal single-error quantum codes

New consequences of the weighted grid construction. For every
prime-power alphabet, `⌈log_q n⌉ + 2` redundant registers suffice
at every positive multiple of `q³`. On a large part of each such
interval the integer cost is exact among **all** subspace codes.
A separate binary grid works for arbitrary lengths and alphabets.
-/

open Finset

namespace QCode

variable {q n t k m u : ℕ}

/-- Reducing the logical dimension never harms the distance. -/
theorem Feasible.mono (hq : 2 ≤ q) (h : Feasible q n k t) {j : ℕ} (hj : j ≤ k) :
    Feasible q n j t := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨R,hR,hr⟩ := exists_le_finrank_eq Q (m := q ^ j)
    (hQ.finrank_eq.symm ▸ Nat.pow_le_pow_right (by omega) hj)
  exact ⟨R,hr,hQ.distGE.anti hR⟩

namespace Redundancy

open PowerChecks

theorem feasible_of_le (hq : 2 ≤ q) (h : optimal q n t ≤ m) :
    Feasible q n (n - m) t :=
  (achievable hq n t).mono hq (Nat.sub_le_sub_left h n)

theorem packing_single (q n : ℕ) : packing q n 1 = Nat.clog q (1 + (q ^ 2 - 1) * n) := by
  simp [packing,quditVolume,sum_range_succ]

private theorem single (hq : IsPrimePow q) (hu : u = 2 ∨ u = q)
    (hm : 3 ≤ m) (hn : n / u ^ 3 ≤ q ^ (m - 3)) :
    optimal q n 1 ≤ n % u ^ 3 + (m + 2) := by
  have hs : ∀ j ∈ paid q m 1, (q.digits j).sum ≤ 1 := by
    intro j hj
    have h := (mem_Icc.mp (mem_filter.mp hj).1).2
    exact (Nat.digit_sum_le q j).trans h
  have hq' := hq.one_lt
  have hc : count q m 1 = 1 := by
    have h := Nat.one_lt_pow (by omega : m ≠ 0) hq'
    unfold count
    rw [Nat.div_eq_of_lt h]
  have h := optimal_le_cost hq hu (show 2 ≤ m by omega) (dvd_refl m) hs le_rfl hm hn
  simpa only [cost,hc,one_mul,add_comm 2 m] using h

/-- At most seven sites are unused, regardless of the alphabet. -/
theorem single_binary_grid (hq : IsPrimePow q) (n : ℕ) :
    optimal q n 1 ≤ n % 8 + (Nat.clog q (n / 8) + 5) := by
  have h := single (n := n) hq (Or.inl (rfl : 2 = 2))
    (show 3 ≤ Nat.clog q (n / 8) + 3 by omega) (by
      rw [Nat.add_sub_cancel]
      exact Nat.le_pow_clog hq.one_lt _)
  exact h

/-- Every multiple of the field cube can be used without padding,
including lengths that are not powers of the alphabet size. -/
theorem single_full_grid (hq : IsPrimePow q) (hd : q ^ 3 ∣ n)
    (hm : 3 ≤ m) (hn : n ≤ q ^ m) : optimal q n 1 ≤ m + 2 := by
  have hq' := hq.one_lt
  have hb : n / q ^ 3 ≤ q ^ (m - 3) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < q ^ 3)
    rw [Nat.div_mul_cancel hd,← pow_add,Nat.sub_add_cancel hm]
    exact hn
  simpa only [Nat.mod_eq_zero_of_dvd hd,zero_add] using single hq (Or.inr rfl) hm hb

/-- **Exact optimum** whenever the previous power of the alphabet
is too small to accommodate the single-error ball. -/
theorem single_exact (hq : IsPrimePow q) (hd : q ^ 3 ∣ n)
    (hm : 3 ≤ m) (hn : n ≤ q ^ m)
    (hlo : q ^ (m + 1) < 1 + (q ^ 2 - 1) * n) :
    optimal q n 1 = min n (m + 2) := by
  have hl := lower hq.one_lt n 1
  rw [packing_single] at hl
  have hp := (Nat.lt_clog_iff_pow_lt hq.one_lt).mpr hlo
  exact le_antisymm (le_min (Nat.sub_le _ _) (single_full_grid hq hd hm hn))
    (by omega)

/-- Extension of Gottesman's power-of-two parameters to all
prime-power alphabets, with optimality for arbitrary quantum codes. -/
theorem single_power (hq : IsPrimePow q) (hm : 3 ≤ m) :
    optimal q (q ^ m) 1 = m + 2 := by
  have hq' := hq.one_lt
  have h : q ≤ q ^ 2 - 1 := by
    have h' : q + 1 ≤ q ^ 2 := by nlinarith
    omega
  have hp : q ^ (m + 1) < 1 + (q ^ 2 - 1) * q ^ m := by
    rw [pow_succ',add_comm 1]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h)
  rw [single_exact hq (pow_dvd_pow _ hm) hm le_rfl hp,min_eq_right]
  clear hp
  induction m, hm using Nat.le_induction with
  | base => exact le_trans (by decide : 3 + 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left hq' 3)
  | succ m _ ih =>
    rw [pow_succ]
    nlinarith

/-- A uniform whole-register guarantee for every nonempty length.
The constants do not depend on the alphabet size. -/
theorem single_bounds (hq : IsPrimePow q) (hn : 0 < n) :
    Nat.clog q n + 1 ≤ optimal q n 1 ∧ optimal q n 1 ≤ Nat.clog q n + 12 := by
  have hq' := hq.one_lt
  have hu := single_binary_grid hq n
  have hc := Nat.clog_mono_right q (Nat.div_le_self n 8)
  refine ⟨?_,by omega⟩
  have hl := lower hq' n 1
  rw [packing_single] at hl
  refine le_trans (le_min ?_ (le_max_of_le_right ?_)) hl
  · have h : n ≤ q ^ (n - 1) := by
      have h : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
      exact le_trans (by omega : n ≤ 2 ^ (n - 1)) (Nat.pow_le_pow_left hq' _)
    have := Nat.clog_le_of_le_pow h
    omega
  · have h : q ≤ q ^ 2 - 1 := by
      have h' : q + 1 ≤ q ^ 2 := by nlinarith
      omega
    have hh : q ^ Nat.clog q n < 1 + (q ^ 2 - 1) * n := by
      cases he : Nat.clog q n with
      | zero =>
        rw [pow_zero]
        exact lt_add_of_pos_right _ (Nat.mul_pos (by omega) hn)
      | succ j =>
        have ht : j < Nat.clog q n := by omega
        rw [pow_succ']
        have hlt := Nat.mul_lt_mul_of_pos_left
          ((Nat.lt_clog_iff_pow_lt hq').mp ht) (by omega : 0 < q)
        exact hlt.trans_le ((Nat.mul_le_mul_right n h).trans (Nat.le_add_left _ _))
    exact (Nat.lt_clog_iff_pow_lt hq').mpr hh

end Redundancy

end QCode
