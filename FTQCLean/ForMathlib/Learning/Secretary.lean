/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The secretary problem

`n = m + 1` candidates of distinct qualities arrive in a uniformly random order; the order is a
permutation `π` of `Fin n`, `π t` being the quality rank of the candidate arriving at time `t`
(`Fin.last m` is the best). The **cutoff rule** with threshold `r ≥ 1` rejects the first `r`
candidates and then accepts the first candidate better than everyone seen so far.

* `Secretary.success_iff`: the rule picks the best candidate iff the best arrives at a time
  `t ≥ r` and the best among the first `t` arrivals is among the first `r`.
* `Secretary.card_A`: by symmetry, for `j < t` exactly `m!/t` permutations put the best at time
  `t` and the best of the first `t` at time `j`.
* `Secretary.prob_success`: the success probability is exactly
  `P(r) = (r / n) ∑_{t=r}^{n-1} 1/t`.
* `Secretary.log_le_prob_success`: `P(r) ≥ (r / n) log (n / r)`; for `r ≈ n/e` this is `≈ 1/e`.

## References

* E. B. Dynkin, *The optimum choice of the instant for stopping a Markov process*, Soviet Math.
  Dokl. 4 (1963).
* T. S. Ferguson, *Who solved the secretary problem?*, Statist. Sci. 4 (1989).
-/

namespace Secretary

open Finset Equiv

variable {m : ℕ}

/-- The candidate at time `u` is better than all earlier ones. -/
def Record (π : Perm (Fin (m + 1))) (u : Fin (m + 1)) : Prop := ∀ v, v < u → π v < π u

/-- The cutoff rule with threshold `r` selects the best candidate. -/
def Success (r : ℕ) (π : Perm (Fin (m + 1))) : Prop :=
  ∃ u : Fin (m + 1), r ≤ u.val ∧ Record π u ∧ (∀ u', u' < u → r ≤ u'.val → ¬ Record π u') ∧
    π u = Fin.last m

/-- **When the cutoff rule succeeds.** -/
theorem success_iff {r : ℕ} (hr : 1 ≤ r) (π : Perm (Fin (m + 1))) :
    Success r π ↔ r ≤ (π.symm (Fin.last m)).val ∧
      ∃ j : Fin (m + 1), j.val < r ∧ ∀ u, u < π.symm (Fin.last m) → π u ≤ π j := by
  constructor
  · rintro ⟨u, hru, hrec, hfirst, hu⟩
    have ht : π.symm (Fin.last m) = u := by rw [← hu, Equiv.symm_apply_apply]
    rw [ht]
    refine ⟨hru, ?_⟩
    -- the best of the first `u` arrivals
    have hne : (univ.filter fun v : Fin (m + 1) => v < u).Nonempty :=
      ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by change 0 < u.val; omega)⟩⟩
    obtain ⟨j, hj, hjmax⟩ := exists_max_image _ (fun v => π v) hne
    rw [mem_filter] at hj
    refine ⟨j, ?_, fun v hv => hjmax v (mem_filter.mpr ⟨mem_univ _, hv⟩)⟩
    by_contra hjr
    refine hfirst j hj.2 (by omega) fun v hv => ?_
    refine lt_of_le_of_ne (hjmax v (mem_filter.mpr ⟨mem_univ _, hv.trans hj.2⟩)) fun he => ?_
    exact (ne_of_lt hv) (π.injective he)
  · rintro ⟨hrt, j, hjr, hj⟩
    set t := π.symm (Fin.last m) with htdef
    have hπt : π t = Fin.last m := by rw [htdef, Equiv.apply_symm_apply]
    refine ⟨t, hrt, fun v hv => ?_, fun u' hu' hru' hrec => ?_, hπt⟩
    · rw [hπt]
      refine lt_of_le_of_ne (Fin.le_last _) fun he => ?_
      rw [← hπt] at he
      exact (ne_of_lt hv) (π.injective he)
    · have hjt : j < t := Fin.lt_def.mpr (by omega)
      have hju : j < u' := Fin.lt_def.mpr (by omega)
      exact absurd (hj u' hu') (not_le.mpr (hrec j hju))

/-- Permutations with the best at time `t` and the best of the first `t` at time `j`. -/
def A (t j : Fin (m + 1)) : Finset (Perm (Fin (m + 1))) :=
  univ.filter fun π => π t = Fin.last m ∧ ∀ u, u < t → π u ≤ π j

/-- Permutations with the best at time `t`. -/
def B (t : Fin (m + 1)) : Finset (Perm (Fin (m + 1))) := univ.filter fun π => π t = Fin.last m

lemma mem_A_swap {t j j' : Fin (m + 1)} (hj : j < t) (hj' : j' < t) {π : Perm (Fin (m + 1))}
    (h : π ∈ A t j) : π * swap j j' ∈ A t j' := by
  simp only [A, mem_filter, mem_univ, true_and, Perm.mul_apply] at h ⊢
  refine ⟨?_, fun u hu => ?_⟩
  · rw [swap_apply_of_ne_of_ne (ne_of_gt hj) (ne_of_gt hj'), h.1]
  · rw [swap_apply_right]
    refine h.2 _ ?_
    rcases eq_or_ne u j with rfl | h1
    · rw [swap_apply_left]; exact hj'
    rcases eq_or_ne u j' with rfl | h2
    · rw [swap_apply_right]; exact hj
    · rw [swap_apply_of_ne_of_ne h1 h2]; exact hu

/-- By symmetry, `A t j` has the same size for all `j < t`. -/
lemma card_A_eq {t j j' : Fin (m + 1)} (hj : j < t) (hj' : j' < t) :
    (A t j).card = (A t j').card := by
  refine card_equiv (Equiv.mulRight (swap j j')) fun π => ⟨mem_A_swap hj hj', fun h => ?_⟩
  have := mem_A_swap hj' hj h
  rwa [Equiv.coe_mulRight, mul_assoc, swap_comm j' j, swap_mul_self, mul_one] at this

/-- By symmetry over values, `|B t| = m!`. -/
lemma card_B (t : Fin (m + 1)) : (B t).card = m.factorial := by
  classical
  have heq : ∀ c c' : Fin (m + 1), (univ.filter fun π : Perm (Fin (m + 1)) => π t = c).card =
      (univ.filter fun π : Perm (Fin (m + 1)) => π t = c').card := fun c c' =>
    card_equiv (Equiv.mulLeft (swap c c')) fun π => by
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, Perm.mul_apply]
      constructor
      · rintro rfl; exact swap_apply_left _ _
      · intro h
        rwa [swap_apply_eq_iff, swap_apply_right] at h
  have htot : ∑ c : Fin (m + 1), (univ.filter fun π : Perm (Fin (m + 1)) => π t = c).card =
      (m + 1).factorial := by
    rw [← card_eq_sum_card_fiberwise (fun π _ => mem_univ (π t)), card_univ,
      Fintype.card_perm, Fintype.card_fin]
  simp only [heq _ (Fin.last m), sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htot
  rw [Nat.factorial_succ] at htot
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) htot

/-- `B t` is the disjoint union of the `A t j`, `j < t` (for `t ≥ 1`). -/
lemma card_B_eq_sum {t : Fin (m + 1)} (ht : 0 < t.val) :
    (B t).card = ∑ j ∈ univ.filter (· < t), (A t j).card := by
  rw [← card_biUnion]
  · congr 1
    ext π
    simp only [B, A, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hπ
      have hne : (univ.filter fun v : Fin (m + 1) => v < t).Nonempty :=
        ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Fin.lt_def.mpr (by change 0 < t.val; omega)⟩⟩
      obtain ⟨j, hj, hjmax⟩ := exists_max_image _ (fun v => π v) hne
      exact ⟨j, (mem_filter.mp hj).2, hπ, fun u hu => hjmax u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩
    · rintro ⟨j, -, h, -⟩; exact h
  · intro j hj j' hj' hjj'
    rw [Function.onFun, disjoint_left]
    intro π h h'
    simp only [A, mem_filter, mem_univ, true_and] at h h'
    have hj := (mem_filter.mp (mem_coe.mp hj)).2
    have hj' := (mem_filter.mp (mem_coe.mp hj')).2
    exact hjj' (π.injective (le_antisymm (h'.2 j hj) (h.2 j' hj')))

/-- **Symmetry**: `t · |A t j| = m!` for `j < t`. -/
theorem card_A {t j : Fin (m + 1)} (hj : j < t) : t.val * (A t j).card = m.factorial := by
  have ht : 0 < t.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hj)
  rw [← card_B t, card_B_eq_sum ht, sum_congr rfl fun j' hj' => card_A_eq (mem_filter.mp hj').2 hj,
    sum_const, smul_eq_mul]
  congr 1
  rw [show univ.filter (· < t) = Iio t by ext; simp, Fin.card_Iio]

open Classical in
/-- The successful permutations, organised by the arrival time `t` of the best candidate and the
arrival time `j < r` of the best of the first `t`. -/
lemma card_success {r : ℕ} (hr : 1 ≤ r) :
    (univ.filter (Success (m := m) r)).card =
      ∑ t ∈ univ.filter (fun t : Fin (m + 1) => r ≤ t.val),
        ∑ j ∈ univ.filter (fun j : Fin (m + 1) => j.val < r), (A t j).card := by
  set J := univ.filter (fun j : Fin (m + 1) => j.val < r)
  have hin : ∀ t ∈ univ.filter (fun t : Fin (m + 1) => r ≤ t.val),
      ∑ j ∈ J, (A t j).card = (J.biUnion (A t)).card := by
    intro t ht
    refine (card_biUnion fun j hj j' hj' hjj' => ?_).symm
    rw [Function.onFun, disjoint_left]
    intro π h h'
    simp only [A, mem_filter, mem_univ, true_and] at h h'
    have hrt := (mem_filter.mp ht).2
    have hj := (mem_filter.mp (mem_coe.mp hj)).2
    have hj' := (mem_filter.mp (mem_coe.mp hj')).2
    exact hjj' (π.injective (le_antisymm (h'.2 j (Fin.lt_def.mpr (by omega)))
      (h.2 j' (Fin.lt_def.mpr (by omega)))))
  rw [sum_congr rfl hin, ← card_biUnion]
  · congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, J, A, success_iff hr]
    constructor
    · rintro ⟨hrt, j, hjr, hj⟩
      exact ⟨_, hrt, j, hjr, Equiv.apply_symm_apply _ _, hj⟩
    · rintro ⟨t, hrt, j, hjr, hπt, hj⟩
      have ht : π.symm (Fin.last m) = t := by rw [← hπt, Equiv.symm_apply_apply]
      rw [ht]
      exact ⟨hrt, j, hjr, hj⟩
  · intro t _ t' _ htt'
    rw [Function.onFun, disjoint_left]
    intro π h h'
    simp only [mem_biUnion, A, mem_filter, mem_univ, true_and] at h h'
    obtain ⟨_, _, h1, _⟩ := h
    obtain ⟨_, _, h2, _⟩ := h'
    exact htt' (π.injective (h1.trans h2.symm))

open Classical in
/-- **The success probability of the cutoff rule**: `P(r) = (r/n) ∑_{t=r}^{n-1} 1/t`. -/
theorem prob_success {r : ℕ} (hr : 1 ≤ r) :
    ((univ.filter (Success (m := m) r)).card : ℝ) / (m + 1).factorial =
      r / (m + 1) * ∑ t ∈ Ico r (m + 1), (1 : ℝ) / t := by
  rw [card_success hr]
  have hterm : ∀ t ∈ univ.filter (fun t : Fin (m + 1) => r ≤ t.val),
      ∑ j ∈ univ.filter (fun j : Fin (m + 1) => j.val < r), ((A t j).card : ℝ) =
        r * (m.factorial / t.val) := by
    intro t ht
    have hrt := (mem_filter.mp ht).2
    have htpos : (0 : ℝ) < t.val := by exact_mod_cast (show 0 < t.val by omega)
    have hJ : (univ.filter (fun j : Fin (m + 1) => j.val < r)).card = r := by
      rw [show univ.filter (fun j : Fin (m + 1) => j.val < r) =
          Iio ⟨r, by omega⟩ by ext j; simp [Fin.lt_def], Fin.card_Iio]
    rw [sum_congr rfl fun j hj => ?_, sum_const, hJ, nsmul_eq_mul]
    · exact show ((A t j).card : ℝ) = m.factorial / t.val by
        have := card_A (t := t) (j := j) (Fin.lt_def.mpr (by
          have := (mem_filter.mp hj).2; omega))
        field_simp
        exact_mod_cast (mul_comm _ _).trans this
  push_cast
  rw [sum_congr rfl hterm, sum_div]
  -- move to a sum over natural numbers
  have hconv : ∀ g : ℕ → ℝ, ∑ t ∈ univ.filter (fun t : Fin (m + 1) => r ≤ t.val), g t.val =
      ∑ t ∈ Ico r (m + 1), g t := by
    intro g
    rw [sum_filter, Fin.sum_univ_eq_sum_range (fun i => if r ≤ i then g i else 0), ← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hconv (fun t => r * (m.factorial / (t : ℝ)) / (m + 1).factorial), mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by have := (mem_Ico.mp ht).1; omega)
  rw [Nat.factorial_succ]
  push_cast
  have : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  field_simp

/-- `∑_{t=r}^{n-1} 1/t ≥ log n - log r`. -/
lemma log_sub_log_le_sum {r : ℕ} (hr : 1 ≤ r) :
    ∀ n, r ≤ n → Real.log n - Real.log r ≤ ∑ t ∈ Ico r n, (1 : ℝ) / t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hrn ih =>
    rw [sum_Ico_succ_top hrn]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hstep : Real.log (n + 1 : ℕ) - Real.log n ≤ 1 / n := by
      push_cast
      rw [← Real.log_div (by positivity) hnpos.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
      rw [add_div, div_self hnpos.ne'] at this ⊢
      linarith
    linarith

open Classical in
/-- **The `1/e` law**: `P(r) ≥ (r/n) log (n/r)` for `1 ≤ r ≤ n`. -/
theorem log_le_prob_success {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ m + 1) :
    r / (m + 1) * Real.log ((m + 1) / r) ≤
      ((univ.filter (Success (m := m) r)).card : ℝ) / (m + 1).factorial := by
  rw [prob_success hr]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.log_div (by positivity) hrpos.ne']
  have := log_sub_log_le_sum hr (m + 1) hrn
  push_cast at this
  exact this


end Secretary
