/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.SyndromeFlags

/-!
# Complete access to flag syndromes at fixed error weight

Assign one error to each slot. If the original error uses fewer
sites than the number of slots, the unused slots are set at extra
sites. This realizes every flag syndrome with no increase in the
radius as soon as the radius reaches the number of slots.
-/

open Finset

namespace Symp

variable {ι μ κ : Type*} [Fintype ι]

namespace Repetition

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

private theorem exists_tag_on (s : Finset μ) (a : μ × κ → F2)
    {v : Symp ι F2} (hv : weight v ≤ #s) :
    ∃ p : Symp (Site ι (Index μ κ)) F2, weight p ≤ #s ∧ parity p = v ∧
      ∀ j, form p (tag j) = if j.1 ∈ s then a j else 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    have hz := weight_eq_zero.1 (Nat.eq_zero_of_le_zero (by simpa using hv))
    exact ⟨0, by simp, by simp [hz], by simp⟩
  | @insert m s hm ih =>
    rw [card_insert_of_notMem hm, add_comm] at hv ⊢
    obtain ⟨u, w, hu, hw, rfl⟩ := exists_add_of_weight_le_add hv
    obtain ⟨p, hp, hpu, hpt⟩ := exists_single_tag (m, fun i => a (m, i)) hu
    obtain ⟨q, hq, hqw, hqt⟩ := ih hw
    refine ⟨p + q, (weight_add_le _ _).trans (Nat.add_le_add hp hq),
      by rw [map_add, hpu, hqw], ?_⟩
    rintro ⟨l, i⟩
    rw [map_add, LinearMap.add_apply, hpt, hqt]
    by_cases h : m = l
    · subst l
      simp [bit, hm]
    · simp [bit, h, Ne.symm h]

/-- Prescribe the full flag syndrome and parity within the same radius. -/
theorem exists_of_parity_form (L : μ × κ → Symp ι F2) {r : ℕ}
    (hr : Fintype.card μ ≤ r) {v : Symp ι F2} (hv : weight v ≤ r) (a : μ × κ → F2) :
    ∃ p : Symp (Site ι (Index μ κ)) F2, weight p ≤ r ∧ parity p = v ∧
      ∀ j, form p (flag L j) = a j := by
  obtain ⟨u, w, hu, hw, huw⟩ := exists_add_of_weight_le_add
    (p := Fintype.card μ) (q := r - Fintype.card μ) (v := v) (by omega)
  let q := first (Index μ κ) w
  obtain ⟨p, hp, hpu, hpt⟩ := exists_tag_on univ
    (fun j => a j - form (L j) v - form q (tag j)) (v := u) hu
  have hqw : weight q ≤ r - Fintype.card μ := by rwa [show q = _ from rfl, weight_first]
  have hpar : parity (p + q) = v := by rw [map_add, hpu, parity_first, huw]
  refine ⟨p + q, (weight_add_le _ _).trans ?_, hpar, fun j => ?_⟩
  · rw [card_univ] at hp
    omega
  · rw [flag, map_add, form_comm _ (lift _ _), form_lift, hpar, map_add,
      LinearMap.add_apply, hpt, ite_eq_left (mem_univ _)]
    abel

end Repetition

end Symp
