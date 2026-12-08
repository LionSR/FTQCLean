/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Common witness and pushforward arguments for extended rectangles
-/

open Finset

namespace ExRecCounting

variable {A V : Type*}

/-- Simultaneously choose two physical faults in each disjoint selected region. -/
theorem choose_pairs [DecidableEq A] (Φ : Finset A) (T : Finset V) (R : V → Finset A)
    (count : ∀ i ∈ T, 2 ≤ (Φ ∩ R i).card)
    (separate : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (R i) (R j)) :
    ∃ g : V → Finset A, (∀ i ∈ T, g i ⊆ Φ ∩ R i ∧ (g i).card = 2) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j) := by
  classical
  have pair (i : V) (hi : i ∈ T) : ∃ S ⊆ Φ ∩ R i, S.card = 2 :=
    exists_subset_card_eq (count i hi)
  let g (i : V) := if hi : i ∈ T then (pair i hi).choose else ∅
  have spec (i : V) (hi : i ∈ T) : g i ⊆ Φ ∩ R i ∧ (g i).card = 2 := by
    simpa only [g, dite_eq_left hi] using (pair i hi).choose_spec
  exact ⟨g, spec, fun i hi j hj ne => (separate i hi j hj ne).mono
    ((spec _ hi).1.trans inter_subset_right) ((spec _ hj).1.trans inter_subset_right)⟩

/-- A simultaneous pair allocation uses at least twice as many physical faults as flags. -/
theorem fault_count (Φ : Finset A) (T : Finset V) (g : V → Finset A)
    (size : ∀ i ∈ T, (g i).card = 2) (sub : ∀ i ∈ T, g i ⊆ Φ)
    (separate : (T : Set V).PairwiseDisjoint g) : 2 * T.card ≤ Φ.card := by
  classical
  calc
    2 * T.card = ∑ _i ∈ T, 2 := by simp [Nat.mul_comm]
    _ = ∑ i ∈ T, (g i).card := sum_congr rfl fun i hi => (size i hi).symm
    _ = (T.biUnion g).card := (card_biUnion separate).symm
    _ ≤ Φ.card := card_le_card (biUnion_subset.mpr sub)

variable [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]

def pushWeight (flags : Finset A → Finset V) (w : Finset A → ℝ) (B : Finset V) : ℝ :=
  ∑ Φ with flags Φ = B, w Φ

/-- Transfer a pathwise subset-probability bound to the distribution of flags. -/
theorem push_noise (flags : Finset A → Finset V) {w : Finset A → ℝ} {p : A → ℝ}
    (h : IsLocalStochastic w p) (rate : V → ℝ)
    (bound : ∀ T : Finset V, ∑ Φ with T ⊆ flags Φ, w Φ ≤ ∏ i ∈ T, rate i) :
    IsLocalStochastic (pushWeight flags w) rate where
  nonneg _ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := (sum_fiberwise_of_maps_to (g := flags) (fun _ _ => mem_univ _) w).trans h.sum_eq_one
  sum_superset_le T := by
    unfold pushWeight
    rw [sum_fiberwise_eq_sum_filter]
    simpa only [mem_filter, mem_univ, true_and] using bound T

end ExRecCounting
