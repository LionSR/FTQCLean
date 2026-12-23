/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Absorb

/-!
# Each output pin has one final producer, with bounded multiplicity
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def producer : {A B : Ports} → Net G J A B → B → J
  | _, _, .gate j _, _ => j
  | _, _, .thenDo _ v, i => producer v i
  | _, _, .both u v, i => Sum.elim (producer u) (producer v) i
  | _, _, .wires u _ o, i => producer u (o i)

theorem producer_mem (u : Net G J A B) (i : B) : producer u i ∈ u.events := by
  induction u with
  | gate => exact List.mem_singleton_self _
  | thenDo _ _ _ hv => exact List.mem_append.mpr (Or.inr (hv _))
  | both _ _ hu hv =>
    cases i
    · exact List.mem_append.mpr (Or.inl (hu _))
    exact List.mem_append.mpr (Or.inr (hv _))
  | wires _ _ _ hu => exact hu _

theorem producer_flag (u : Net G J A B) (h : J → Bool) (i : B) :
    u.struck h i = h (producer u i) := by
  induction u with
  | gate => rfl
  | thenDo _ _ _ hv => exact hv _
  | both _ _ hu hv => cases i <;> first | exact hu _ | exact hv _
  | wires _ _ _ hu => exact hu _

variable [DecidableEq J]

theorem unused (u : Net G J A B) {j : J} (hj : j ∉ u.events) :
    (∑ i : B, if producer u i = j then 1 else 0 : ℕ) = 0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right fun (he : producer u i = j) => hj (he ▸ producer_mem u i)

theorem producer_size (hg : G.Bounded w) (u : Net G J A B) (hu : u.events.Nodup)
    (j : J) : (∑ i : B, if producer u i = j then 1 else 0 : ℕ) ≤ w := by
  induction u with
  | gate i g =>
    apply le_trans (b := Fintype.card (G.output g))
    · rw [← card_univ, sum_boole]
      exact card_filter_le _ _
    exact (le_max_right _ _).trans (hg g).2
  | thenDo _ _ _ hv => exact hv (List.nodup_append.mp hu).2.1
  | @both A B C D u v ha hb =>
    obtain ⟨hl, hr, hm⟩ := List.nodup_append.mp hu
    change (∑ i : B ⊕ D, if producer (u.both v) i = j then 1 else 0 : ℕ) ≤ _
    rw [Fintype.sum_sum_type]
    change (∑ i : B, if producer u i = j then 1 else 0 : ℕ) +
      (∑ i : D, if producer v i = j then 1 else 0 : ℕ) ≤ _
    by_cases hj : j ∈ u.events
    · rw [unused v (fun hv => hm _ hj _ hv rfl), add_zero]
      exact ha hl
    rw [unused u hj, zero_add]
    exact hb hr
  | wires u i o hu' =>
    exact (Equiv.sum_comp o (fun j' => if producer u j' = j then 1 else 0)).trans_le
      (hu' hu)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
