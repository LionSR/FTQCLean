/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.LabelComponents

/-!
# Selecting a union of components at a prescribed scale

If every component has size at most `r`, one can extract a union
of components of size in `(m, r]` whenever the whole set is larger
than `m` and `2 * m ≤ r`.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} {H : SimpleGraph V} {A B : Finset V} {r : ℕ}

/-- Every component in the induced graph on `A` has size at most `r`. -/
def ComponentsLE (H : SimpleGraph V) (r : ℕ) (A : Finset V) : Prop :=
  ∀ C ⊆ A, H.IsConnectedFinset C → #C ≤ r

theorem ComponentsLE.mono (h : H.ComponentsLE r B) (ha : A ⊆ B) : H.ComponentsLE r A :=
  fun C hc => h C (hc.trans ha)

theorem componentsLE_of_componentOf (h : ∀ i ∈ A, #(H.componentOf A i) ≤ r) :
    H.ComponentsLE r A := by
  intro C hc hC
  obtain ⟨i, hi⟩ := hC.nonempty
  exact (card_le_card (subset_componentOf_of_isConnectedFinset hc hC hi)).trans (h i (hc hi))

/-- No edge within `A` leaves the distinguished set `B`. -/
def ClosedWithin (H : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ i ∈ B, ∀ k ∈ A, H.Adj i k → k ∈ B

theorem closedWithin_componentOf (H : SimpleGraph V) (A : Finset V) (i : V) :
    H.ClosedWithin A (H.componentOf A i) :=
  fun _ hx _ hy => mem_componentOf_of_adj hx hy

theorem ClosedWithin.trans {C : Finset V} (h : H.ClosedWithin A B)
    (hc : H.ClosedWithin B C) (hb : C ⊆ B) : H.ClosedWithin A C :=
  fun i hi k hk e => hc i hi k (h i (hb hi) k hk e) e

theorem ClosedWithin.sdiff [DecidableEq V] {C : Finset V} (h : H.ClosedWithin A B)
    (hc : H.ClosedWithin A C) (hb : B ⊆ A) : H.ClosedWithin A (B \ C) := by
  intro i hi k hk e
  obtain ⟨hi, hn⟩ := mem_sdiff.1 hi
  exact mem_sdiff.2 ⟨h _ hi _ hk e, fun hkc => hn (hc k hkc i (hb hi) e.symm)⟩

/-- An inclusion-minimal union of size greater than `m` either
consists of one component or has size at most `2 * m`. -/
theorem ComponentsLE.exists_interval {m : ℕ} (h : H.ComponentsLE r A)
    (hm : 2 * m ≤ r) (ha : m < #A) :
    ∃ B ⊆ A, H.ClosedWithin A B ∧ m < #B ∧ #B ≤ r := by
  classical
  let L := A.powerset.filter fun B => H.ClosedWithin A B ∧ m < #B
  have hn : A ∈ L := mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), fun _ _ _ hk _ => hk, ha⟩
  obtain ⟨B, hb, hmin⟩ := exists_min_image L card ⟨A, hn⟩
  obtain ⟨hb, hc, hmb⟩ := mem_filter.1 hb
  have hba := mem_powerset.1 hb
  obtain ⟨i, hi⟩ := card_pos.1 (Nat.zero_lt_of_lt hmb)
  let C := H.componentOf B i
  have hcb : C ⊆ B := H.componentOf_subset B i
  have hca := hc.trans (H.closedWithin_componentOf B i) hcb
  by_cases hmc : m < #C
  · exact ⟨C, hcb.trans hba, hca, hmc, h C (hcb.trans hba) (isConnectedFinset_componentOf hi)⟩
  refine ⟨B, hba, hc, hmb, ?_⟩
  have hk : #(B \ C) ≤ m := by
    by_contra! hh
    have hh' := hmin (B \ C) (mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hba),
      hc.sdiff hca hba, hh⟩)
    have hp : 0 < #C := card_pos.2 ⟨i, self_mem_componentOf hi⟩
    rw [card_sdiff_of_subset hcb] at hh'
    omega
  rw [card_sdiff_of_subset hcb] at hk
  omega

end SimpleGraph
