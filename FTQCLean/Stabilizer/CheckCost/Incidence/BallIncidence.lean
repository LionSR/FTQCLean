/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.IncidencePacking
import FTQCLean.ForMathlib.Coding.SupportBall
import FTQCLean.Quantum.Code.HammingBound.Small

/-!
# Label counts and site incidences of partial Pauli balls

Each fixed site occurs nontrivially in precisely three times a
smaller Pauli ball. A selected next layer can be charged using
only its maximum degree.
-/

open Finset QCode

namespace Symp

variable {ι : Type*} [DecidableEq ι] {X : Finset ι} {t d : ℕ}
  {G H : Finset (Finset ι)}

theorem labelCount_add (h : H ⊆ X.powersetCard (t + 1)) :
    labelCount (X.supportBall t ∪ H) = labelCount (X.supportBall t) + #H * 3 ^ (t + 1) := by
  have hd : Disjoint (X.supportBall t) H := disjoint_left.mpr fun A ha hh => by
    have := (mem_supportBall.mp ha).2
    have := (mem_powersetCard.mp (h hh)).2
    omega
  rw [labelCount_union hd, labelCount_uniform (G := H) (t := t + 1)
    (fun A ha => (mem_powersetCard.mp (h ha)).2)]

theorem supportBall_step (X : Finset ι) (t : ℕ) :
    X.supportBall (t + 1) = X.supportBall t ∪ X.powersetCard (t + 1) := by
  ext A
  rw [mem_union, mem_supportBall, mem_supportBall, mem_powersetCard]
  exact ⟨fun h => (lt_or_eq_of_le h.2).imp (fun h' => ⟨h.1, by omega⟩)
    (fun h' => ⟨h.1, h'⟩), fun h => h.elim (fun h' => ⟨h'.1, h'.2.trans (Nat.le_succ _)⟩)
      (fun h' => ⟨h'.1, h'.2.le⟩)⟩

omit [DecidableEq ι] in
theorem supportBall_empty_radius (X : Finset ι) : X.supportBall 0 = {∅} := by
  ext A
  simp only [mem_supportBall, nonpos_iff_eq_zero, card_eq_zero, mem_singleton,
    and_iff_right_iff_imp]
  exact fun h => h ▸ empty_subset X

omit [DecidableEq ι] in
theorem labelCount_ball (X : Finset ι) (t : ℕ) :
    labelCount (X.supportBall t) = volume t #X := by
  classical
  unfold volume
  induction t with
  | zero => simp [supportBall_empty_radius, labelCount]
  | succ t ih =>
    rw [supportBall_step, labelCount_add Subset.rfl, ih, card_powersetCard,
      sum_range_succ _ (t + 1), mul_comm ((#X).choose (t + 1))]

theorem IncidenceLE.union {a b : ℕ} (hg : IncidenceLE G a) (hh : IncidenceLE H b)
    (hd : Disjoint G H) : IncidenceLE (G ∪ H) (a + b) := by
  intro i
  rw [filter_union, labelCount_union (hd.mono (filter_subset _ _) (filter_subset _ _))]
  exact Nat.add_le_add (hg i) (hh i)

theorem incidence_layer (X : Finset ι) (t : ℕ) :
    IncidenceLE (X.powersetCard (t + 1)) (((#X - 1).choose t) * 3 ^ (t + 1)) := by
  intro i
  rw [labelCount_uniform (t := t + 1) (fun A h => (mem_powersetCard.mp (mem_filter.mp h).1).2)]
  apply Nat.mul_le_mul_right
  by_cases hi : i ∈ X
  · simpa only [singleton_subset_iff, card_singleton, Nat.add_sub_cancel] using
      (card_filter_powersetCard_subset {i} X (t + 1) (singleton_subset_iff.mpr hi)
        (by simp)).le
  have h : (X.powersetCard (t + 1)).filter (i ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro A ha
    exact hi ((mem_powersetCard.mp (mem_filter.mp ha).1).1 (mem_filter.mp ha).2)
  rw [h, card_empty]
  exact Nat.zero_le _

theorem incidence_ball (X : Finset ι) (t : ℕ) :
    IncidenceLE (X.supportBall (t + 1)) (3 * volume t (#X - 1)) := by
  induction t with
  | zero =>
    intro i
    rw [supportBall_step, supportBall_empty_radius, filter_union,
      show ({∅} : Finset (Finset ι)).filter (i ∈ ·) = ∅ by simp, empty_union]
    simpa [volume] using incidence_layer X 0 i
  | succ t ih =>
    rw [supportBall_step]
    have hd : Disjoint (X.supportBall (t + 1)) (X.powersetCard (t + 1 + 1)) := by
      apply disjoint_left.mpr
      intro A ha hh
      have := (mem_supportBall.mp ha).2
      have := (mem_powersetCard.mp hh).2
      omega
    convert ih.union (incidence_layer X (t + 1)) hd using 1
    unfold volume
    rw [sum_range_succ _ (t + 1), pow_succ _ (t + 1)]
    ring

end Symp
