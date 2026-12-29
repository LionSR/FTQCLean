/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ForcedFaults

/-!
# Independent hazards with overlapping sets of lost qubits

A trigger j erases the sites H j. Different triggers occur independently,
but several can hit the same atom. For example, a qubit may be lost by
either of two pair gates. The output flag records the union of the losses.
This is a static channel model with known final erasures.
-/

open Finset

namespace HazardLoss

variable {ι β : Type*} [DecidableEq ι] (H : β → Finset ι)

/-- Physical erasures when the triggers in E occur. -/
def lost (E : Finset β) : Finset ι := E.biUnion H

@[simp] theorem mem_lost {i : ι} {E : Finset β} :
    i ∈ lost H E ↔ ∃ j ∈ E, i ∈ H j := mem_biUnion

theorem lost_mono : Monotone (lost H) := fun _ _ h _ hi =>
  let ⟨j, hj, he⟩ := (mem_lost H).1 hi
  (mem_lost H).2 ⟨j, h hj, he⟩

@[simp] theorem lost_empty : lost H ∅ = ∅ := by simp [lost]

theorem lost_insert [DecidableEq β] (j : β) (E : Finset β) :
    lost H (insert j E) = H j ∪ lost H E := by
  ext i
  simp [or_and_right, exists_or]

variable [Fintype β]

/-- The triggers incident to a site. -/
def incident (i : ι) : Finset β := univ.filter fun j => i ∈ H j

@[simp] theorem mem_incident {i : ι} {j : β} : j ∈ incident H i ↔ i ∈ H j := by
  simp [incident]

variable [DecidableEq β]

/-- All triggers which could hit a region. -/
def touching (U : Finset ι) : Finset β := U.biUnion (incident H)

@[simp] theorem mem_touching {j : β} {U : Finset ι} :
    j ∈ touching H U ↔ ∃ i ∈ U, i ∈ H j := by simp [touching]

theorem card_touching_le {r : ℕ} (hr : ∀ i, (incident H i).card ≤ r) (U : Finset ι) :
    (touching H U).card ≤ U.card * r :=
  card_biUnion_le_card_mul _ _ _ fun i _ => hr i

theorem disjoint_lost {U : Finset ι} {E : Finset β} :
    Disjoint U (lost H E) ↔ Disjoint (touching H U) E := by
  simp only [disjoint_left, mem_lost, mem_touching]
  grind

/-- Conflicts across two copies, including a trigger itself if nonempty. -/
def conflicts (j : β) : Finset β := touching H (H j)

theorem conflicts_symm (i j : β) : i ∈ conflicts H j ↔ j ∈ conflicts H i := by
  simp only [conflicts, mem_touching]
  exact exists_congr fun _ => and_comm

/-- A trigger of size B and incidence at most r + 1 per qubit has at
most Br other conflicting triggers. -/
theorem card_conflicts_le {B r : ℕ} (hB : ∀ j, (H j).card ≤ B)
    (hr : ∀ i, (incident H i).card ≤ r + 1) (j : β) :
    (conflicts H j).card ≤ B * r + 1 := by
  let K := (H j).biUnion fun i => (incident H i).erase j
  have hk : (conflicts H j).erase j ⊆ K := by
    intro l hl
    obtain ⟨hne, hmem⟩ := mem_erase.1 hl
    obtain ⟨i, hi, hi'⟩ := (mem_touching H).1 hmem
    exact mem_biUnion.2 ⟨i, hi, mem_erase.2 ⟨hne, (mem_incident H).2 hi'⟩⟩
  have hK : K.card ≤ (H j).card * r := card_biUnion_le_card_mul _ _ _ fun i hi => by
    rw [card_erase_of_mem ((mem_incident H).2 hi)]
    have := hr i
    omega
  have h := (card_le_card hk).trans (hK.trans (Nat.mul_le_mul_right r (hB j)))
  by_cases h' : j ∈ conflicts H j
  · rw [card_erase_of_mem h'] at h
    omega
  rw [erase_eq_of_notMem h'] at h
  omega

/-- Site loss probability. Different sites need not be independent. -/
noncomputable def rate (p : β → ℝ) (i : ι) : ℝ :=
  1 - ∏ j ∈ incident H i, (1 - p j)

theorem survival (p : β → ℝ) (U : Finset ι) :
    ∑ E with Disjoint U (lost H E), faultWeight p E =
      ∏ j ∈ touching H U, (1 - p j) := by
  simpa only [disjoint_lost, empty_subset, true_and, prod_empty, one_mul] using
    sum_faultWeight_forced p (show Disjoint (∅ : Finset β) (touching H U) by simp)

theorem loss_prob (p : β → ℝ) (i : ι) :
    ∑ E with i ∈ lost H E, faultWeight p E = rate H p i := by
  have h := sum_filter_add_sum_filter_not univ (fun E => i ∈ lost H E) (faultWeight p)
  have hv : ∑ E with i ∉ lost H E, faultWeight p E =
      ∏ j ∈ incident H i, (1 - p j) := by
    simpa only [disjoint_singleton_left, touching, singleton_biUnion] using survival H p {i}
  rw [hv, sum_faultWeight] at h
  exact eq_sub_of_add_eq h

theorem expected_card [Fintype ι] (p : β → ℝ) :
    ∑ E, faultWeight p E * ((lost H E).card : ℝ) = ∑ i, rate H p i := by
  have h (E : Finset β) : ((lost H E).card : ℝ) =
      ∑ i, if i ∈ lost H E then (1 : ℝ) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [h, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, loss_prob]

omit [DecidableEq β] in
theorem rate_uniform (p : ℝ) {r : ℕ} {i : ι} (h : (incident H i).card = r) :
    rate H (fun _ => p) i = 1 - (1 - p) ^ r := by
  rw [rate, prod_const, h]

end HazardLoss
