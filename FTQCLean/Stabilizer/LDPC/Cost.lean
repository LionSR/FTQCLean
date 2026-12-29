/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.UnitSyndromes

/-!
# Transporting site costs through a parallel deletion

Every surviving site in a removed row can trigger one extra Pauli on that
row's selected qubit. Redistribute the selected qubit's cost to the other
sites of the row. The total cost grows by a factor of at most w − 1.
-/

open Finset

namespace CheckWeight.WeightedChecks.Units

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w l : ℕ} {C : WeightedChecks ι w l}
  (U : C.Units)

/-- Sites that can flip this row after the selected qubit is removed. -/
def others (j : U.J) : Finset ι := (Symp.support (C.g j.val)).erase (U.site j)

theorem others_card (j : U.J) : (U.others j).card ≤ w - 1 := by
  have h : column C.g (U.site j) (U.axis j) j.val ≠ 0 := (U.hit j).trans_ne one_ne_zero
  have hm := (letter_ne_iff _ _).1 ((column_ne _ (U.nonzero j) _ _).1 h).1
  rw [others, card_erase_of_mem hm]
  exact Nat.sub_le_sub_right (C.weight j.val) 1

/-- Distribute each deleted site's cost to the other sites of its check. -/
def charge (i : ι) : ℕ := (if i ∈ U.D then 0 else C.cost i) +
  ∑ j : U.J, if i ∈ U.others j then C.cost (U.site j) else 0

theorem total_charge (hw : 2 ≤ w) : ∑ i, U.charge i ≤ (w - 1) * C.total := by
  unfold charge
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ (α := U.J))]
  have hsplit : ∑ i, (if i ∈ U.D then 0 else C.cost i) + ∑ j : U.J, C.cost (U.site j) =
      C.total := by
    have hD : ∑ j : U.J, C.cost (U.site j) = ∑ i ∈ U.D, C.cost i :=
      (sum_image U.inj.injOn).symm
    have he : ∑ i ∈ U.D, C.cost i = ∑ i, if i ∈ U.D then C.cost i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hD, he, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ U.D <;> simp [hi]
  calc
    _ ≤ ∑ i, (if i ∈ U.D then 0 else C.cost i) + ∑ j : U.J, (w - 1) * C.cost (U.site j) := by
      gcongr with j
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (U.others_card j)
    _ ≤ (w - 1) * C.total := by
      rw [← hsplit, mul_add, ← mul_sum]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl

/-- Selected rows flipped by an error. -/
def flipped (v : Symp ι F2) : Finset U.J :=
  univ.filter fun j => syndrome C.g v j.val ≠ 0

/-- A local correction restoring the deleted syndrome coordinates. -/
def repair (v : Symp ι F2) : Symp ι F2 := ∑ j ∈ U.flipped v, U.e j

theorem support_repair (v : Symp ι F2) :
    Symp.support (U.repair v) ⊆ (U.flipped v).image U.site := by
  intro i hi
  by_contra hn
  refine (letter_ne_iff _ _).2 hi ?_
  rw [repair, map_sum]
  exact sum_eq_zero fun j hj => letter_atSite_of_ne
    (fun h => hn (mem_image.2 ⟨j, hj, h.symm⟩)) _

theorem repair_subset (v : Symp ι F2) : Symp.support (U.repair v) ⊆ U.D :=
  (U.support_repair v).trans (image_mono _ (subset_univ _))

private theorem meets {v : Symp ι F2} (hv : Symp.support v ⊆ C.active \ U.D)
    {j : U.J} (hj : j ∈ U.flipped v) : ∃ i ∈ Symp.support v, i ∈ U.others j := by
  by_contra! hn
  have dis : Disjoint (Symp.support (C.g j.val) : Set ι) (Symp.support v : Set ι) := by
    refine Set.disjoint_left.2 fun i hi hv' => hn i hv' (mem_erase.2 ⟨?_, hi⟩)
    intro he
    exact (mem_sdiff.1 (hv hv')).2 (mem_image.2 ⟨j, mem_univ _, he.symm⟩)
  exact (mem_filter.1 hj).2 (Symp.form_eq_zero_of_disjoint dis
    (Symp.mem_supported_iff.2 Set.Subset.rfl) (Symp.mem_supported_iff.2 Set.Subset.rfl))

theorem cost_repaired {v : Symp ι F2} (hv : Symp.support v ⊆ C.active \ U.D) :
    ∑ i ∈ Symp.support (v + U.repair v), C.cost i ≤ ∑ i ∈ Symp.support v, U.charge i := by
  have ds : Disjoint (Symp.support v) (Symp.support (U.repair v)) :=
    disjoint_left.2 fun _ hi hi' => (mem_sdiff.1 (hv hi)).2 (U.repair_subset v hi')
  refine (sum_le_sum_of_subset (Symp.support_add_subset v (U.repair v))).trans ?_
  unfold charge
  rw [sum_union ds, sum_add_distrib, sum_comm (s := Symp.support v) (t := univ)]
  refine Nat.add_le_add (sum_le_sum fun i hi => by simp [(mem_sdiff.1 (hv hi)).2]) ?_
  refine (sum_le_sum_of_subset (U.support_repair v)).trans ?_
  rw [sum_image U.inj.injOn]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
  intro j hj
  obtain ⟨i, hi, hi'⟩ := U.meets hv hj
  refine le_trans ?_ (single_le_sum (f := fun k =>
    if k ∈ U.others j then C.cost (U.site j) else 0) (fun _ _ => Nat.zero_le _) hi)
  simp [hi']

end CheckWeight.WeightedChecks.Units
