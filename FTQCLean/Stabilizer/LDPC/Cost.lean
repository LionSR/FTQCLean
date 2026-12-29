/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.UnitSyndromes

/-!
# Transporting site costs through a parallel deletion

Every other site in a removed row can trigger one extra Pauli on that row's
selected qubit. Redistributing this cost to the other sites multiplies total
cost by at most w − 1 when deleting whole qubits, or w when keeping a local
direction. A repair at a site already in the support costs nothing extra.
-/

open Finset

namespace CheckWeight.Units

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {g : κ → Symp ι F2}
  (U : Units g)

/-- Sites that can flip this check apart from the selected qubit. -/
def others (j : U.J) : Finset ι := (Symp.support (g j.val)).erase (U.site j)

theorem others_card (hw : ∀ j, Symp.weight (g j) ≤ w) (j : U.J) :
    (U.others j).card ≤ w - 1 := by
  have h : column g (U.site j) (U.axis j) j.val ≠ 0 := (U.hit j).trans_ne one_ne_zero
  have hm := (letter_ne_iff _ _).1 ((column_ne _ (U.nonzero j) _ _).1 h).1
  rw [others, card_erase_of_mem hm]
  exact Nat.sub_le_sub_right (hw j.val) 1

variable (c : ι → ℕ)

/-- Distribute each selected site's cost to the other sites in its check. -/
def extra (i : ι) : ℕ := ∑ j : U.J, if i ∈ U.others j then c (U.site j) else 0

/-- Updated cost if selected sites are entirely removed. -/
def charge (i : ι) : ℕ := (if i ∈ U.D then 0 else c i) + U.extra c i

/-- Updated cost if selected sites can still carry an independent direction. -/
def retain (i : ι) : ℕ := c i + U.extra c i

theorem total_extra (hw : ∀ j, Symp.weight (g j) ≤ w) :
    ∑ i, U.extra c i ≤ (w - 1) * ∑ i ∈ U.D, c i := by
  unfold extra
  rw [sum_comm, D, sum_image U.inj.injOn, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (U.others_card hw j)

theorem total_retain (hw : 0 < w) (hg : ∀ j, Symp.weight (g j) ≤ w) :
    ∑ i, U.retain c i ≤ w * ∑ i, c i := by
  unfold retain
  rw [sum_add_distrib]
  have he : (1 + (w - 1)) * ∑ i, c i = w * ∑ i, c i := by rw [Nat.add_sub_of_le hw]
  refine le_trans ?_ he.le
  rw [add_mul, one_mul]
  exact Nat.add_le_add le_rfl ((U.total_extra c hg).trans
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))))

theorem total_charge (hw : 2 ≤ w) (hg : ∀ j, Symp.weight (g j) ≤ w) :
    ∑ i, U.charge c i ≤ (w - 1) * ∑ i, c i := by
  have hsplit : ∑ i, (if i ∈ U.D then 0 else c i) + ∑ i ∈ U.D, c i = ∑ i, c i := by
    have he : ∑ i ∈ U.D, c i = ∑ i, if i ∈ U.D then c i else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [he, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ U.D <;> simp [hi]
  unfold charge
  rw [sum_add_distrib, ← hsplit, mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) (U.total_extra c hg)

/-- Selected rows flipped by an error. -/
def flipped (v : Symp ι F2) : Finset U.J := univ.filter fun j => syndrome g v j.val ≠ 0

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

private theorem meets {v : Symp ι F2} {j : U.J} (hj : j ∈ U.flipped v)
    (hv : U.site j ∉ Symp.support v) : ∃ i ∈ Symp.support v, i ∈ U.others j := by
  by_contra! hn
  have dis : Disjoint (Symp.support (g j.val) : Set ι) (Symp.support v : Set ι) := by
    refine Set.disjoint_left.2 fun i hi hv' => hn i hv' (mem_erase.2 ⟨?_, hi⟩)
    exact fun he => hv (he ▸ hv')
  exact (mem_filter.1 hj).2 (Symp.form_eq_zero_of_disjoint dis
    (Symp.mem_supported_iff.2 Set.Subset.rfl) (Symp.mem_supported_iff.2 Set.Subset.rfl))

theorem repaired_le (v : Symp ι F2) :
    ∑ i ∈ Symp.support (v + U.repair v), c i ≤ ∑ i ∈ Symp.support v, U.retain c i := by
  let B := (U.flipped v).filter fun j => U.site j ∉ Symp.support v
  have hs : Symp.support (v + U.repair v) ⊆ Symp.support v ∪ B.image U.site := by
    intro i hi
    by_cases h : i ∈ Symp.support v
    · exact mem_union_left _ h
    have he := (mem_union.1 (Symp.support_add_subset _ _ hi)).resolve_left h
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (U.support_repair v he)
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hj, h⟩))
  have ds : Disjoint (Symp.support v) (B.image U.site) := by
    refine disjoint_left.2 fun i hi hi' => ?_
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hi'
    exact (mem_filter.1 hj).2 hi
  refine (sum_le_sum_of_subset hs).trans ?_
  unfold retain extra
  rw [sum_union ds, sum_add_distrib, sum_comm (s := Symp.support v) (t := univ)]
  refine Nat.add_le_add le_rfl ?_
  rw [sum_image U.inj.injOn]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (subset_univ _))
  intro j hj
  obtain ⟨i, hi, hi'⟩ := U.meets (mem_filter.1 hj).1 (mem_filter.1 hj).2
  refine le_trans ?_ (single_le_sum (f := fun k =>
    if k ∈ U.others j then c (U.site j) else 0) (fun _ _ => Nat.zero_le _) hi)
  simp [hi']

theorem cost_repaired {A : Finset ι} {v : Symp ι F2} (hv : Symp.support v ⊆ A \ U.D) :
    ∑ i ∈ Symp.support (v + U.repair v), c i ≤ ∑ i ∈ Symp.support v, U.charge c i := by
  refine (U.repaired_le c v).trans (sum_le_sum fun i hi => ?_)
  simp [retain, charge, (mem_sdiff.1 (hv hi)).2]

end CheckWeight.Units
