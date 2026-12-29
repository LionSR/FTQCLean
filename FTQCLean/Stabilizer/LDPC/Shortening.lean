/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Cost

/-!
# Simultaneous shortening along unit syndromes

An error on the surviving sites with zero residual syndrome lifts to an old
zero-syndrome error by adding a local correction. If the lift is in the old
row span, its coefficients on the deleted rows vanish, as seen by pairing it
with the unit errors. Projection then puts the original error in the new row
span. This argument works with arbitrary row dependencies.
-/

open Finset Submodule

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {w l T : ℕ} {C : WeightedChecks ι w l}

namespace Units

/-- Restore every syndrome coordinate using the selected unit directions. -/
theorem syndrome_repaired {g : κ → Symp ι F2} (U : Units g) {v : Symp ι F2}
    (hz : ∀ k ∉ U.J, syndrome g v k = 0) : syndrome g (v + U.repair v) = 0 := by
  rw [map_add, F2.vec_add_eq_zero_iff]
  funext k
  rw [repair, map_sum, Finset.sum_apply]
  by_cases h : syndrome g v k = 0
  · rw [h]
    refine (sum_eq_zero fun j hj => U.miss j _ ?_).symm
    intro he
    exact (mem_filter.1 hj).2 (he ▸ h)
  have hk : k ∈ U.J := Classical.byContradiction fun hk => h (hz k hk)
  let j : U.J := ⟨k, hk⟩
  have hj : j ∈ U.flipped v := mem_filter.2 ⟨mem_univ _, h⟩
  rw [sum_eq_single_of_mem (f := fun c => syndrome g (U.e c) k) j hj (fun b _ hbj =>
    U.miss b k (fun he => hbj (Subtype.ext he.symm))), F2.eq_one_of_ne_zero h]
  exact (U.hit j).symm

variable (U : Units C.g)

private theorem form_repaired {v : Symp ι F2} (hv : Symp.support v ⊆ C.active \ U.D)
    (j : U.J) : Symp.form (U.e j) (v + U.repair v) = 0 := by
  have he : Symp.support (U.e j) ⊆ U.D := by
    rw [U.support_e]
    exact singleton_subset_iff.2 (mem_image_of_mem _ (mem_univ _))
  have hz : Symp.form (U.e j) v = 0 := by
    rw [← form_cut hv, cut_eq_zero he, map_zero, LinearMap.zero_apply]
  rw [map_add, hz, zero_add, repair, map_sum]
  exact sum_eq_zero fun k _ => U.form_e j k

private theorem project {x : Symp ι F2} (hx : x ∈ span F2 (Set.range C.g))
    (he : ∀ j, Symp.form (U.e j) x = 0) :
    cut U.D x ∈ span F2 (Set.range (C.rest U.J U.D)) := by
  obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun F2).1 hx
  rw [← hu, map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul]
  by_cases hk : k ∈ U.J
  · let j : U.J := ⟨k, hk⟩
    have hz := he j
    rw [← hu, map_sum, sum_eq_single_of_mem k (mem_univ k) (fun i _ hi => by
      rw [map_smul, Symp.form_comm, show Symp.form (C.g i) (U.e j) = 0 from U.miss j i hi,
        smul_zero]), map_smul, Symp.form_comm, show Symp.form (C.g k) (U.e j) = 1 from U.hit j,
      smul_eq_mul, mul_one] at hz
    rw [hz, zero_smul]
    exact zero_mem _
  exact smul_mem _ _ (C.rest_mem hk)

/-- One parallel deletion, with an explicit cost budget and exact site count. -/
theorem shorten (hw : 2 ≤ w) (hU : U.D ⊆ C.active) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.n + U.J.card = C.n ∧
      B.total ≤ (w - 1) * C.total := by
  have hd : ∀ v, Symp.support v ⊆ C.active \ U.D → ∑ i ∈ Symp.support v, U.charge C.cost i ≤ l →
      syndrome (C.rest U.J U.D) v = 0 → v ∈ span F2 (Set.range (C.rest U.J U.D)) := by
    intro v hv hc hz
    have hs := (Symp.support_add_subset v (U.repair v)).trans
      (union_subset (hv.trans sdiff_subset) ((U.repair_subset v).trans hU))
    have hx := C.detects _ hs ((U.cost_repaired C.cost hv).trans hc) (U.syndrome_repaired
      fun _ hk => C.syndrome_rest hv hz hk)
    have hm := U.project hx (U.form_repaired hv)
    rwa [map_add, cut_eq_self hv, cut_eq_zero (U.repair_subset v), add_zero] at hm
  obtain ⟨B, hB, hn, ht⟩ := C.shorten hU U.card_D (U.charge C.cost) hd
  rw [U.card_D] at hn
  exact ⟨B, hB, hn, ht.le.trans (U.total_charge C.cost hw C.weight)⟩

end Units

/-- Delete a parallel layer containing at least one site per w sites admitting
a unit syndrome. -/
theorem WeightedChecks.shorten_singletons (C : WeightedChecks ι w l) (hw : 2 ≤ w) (T : ℕ) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ w * B.n + (C.singletons T).card ≤ w * C.n ∧
      B.total ≤ (w - 1) * C.total := by
  have hh : ∀ i ∈ C.singletons T, ∃ a ∈ units C.g i, True := by
    intro i hi
    obtain ⟨a, ha⟩ := (mem_filter.1 hi).2
    exact ⟨a, ha, trivial⟩
  obtain ⟨U, hs, _, hu⟩ := Units.select hh
  have hU : (C.singletons T).card ≤ w * U.J.card := by
    apply U.covered C.weight
    intro i hi
    obtain ⟨a, ha, _, he⟩ := hu i hi
    exact ⟨a, ha, he⟩
  have ha : U.D ⊆ C.active :=
    hs.trans ((filter_subset _ _).trans (filter_subset _ _))
  obtain ⟨B, hB, hn, ht⟩ := U.shorten hw ha
  refine ⟨B, hB, ?_, ht⟩
  rw [← hn, mul_add]
  exact Nat.add_le_add_left hU _

end CheckWeight
