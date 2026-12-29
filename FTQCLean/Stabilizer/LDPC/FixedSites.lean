/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.WeightedChecks

/-!
# Removing fixed sites

A failure to distinguish two Pauli letters gives a nonzero weight-one vector
with zero syndrome. At an affordable site it is a row combination. Clearing the
site therefore makes one of the rows redundant, without increasing any costs.
-/

open Finset Submodule

namespace CheckWeight.WeightedChecks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w l T : ℕ}
  (C : WeightedChecks ι w l)

private theorem redundant_row {v : Symp ι F2} {D : Finset ι}
    (hne : v ≠ 0) (hv : v ∈ span F2 (Set.range C.g)) (hs : Symp.support v ⊆ D) :
    ∃ j : C.Row, ∀ k, cut D (C.g k) ∈ span F2 (Set.range (C.rest {j} D)) := by
  classical
  obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun F2).1 hv
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! hz
    exact hne (hu.symm.trans (by simp [hz]))
  have he := congrArg (cut D) hu
  rw [map_sum, ← add_sum_erase _ _ (mem_univ j), F2.eq_one_of_ne_zero hj, one_smul,
    cut_eq_zero hs, F2.vec_add_eq_zero_iff] at he
  refine ⟨j, fun k => ?_⟩
  by_cases hk : k = j
  · rw [hk, he]
    refine sum_mem fun b hb => ?_
    rw [map_smul]
    exact smul_mem _ _ (C.rest_mem (by simpa using (mem_erase.1 hb).1))
  exact C.rest_mem (by simpa using hk)

private theorem remove_fixed {i : ι} (hi : i ∈ C.active) (hc : C.cost i ≤ l)
    (h : ¬Full C.g i) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.n + 1 = C.n ∧ B.total = C.total := by
  classical
  rw [full_iff] at h
  push Not at h
  obtain ⟨a, ha, hz⟩ := h
  have he := support_atSite ha i
  have hm := C.detects (atSite i a) (by simpa [he] using hi) (by simpa [he] using hc) hz
  have hn : atSite i a ≠ 0 := fun h' => ha (by rw [← letter_atSite i a, h', map_zero])
  obtain ⟨j, hj⟩ := C.redundant_row hn hm he.subset
  suffices ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.n + ({i} : Finset ι).card = C.n ∧
      B.total = ∑ b, C.cost b from by simpa [total] using this
  apply C.shorten (J := {j}) (singleton_subset_iff.2 hi) (by simp)
  intro v hv hcost hv0
  have hv' : v ∈ span F2 (Set.range C.g) := by
    apply C.detects v (hv.trans sdiff_subset) hcost
    funext k
    rw [syndrome_apply, ← form_cut hv]
    exact Symp.mem_dual.1 ((syndrome_eq_zero _).1 hv0) _ (hj k)
  obtain ⟨u, hu⟩ := (mem_span_range_iff_exists_fun F2).1 hv'
  rw [← cut_eq_self hv, ← hu, map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul]
  exact smul_mem _ _ (hj k)

/-- Clear every affordable site of deficient local syndrome rank, preserving
both total cost and the difference between site count and row count. -/
theorem clean (C : WeightedChecks ι w l) (hT : T ≤ l) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.total = C.total ∧
      ∀ i ∈ B.low T, Full B.g i := by
  by_cases h : ∀ i ∈ C.low T, Full C.g i
  · exact ⟨C, ⟨le_rfl, rfl, Subset.rfl⟩, rfl, h⟩
  push Not at h
  obtain ⟨i, hi, hbad⟩ := h
  obtain ⟨ha, hc⟩ := mem_filter.1 hi
  obtain ⟨B, hB, hn, ht⟩ := C.remove_fixed ha (hc.trans hT) hbad
  obtain ⟨F, hF, hf, hall⟩ := clean B hT
  exact ⟨F, hB.trans hF, hf.trans ht, hall⟩
termination_by C.n
decreasing_by omega

end CheckWeight.WeightedChecks
