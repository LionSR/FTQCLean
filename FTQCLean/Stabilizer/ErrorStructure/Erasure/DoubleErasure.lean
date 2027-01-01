/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.DoubleSites
import FTQCLean.Stabilizer.ErrorStructure.Erasure.DropFixed
import FTQCLean.Stabilizer.CheckCost.Redundancy.LightBasis
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting
import FTQCLean.Stabilizer.CheckCost.Corners.Moment

/-!
# All sites of degree at most two are jointly correctable

A distance-three code admits one linear correction for every
single-site error whose syndrome is zero or a singleton. These
errors generate both axes of every nonfixed site of degree at
most two. The fixed sites cause no exception to erasure
correction, even if their two checks are locally identical.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι}

/-- Correct all single-site errors with a singleton or empty
syndrome by one linear map. -/
theorem IsGeneratedBy.linear_singletons (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    let g := fun j => (M j).toSymp
    ∃ L : (κ → F2) →ₗ[F2] Symp ι F2,
      ∀ p, #(labels g p) ≤ 1 → letter p - L (readout g (letter p)) ∈ S.hat := by
  classical
  let g (j : κ) := (M j).toSymp
  have hr (j : κ) : ∃ v, ∀ p, columns g p = Pi.single j 1 → letter p - v ∈ S.hat := by
    by_cases h : ∃ q, columns g q = Pi.single j 1
    · obtain ⟨q, hq⟩ := h
      exact ⟨letter q, fun p hp => hm.equal_columns hd (hp.trans hq.symm)⟩
    exact ⟨0, fun p hp => (h ⟨p, hp⟩).elim⟩
  choose v hv using hr
  refine ⟨combine v, fun p hp => ?_⟩
  rw [readout_letter]
  rcases Nat.eq_zero_or_pos (#(labels g p)) with he | he
  · have h₀ : columns g p = 0 := hammingNorm_eq_zero.mp he
    change letter p - combine v (columns g p) ∈ S.hat
    rw [h₀, map_zero, sub_zero]
    apply distGE_iff_symp.mp hd _ _ (by rw [weight_letter]; decide)
    rw [hm.hat_eq, mem_dual_iff, readout_letter]
    exact h₀
  obtain ⟨j, hj⟩ := card_eq_one.mp (hp.antisymm he)
  have hc : columns g p = Pi.single j 1 := by
    funext i
    have hh : columns g p i ≠ 0 ↔ i = j := by
      have h := Finset.ext_iff.mp hj i
      simpa only [labels, mem_filter, mem_univ, true_and, mem_singleton] using h
    rcases F2.eq_zero_or_eq_one (columns g p i) with h | h
    · have hi : i ≠ j := fun ht => (hh.mpr ht) h
      simp [hi, h]
    have hi : i = j := hh.mp (h ▸ one_ne_zero)
    rw [h, hi, Pi.single_eq_same]
  have hh : combine v (columns g p) = v j := by
    funext i
    rw [combine_apply, hc, single_dotProduct, one_mul]
  change letter p - combine v (columns g p) ∈ S.hat
  rw [hh]
  exact hv j p hc

/-- **Joint erasure test from the check incidence graph.** It
is enough to count touches. They can come from any generating
list, with no independence or purity assumption. -/
theorem IsGeneratedBy.corrects_double (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {D : Finset ι} (hD : ∀ i ∈ D, siteLoad (fun j => (M j).toSymp) i ≤ 2) :
    S.CorrectsErasure D := by
  let g (j : κ) := (M j).toSymp
  obtain ⟨L, hl⟩ := hm.linear_singletons hd
  let V := S.hat.comap (LinearMap.id - L.comp (readout g))
  have hs : S.hat ≤ V := by
    intro x hx
    have h₀ : readout g x = 0 := mem_dual_iff.mp (hm.hat_eq ▸ S.hat_le_dual hx)
    change x - L (readout g x) ∈ S.hat
    rwa [h₀, map_zero, sub_zero]
  rw [correctsErasure_iff_symp]
  rintro v ⟨hv, hw⟩
  have hi (i : ι) (h : i ∈ D) :
      v (.inr i) • letter (i, 0) + v (.inl i) • letter (i, 1) ∈ V := by
    by_cases ht : ∃ t, letter (i, t) ∈ S.hat
    · apply hs
      have he : v (.inr i) • letter (i, 0) + v (.inl i) • letter (i, 1) =
          Symp.mk (Pi.single i (v (.inl i))) (Pi.single i (v (.inr i))) := by
        ext (j | j) <;> by_cases hj : j = i <;> simp [letter, hj]
      rw [he]
      apply distGE_iff_symp.mp hd
      · rw [mem_dual]
        intro w ha
        simpa only [form_eq_add, x_mk, z_mk, dotProduct_single, single_dotProduct, x_apply,
          z_apply] using fixed_coordinate ht (S.hat_le_dual ha) hv
      have hu : support (Symp.mk (Pi.single i (v (.inl i))) (Pi.single i (v (.inr i)))) ⊆
          ({i} : Finset ι) := by
        intro j hj
        by_contra hn
        simp [show j ≠ i from fun he => hn (mem_singleton.mpr he)] at hj
      exact (card_le_card hu).trans_lt (by rw [card_singleton]; decide)
    obtain ⟨hz, hx⟩ := hm.light_axes hd (V := V) hl i (hD i h)
      (fun t hh => (ht ⟨t, hh⟩).elim)
    exact V.add_mem (V.smul_mem _ hz) (V.smul_mem _ hx)
  have hh : v ∈ V := (sum_axes hw) ▸ V.sum_mem hi
  change v - L (readout g v) ∈ S.hat at hh
  have h₀ : readout g v = 0 := mem_dual_iff.mp (hm.hat_eq ▸ hv)
  rwa [h₀, map_zero, sub_zero] at hh

/-- At most one low-degree site per independent check. -/
theorem IsGeneratedBy.double_count (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    #(light (fun j => (M j).toSymp) 2) ≤ S.rank := by
  let D := light (fun j => (M j).toSymp) 2
  have hh : S.CorrectsErasure D := hm.corrects_double hd (fun _ hi => (mem_filter.mp hi).2)
  have he := S.numLogical_le_card_compl_of_correctsErasure hh
  rw [card_compl] at he
  have := S.rank_add_numLogical
  have := card_le_univ D
  change #D ≤ S.rank
  omega

end StabCode
