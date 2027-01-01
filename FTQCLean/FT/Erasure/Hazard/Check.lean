/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.DegreeProfile
import FTQCLean.FT.Erasure.Hazard.Coupling

/-!
# Sparse checks under overlapping hazards

A check is labeled by the triggers incident to its support. Restrict it
to the union of all losses. This is a coherent check view even when the
trigger footprints overlap. It lets the exact loss-class and degree
bounds apply without assigning individual atoms to a unique trigger.
-/

open Finset Module Submodule GroupLoss

namespace HazardLoss

variable {ι β κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  (H : β → Finset ι)

/-- Only the triggers touching a Pauli support affect its restriction. -/
theorem project_lost_inter (v : Symp ι F2) (E : Finset β) :
    project id (lost H (touching H (Symp.support v) ∩ E)) v = project id (lost H E) v := by
  have he (i) (hi : i ∈ Symp.support v) :
      i ∈ lost H (touching H (Symp.support v) ∩ E) ↔ i ∈ lost H E := by
    refine ⟨fun h => lost_mono H inter_subset_right h, fun h => ?_⟩
    obtain ⟨j, hj, hj'⟩ := (mem_lost H).1 h
    exact (mem_lost H).2 ⟨j, mem_inter.2 ⟨(mem_touching H).2 ⟨i, hi, hj'⟩, hj⟩, hj'⟩
  funext k
  cases k with
  | inl i =>
    by_cases hi : i ∈ Symp.support v
    · simp [project, he i hi, -mem_lost]
    simp [project, (Symp.notMem_support.1 hi).1]
  | inr i =>
    by_cases hi : i ∈ Symp.support v
    · simp [project, he i hi, -mem_lost]
    simp [project, (Symp.notMem_support.1 hi).2]

variable (g : κ → Symp ι F2)

/-- Check views indexed by trigger sets, with physical restrictions
indexed by their union. -/
def views : CheckViews β κ (Symp ι F2) where
  flags i := touching H (Symp.support (g i))
  view D := project id (lost H D) ∘ g
  empty := by
    funext i k
    cases k <;> simp [project]
  inter i E := project_lost_inter H (g i) E

theorem localRank_le (j : β) : (views H g).localRank j ≤ 2 * (H j).card := by
  rw [← Symp.finrank_supported]
  refine Submodule.finrank_mono (span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  change project id (lost H {j}) (g i) ∈ _
  rw [project, sites_id, lost, singleton_biUnion]
  exact Symp.restrict_mem_supported _ _

variable (S : StabCode ι)

/-- Pointwise rank-nullity applies on the union of losses. -/
theorem meanNullity_le [Fintype κ] (hmem : ∀ i, g i ∈ S.hat)
    (hli : LinearIndependent F2 g) {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    (views H g).meanNullity r ≤ PatternLoss.meanSurviving (lost H) S (faultWeight r) := by
  refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_)
    (faultWeight_nonneg hr hr' E)
  have h := nullity_le_stabilizerCount id g S hmem hli (lost H E)
  rwa [sites_id] at h

/-- Finite surviving-rank floor. Here w counts *triggers*, including
all hazards that could hit any site of a check. -/
theorem meanSurviving_ge {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w a : ℕ}
    (hw : ∀ i, (touching H (Symp.support (M i).toSymp)).card ≤ w)
    (ha : ∀ j, 2 * (H j).card ≤ a) (t : ℕ) :
    checkFloor p w a t S.rank (Fintype.card β) ≤
      PatternLoss.meanSurviving (lost H) S (faultWeight (fun _ => p)) := by
  obtain ⟨u, he, hli⟩ := hM.exists_hat_basis
  let v (i : Fin S.rank) := (M (u i)).toSymp
  have hm (i : Fin S.rank) : v i ∈ S.hat := by
    rw [← he]
    exact subset_span (Set.mem_range_self (f := v) i)
  have h := (views H v).mean_ge_checkFloor hp hp' (fun i => hw (u i))
    (fun _ => 0) (fun j => (localRank_le H v j).trans (ha j)) t
  simp only [Nat.cast_zero, sum_const_zero, mul_zero, add_zero, Fintype.card_fin] at h
  exact h.trans (meanNullity_le H v S hm hli (fun _ => hp) (fun _ => hp'))

/-- **Leakage under overlapping hazards.** The mean physical loss is
computed from individual incidences. The sparse-check correction uses
each trigger's own failure rate. -/
theorem meanLogical_ge_checkFloor {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w a : ℕ}
    (hw : ∀ i, (touching H (Symp.support (M i).toSymp)).card ≤ w)
    (ha : ∀ j, 2 * (H j).card ≤ a)
    {Q : ErasurePairing (lost H) (faultWeight (fun _ => p))} {η : ℝ}
    (hq : Q.MarginalLE η) (hη : η ≤ 1) (t : ℕ) :
    2 * (∑ i, rate H (fun _ => p) i) - S.rank +
      (1 - η) * checkFloor p w a t S.rank (Fintype.card β) ≤
        PatternLoss.meanLogical (lost H) S (faultWeight (fun _ => p)) := by
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have h := PatternLoss.meanLogical_ge _ S (sum_faultWeight _) hq
  rw [expected_card] at h
  have hs := meanSurviving_ge H S hM hp hp' hw ha t
  linarith only [h, hk, mul_le_mul_of_nonneg_left hs (sub_nonneg.2 hη)]

end HazardLoss
