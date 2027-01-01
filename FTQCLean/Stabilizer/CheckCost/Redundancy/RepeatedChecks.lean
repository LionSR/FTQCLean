/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalDistance
import FTQCLean.Symplectic.FlagCover
import FTQCLean.Symplectic.FlagKernel

/-!
# Logical distance profiles after repeating checks

For weight at least two, repeating stabilizer labels in an odd
number of layers preserves the whole protected profile. Coupling
additional checks to flags restricts the surviving logical pairs
to the original centralizer of their labels. The statement holds
even when the short logicals of the input code are noncommuting.
-/

open Symp Symp.Repetition

namespace StabCode

variable {ι τ μ κ : Type*} [Fintype ι] [Fintype τ] {S : StabCode ι} {m : ℕ}

/-- Stabilizer labels are always in the radical of the protected space. -/
theorem hat_le_radical_protectedPaulis (S : StabCode ι) (m : ℕ) :
    S.hat ≤ radical (S.protectedPaulis m) := by
  apply le_inf
  · simpa only [dual_dual, protectedPaulis] using dual_le_dual
      (sup_le S.hat_le_dual (S.shortNormalizer_le_dual m))
  · rw [protectedPaulis, dual_dual]
    exact le_sup_left

theorem protectedPaulis_of_repeat {T : StabCode (Site ι τ)}
    (ht : T.hat = S.hat.map (lift τ)) (hm : 2 ≤ m) :
    T.protectedPaulis m = (S.protectedPaulis m).map (lift τ) := by
  ext v
  rw [mem_protectedPaulis, ht, mem_dual_map]
  constructor
  · rintro ⟨hv, hh⟩
    obtain ⟨w, rfl⟩ := exists_lift_of_kernel (v := v) fun u hu hw =>
      hh u (mem_dual_map.2 (by rw [hu]; exact Submodule.zero_mem _)) (hw.trans hm)
    rw [parity_lift] at hv
    refine ⟨w, mem_protectedPaulis.2 ⟨hv, fun u hu hw => ?_⟩, rfl⟩
    have hh' := hh (first τ u) (mem_dual_map.2 (by rwa [parity_first]))
      ((weight_first _).trans_le hw)
    rwa [form_comm, form_lift, parity_first, form_comm] at hh'
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw', hh⟩ := mem_protectedPaulis.1 hw
    rw [parity_lift]
    refine ⟨hw', fun u hu hw => ?_⟩
    rw [form_comm, form_lift, form_comm]
    exact hh _ (mem_dual_map.1 hu) ((weight_parity_le _).trans hw)

/-- Bare repetition preserves every protected pair and contributes no
additional pairs at weight at least two. -/
theorem distanceQubits_of_repeat {T : StabCode (Site ι τ)}
    (ht : T.hat = S.hat.map (lift τ)) (hm : 2 ≤ m) :
    T.distanceQubits m = S.distanceQubits m := by
  change ebitNum (T.protectedPaulis m) = _
  rw [protectedPaulis_of_repeat ht hm, ebitNum_map _ lift_injective form_lift_lift]
  rfl

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
    {L : μ × κ → Symp ι F2} {T : StabCode (Site ι (Index μ κ))}

/-- Repeat the original checks, then add the flagged labels. -/
def flaggedHat (S : StabCode ι) (L : μ × κ → Symp ι F2) :
    Submodule F2 (Symp (Site ι (Index μ κ)) F2) :=
  S.hat.map (lift _) ⊔ Submodule.span F2 (Set.range (flag L))

theorem mem_dual_flaggedHat {p : Symp (Site ι (Index μ κ)) F2} :
    p ∈ dual (S.flaggedHat L) ↔ parity p ∈ dual S.hat ∧ ∀ j, form p (flag L j) = 0 := by
  have he : dual (S.flaggedHat L) = dual (S.hat.map (lift (Index μ κ))) ⊓
      dual (Submodule.span F2 (Set.range (flag L))) := LinearMap.BilinForm.orthogonal_sup
  rw [he, Submodule.mem_inf, mem_dual_map, mem_dual_span, Set.forall_mem_range]
  exact and_congr_right fun _ => forall_congr' fun _ => form_eq_zero_comm

theorem exists_flaggedHat (hL : ∀ j, L j ∈ dual S.hat) (hc : ∀ i j, form (L i) (L j) = 0) :
    ∃ T : StabCode (Site ι (Index μ κ)), T.hat = S.flaggedHat L := by
  apply exists_hat_eq
  rw [isIsotropic_iff_le_dual]
  refine sup_le ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
  · rintro _ ⟨v, hv, rfl⟩
    rw [mem_dual_flaggedHat, parity_lift]
    exact ⟨S.hat_le_dual hv, fun j => by rw [form_lift, parity_flag]; exact hL j _ hv⟩
  · change flag L j ∈ dual (S.flaggedHat L)
    rw [mem_dual_flaggedHat, parity_flag]
    exact ⟨hL j, fun i => by rw [form_flag_flag, hc]⟩

private theorem lift_mem_protectedPaulis_flagged (ht : T.hat = S.flaggedHat L)
    (hm : Fintype.card μ ≤ m) {w : Symp ι F2} :
    lift (Index μ κ) w ∈ T.protectedPaulis m ↔
      w ∈ S.protectedPaulis m ⊓ dual (Submodule.span F2 (Set.range L)) := by
  rw [mem_protectedPaulis, ht, mem_dual_flaggedHat, parity_lift, Submodule.mem_inf,
    mem_protectedPaulis, mem_dual_span, Set.forall_mem_range]
  simp only [form_lift, parity_flag]
  constructor
  · rintro ⟨⟨hw, hl⟩, hh⟩
    refine ⟨⟨hw, fun u hu hw' => ?_⟩, fun j => form_eq_zero_comm.1 (hl j)⟩
    obtain ⟨p, hp, hu', hf⟩ := exists_of_parity_form L hm hw' 0
    have hn := hh p (mem_dual_flaggedHat.2 ⟨hu'.symm ▸ hu, hf⟩) hp
    rwa [form_comm, form_lift, hu', form_comm] at hn
  · rintro ⟨⟨hw, hh⟩, hl⟩
    refine ⟨⟨hw, fun j => form_eq_zero_comm.1 (hl j)⟩, fun u hu hw' => ?_⟩
    rw [form_comm, form_lift, form_comm]
    exact hh _ (mem_dual_flaggedHat.1 hu).1 ((weight_parity_le _).trans hw')

/-- The exact number of remaining logical pairs, after imposing the
flagged checks, is the symplectic rank of a single original centralizer. -/
theorem distanceQubits_of_flagged (ht : T.hat = S.flaggedHat L)
    (h₃ : 3 ≤ m) (hm : Fintype.card μ + 2 ≤ m) :
    T.distanceQubits m =
      ebitNum (S.protectedPaulis m ⊓ dual (Submodule.span F2 (Set.range L))) := by
  let U := S.protectedPaulis m ⊓ dual (Submodule.span F2 (Set.range L))
  have hf : Submodule.span F2 (Set.range (flag L)) ≤ radical (T.protectedPaulis m) :=
    le_trans (by rw [ht]; exact le_sup_right) (T.hat_le_radical_protectedPaulis m)
  have he (w : Symp ι F2) : lift (Index μ κ) w ∈ T.protectedPaulis m ↔ w ∈ U :=
    lift_mem_protectedPaulis_flagged ht (by omega)
  have hm' : U.map (lift (Index μ κ)) ⊔ radical (T.protectedPaulis m) = T.protectedPaulis m := by
    refine le_antisymm (sup_le ?_ (radical_le _)) ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (he w).2 hw
    · intro v hv
      obtain ⟨w, g, hg, rfl⟩ := exists_lift_add_flags (v := v) (L := L) h₃ hm fun u hu hh hw =>
        (mem_protectedPaulis.1 hv).2 u (by
          rw [ht, mem_dual_flaggedHat, hu]
          exact ⟨Submodule.zero_mem _, hh⟩) hw
      refine Submodule.mem_sup.2 ⟨_, ⟨w, (he w).1 ?_, rfl⟩, g, hf hg, rfl⟩
      exact (Submodule.add_mem_iff_left _ (radical_le _ (hf hg))).1 hv
  change ebitNum (T.protectedPaulis m) = _
  rw [← ebitNum_eq_of_sup_radical hm', ebitNum_map _ lift_injective form_lift_lift]

end StabCode
