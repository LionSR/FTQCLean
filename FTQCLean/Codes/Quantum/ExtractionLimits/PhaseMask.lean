/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.PairDynamics
import FTQCLean.Classical.Visibility

/-!
# Loss of Pauli labels under a mask of complete dephasings

Choose an information set of the X projection before dephasing.
Each hit in this set costs at least one dimension. The number of
surviving noncommuting pairs is at most the number of unhit sites
in this same set. No choice can depend on the random mask.
-/

open Module Finset

namespace Symp

variable {A : Type} [Fintype A]

local notation "Space" => Submodule F2 (Symp A F2)

/-- Labels commuting with the Z measurements selected by `j`. -/
def dephase (j : A → F2) (V : Space) : Space where
  carrier := {v | v ∈ V ∧ ∀ i, j i ≠ 0 → x v i = 0}
  add_mem' ha hb := ⟨V.add_mem ha.1 hb.1, fun i hi => by
    rw [map_add, Pi.add_apply, ha.2 i hi, hb.2 i hi, zero_add]⟩
  zero_mem' := ⟨V.zero_mem, fun i _ => by simp⟩
  smul_mem' a _ hv := ⟨V.smul_mem a hv.1, fun i hi => by
    rw [map_smul, Pi.smul_apply, hv.2 i hi, smul_zero]⟩

omit [Fintype A] in
theorem dephase_le (j : A → F2) (V : Space) : dephase j V ≤ V := fun _ h => h.1

private theorem pairs_le_x (V : Space) : pairCount V ≤ finrank F2 (V.map x) := by
  refine (pairCount_le_rank V x (isIsotropic_iff.mpr ?_)).trans_eq ?_
  case refine_2 => rw [LinearMap.range_comp, Submodule.range_subtype]
  intro v hv w hw
  rw [form_apply, LinearMap.mem_ker.mp hv, LinearMap.mem_ker.mp hw,
    zero_dotProduct, dotProduct_zero, sub_zero]

open scoped Classical in
private theorem restrict_rank (V : Space) (s : Set A)
    (hi : Function.Injective (fun v : V.map x => (fun i : s => v.val i)))
    (j : A → F2) :
    finrank F2 ((dephase j V).map x) ≤ Fintype.card {i : s // j i = 0} := by
  let W := (dephase j V).map x
  let L : W →ₗ[F2] ({i : s // j i = 0} → F2) :=
    LinearMap.pi fun i => (LinearMap.proj i.val.val).comp W.subtype
  have hL : Function.Injective L := by
    rintro ⟨_, v, hv, rfl⟩ ⟨_, w, hw, rfl⟩ he
    apply Subtype.ext
    refine congrArg (fun z : V.map x => z.val) (hi (a₁ := ⟨x v, v, hv.1, rfl⟩)
      (a₂ := ⟨x w, w, hw.1, rfl⟩) ?_)
    funext i
    by_cases hm : j i = 0
    · exact congrFun he ⟨i, hm⟩
    exact (hv.2 i hm).trans (hw.2 i hm).symm
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hL

open scoped Classical in
/-- A single information set works for every subsequent mask. -/
theorem dephase_information (V : Space) :
    ∃ S : Finset A, ∀ j : A → F2,
      finrank F2 (dephase j V) + (S.filter fun i => ¬j i = 0).card ≤ finrank F2 V ∧
      pairCount (dephase j V) ≤ (S.filter fun i => j i = 0).card := by
  classical
  obtain ⟨s, hc, hi⟩ := LinearCode.information_set (V.map x)
  refine ⟨s.toFinset, fun j => ?_⟩
  have hs : Fintype.card {i : s // j i = 0} = (s.toFinset.filter fun i => j i = 0).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact ⟨fun i => ⟨i.val, by simp [i.property]⟩,
      fun i => ⟨⟨i.val, by simpa using (mem_filter.mp i.property).1⟩,
        (mem_filter.mp i.property).2⟩, fun _ => rfl, fun _ => rfl⟩
  have hr := (restrict_rank _ _ hi j).trans_eq hs
  refine ⟨?_, (pairs_le_x _).trans hr⟩
  have ht := card_filter_add_card_filter_not (s := s.toFinset) (fun i => j i = 0)
  rw [Set.toFinset_card] at ht
  have h₁ := V.finrank_map_add_finrank_inf_ker x
  have h₂ := (dephase j V).finrank_map_add_finrank_inf_ker x
  have h₃ := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker x) (dephase_le j V))
  omega

end Symp
