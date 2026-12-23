/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Support
import FTQCLean.FT.AharonovBenOr.Network.Channel.Paired

/-!
# Linear combinations of simultaneous column paths
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

def parallelMap : Act Q B A →ₗ[ℂ] Act Q F C →ₗ[ℂ] Act Q (side B F) (side A C) :=
  LinearMap.mk₂ ℂ beside
    (by intros; ext; simp [beside, add_mul])
    (by intros; ext; simp [beside, mul_assoc])
    (by intros; ext; simp [beside, mul_add])
    (by intros; ext; simp [beside, mul_left_comm])

def bunch (U : S → Space Q B A) : Space Q (grid B S) (grid A S) :=
  Submodule.span ℂ {M | ∃ L, (∀ i, L i ∈ U i) ∧ M = weave L}

theorem bunch_one (U : one → Space Q B A) :
    route (loneColumn B) (loneColumn A) (U ()) ≤ bunch U := by
  rintro _ ⟨M, hm, rfl⟩
  exact Submodule.subset_span ⟨fun _ => M, fun _ => hm, (weave_lone M).symm⟩

theorem bunch_pair (U : side S T → Space Q B A) :
    route (across B S T) (across A S T)
      (parallel (bunch (S := S) (U ∘ Sum.inl)) (bunch (S := T) (U ∘ Sum.inr))) ≤
        bunch U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine paired_of_span (f := parallelMap) ?_ hm hn
  rintro _ ⟨L, hl, rfl⟩ _ ⟨R, hr, rfl⟩
  refine Submodule.subset_span ⟨Sum.elim L R, ?_, (weave_side L R).symm⟩
  rintro (i | j)
  · exact hl i
  exact hr j

theorem bunch_order (e : T ≃ S) (U : T → Space Q B A) :
    route (orderColumns B e) (orderColumns A e)
      (bunch (S := S) (U ∘ e.symm)) ≤ bunch U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨L, hl, rfl⟩
  refine Submodule.subset_span ⟨fun i => L (e i), ?_, (weave_order e L).symm⟩
  intro i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl (e i)

theorem bunch_entry {U : S → Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : M ∈ bunch U) {c : Wire (grid B S) Q} {b : Wire (grid A S) Q} (h : M c b ≠ 0)
    (i : S) : ∃ N ∈ U i, N (fun j => c (j, i)) (fun j => b (j, i)) ≠ 0 := by
  obtain ⟨_, ⟨L, hl, rfl⟩, he⟩ := entry_span hm h
  rw [weave_entry] at he
  exact ⟨L i, hl i, (Finset.prod_ne_zero_iff.mp he) i (mem_univ _)⟩

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
