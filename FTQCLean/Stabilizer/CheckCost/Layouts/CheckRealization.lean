/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget
import FTQCLean.Symplectic.Reindex

/-!
# Realizing a partial spread with assigned site and row names

Relabelling the rows and sites preserves the complete incidence
matrix. This lets a construction work with its natural product
indices and then supply an ordinary numbered code and check list.
-/

open Finset Function

namespace Symp.Checks

variable {ι κ I K : Type*} {g : κ → Symp ι F2}

/-- Transport both index sets in a partial line spread. -/
theorem Separate.relabel (hs : Separate g) (e : ι ≃ I) (f : K ≃ κ) :
    Separate (fun j => reindex e (g (f j))) := by
  let P := fun j => reindex e (g (f j))
  have he (i : I) (t : Fin 3) (k : K) :
      columns P (i, t) k = columns g (e.symm i, t) (f k) := by
    fin_cases t <;> rfl
  constructor
  · rintro ⟨i, t⟩ hz
    apply hs.1 (e.symm i, t)
    funext j
    obtain ⟨k, rfl⟩ := f.surjective j
    exact (he i t k).symm.trans (congrFun hz k)
  rintro ⟨i, t⟩ ⟨j, u⟩ hh
  have hc : columns g (e.symm i, t) = columns g (e.symm j, u) := by
    funext l
    obtain ⟨k, rfl⟩ := f.surjective l
    exact (he i t k).symm.trans ((congrFun hh k).trans (he j u k))
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hs.2 hc)
  exact Prod.ext (e.symm.injective h₁) h₂

variable [Fintype ι] [Fintype I]

/-- Realize the specified rows as genuine stabilizer measurements,
with pure distance at least three. -/
theorem Separate.realize (hs : Separate g) (ho : ∀ j k, form (g j) (g k) = 0) :
    ∃ (S : StabCode ι) (M : κ → Pauli ι), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
      ¬ S.IsDegenerateFor 1 ∧ ∀ j, (M j).toSymp = g j := by
  classical
  obtain ⟨S, M, hM, hm⟩ := exists_generated ho
  have hS : S.hat = Submodule.span F2 (Set.range g) := by rw [hM.hat_eq, funext hm]
  have hp := separate_iff.mp hs
  rw [← hS] at hp
  refine ⟨S, M, hM, StabCode.distGE_iff_symp.mpr ?_, ?_, hm⟩
  · intro v hv hw
    rw [hp v hv hw]
    exact S.hat.zero_mem
  intro hd
  obtain ⟨i, hi, hit, hcount⟩ := StabCode.isDegenerateFor_iff_exists_weightCount_pos.mp hd
  obtain ⟨v, hv, rfl⟩ := StabCode.weightCount_pos_iff.mp hcount
  rw [hp v (S.hat_le_dual hv) (by omega), weight_zero] at hi
  omega

/-- Simultaneous site and row relabelling with both costs preserved. -/
theorem Separate.numbered [DecidableEq ι] [DecidableEq I] [Fintype κ] [Fintype K] (hs : Separate g)
    (ho : ∀ j k, form (g j) (g k) = 0) (e : ι ≃ I) (f : K ≃ κ) :
    ∃ (S : StabCode I) (M : K → Pauli I), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
      ¬ S.IsDegenerateFor 1 ∧ (∀ j, (M j).weight = Symp.weight (g (f j))) ∧
      ∀ i, #(univ.filter fun j => i ∈ (M j).support) =
        #(univ.filter fun j => e.symm i ∈ support (g j)) := by
  obtain ⟨S, M, hM, hd, hp, hm⟩ := (hs.relabel e f).realize
    (fun j k => (form_reindex e _ _).trans (ho (f j) (f k)))
  refine ⟨S, M, hM, hd, hp, fun j => ?_, fun i => ?_⟩
  · rw [GenPauli.weight_def, hm, weight_reindex]
  exact card_equiv f fun j => by simp only [mem_filter, mem_univ, GenPauli.support_def, hm,
    mem_support, reindex_apply_inl, reindex_apply_inr]

end Symp.Checks
