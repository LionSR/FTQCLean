/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.BoundedChecks
import FTQCLean.Stabilizer.StabInterleavedConcatenation
import FTQCLean.Circuit.Loss

/-!
# Repeated use of one code under common erasures

The number of copies costs nothing in the check bounds or distance.
A single correctable set of rows covers the entire array of columns.
-/

open Finset Pauli.Interleave

namespace StabCode

variable {ι κ : Type} [Fintype ι] [Fintype κ] {S : StabCode ι}

theorem CorrectsErasure.copies {B : Finset ι} {E : Finset (ι × κ)}
    (hS : S.CorrectsErasure B) (hE : ∀ i j, (i, j) ∈ E → i ∈ B) :
    (S.copies κ).CorrectsErasure E := by
  classical
  rw [correctsErasure_iff]
  intro P hP he
  refine (toSymp_mem_hat_copies_iff S κ).mpr fun k =>
    correctsErasure_iff.mp hS _ ((mem_normalizer_copies_iff S κ).mp hP k) ?_
  exact fun i hi => hE i k (he (show (i, k) ∈ P.support by
    simpa only [GenPauli.mem_support, colSlice_x, colSlice_z] using hi))

theorem DistGE.copies (κ : Type) [Fintype κ] {d : ℕ} (h : S.DistGE d) :
    (S.copies κ).DistGE d := by
  classical
  intro P hP he
  refine (toSymp_mem_hat_copies_iff S κ).mpr fun k =>
    h _ ((mem_normalizer_copies_iff S κ).mp hP k) (lt_of_le_of_lt ?_ he)
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  refine card_le_card_of_injOn (fun i => (i, k)) (fun i hi => ?_)
    (fun _ _ _ _ h => congrArg Prod.fst h)
  simpa only [mem_coe, GenPauli.mem_support, colSlice_x, colSlice_z] using hi

variable [DecidableEq κ]

private theorem support_embedCol (k : κ) (P : Pauli ι) :
    (embedCol k P).support = P.support ×ˢ {k} := by
  ext ⟨i, j⟩
  by_cases h : j = k <;> simp [GenPauli.mem_support, h, eq_comm]

variable [DecidableEq ι]

theorem HasBoundedChecks.copies (κ : Type) [Fintype κ] [DecidableEq κ] {w l : ℕ}
    (h : S.HasBoundedChecks w l) : (S.copies κ).HasBoundedChecks w l := by
  obtain ⟨α, _, g, hg, hw, hl⟩ := h
  refine ⟨κ × α, inferInstance, fun p => embedCol p.1 (g p.2), ?_, ?_, ?_⟩
  · refine isGeneratedBy_of_normalizer (fun p => embedCol_mem_copies S κ p.1 (hg.mem p.2)) ?_
    exact fun P hP => (mem_normalizer_copies_iff S κ).mpr fun k =>
      hg.normalizer_iff.mpr fun j => (commute_embedCol_iff k (g j) P).mp (hP (k, j))
  · rintro ⟨k, j⟩
    simpa [GenPauli.weight_eq_card_support, support_embedCol] using hw j
  rintro ⟨i, k⟩
  refine le_trans ?_ (hl i)
  unfold checkDegree
  rw [← one_mul (#{j | i ∈ (g j).support}), ← card_singleton k, ← card_product]
  refine card_le_card ?_
  rintro ⟨j, a⟩ h
  simpa [support_embedCol, eq_comm, and_comm] using h

end StabCode
