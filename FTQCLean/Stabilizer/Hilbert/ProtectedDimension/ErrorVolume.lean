/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorDimension

/-!
# The volume of the coherent error space

The trace of the error filter counts the reachable syndromes, with one
copy of the logical space per syndrome. The generating family can have
arbitrarily many redundant checks.
-/

open Matrix Finset Pauli Module

namespace StabCode.IsGeneratedBy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {C : StabCode ι}
  {G : κ → Pauli ι}

theorem finrank_errorSpace (hG : C.IsGeneratedBy G) (r : ℕ) :
    finrank ℂ (C.errorSpace r) = #(errorSyndromes G r) * 2 ^ C.numLogical := by
  apply Nat.cast_injective (R := ℂ)
  rw [← Submodule.trace_projMatrix, hG.errorSpace_eq_band,
    projMatrix_syndromeBand hG.isHermitian, trace_sum]
  calc
    _ = ∑ _s ∈ errorSyndromes G r, ((2 ^ C.numLogical : ℕ) : ℂ) := by
      refine sum_congr rfl fun s hs => ?_
      obtain ⟨P, _, rfl⟩ := mem_errorSyndromes.mp hs
      rw [Submodule.trace_projMatrix, hG.syndromeSpace_syndrome, finrank_codeSpace,
        numLogical_conj]
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.cast_mul]

/-- Covering the full Hilbert space means covering the syndrome quotient. -/
theorem errorSpace_eq_top_iff (hG : C.IsGeneratedBy G) (r : ℕ) :
    C.errorSpace r = ⊤ ↔ #(errorSyndromes G r) = 2 ^ C.rank := by
  have he : finrank ℂ ((ι → F2) → ℂ) = (2 : ℕ) ^ C.rank * 2 ^ C.numLogical := by
    rw [← pow_add, rank_add_numLogical, finrank_fintype_fun_eq_card,
      Fintype.card_fun, ZMod.card]
  constructor
  · intro ht
    have h := hG.finrank_errorSpace r
    rw [ht, finrank_top, he] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h.symm
  · intro hc
    exact Submodule.eq_top_of_finrank_eq (by rw [hG.finrank_errorSpace, he, hc])

end StabCode.IsGeneratedBy
