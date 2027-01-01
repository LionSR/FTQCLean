/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameScore
import FTQCLean.Quantum.Channel.Phase.Law

/-!
# Dephasing during syndrome extraction

The only quantum system connecting two parts of the protocol consists of
the atoms at the cut. A classical transcript may bypass it for free. For
each path, the prefix and suffix matrices are independent of the unknown
phase word, though the probability of the path may depend on it.
-/

open Matrix Finset Pauli
open scoped Matrix.Norms.Frobenius

variable {A ι B I : Type} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
  {C : StabCode ι} {M : B → Pauli ι}

local notation "D" => ι → F2
local notation "H" => A → F2

/-- A phase kick through an arbitrary pair of path operators is a character sum
of rank-one maps, even if the maps change the number of qubits. -/
theorem Pauli.mul_ofZ_mul_phaseSum {R : Type}
    (P : Matrix R H ℂ) (Q : Matrix H R ℂ) (x : H) :
    P * toMatrix (ofZ x) * Q = phaseSum (fun y => vecMulVec (P.col y) (Q.row y)) x := by
  ext i j
  rw [Matrix.mul_apply, phaseSum, Matrix.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  simp [toMatrix_apply, vecMulVec_apply, Matrix.col, Matrix.row, mul_assoc, mul_left_comm, mul_comm]

/-- Every nonempty syndrome sector has the full logical dimension. An
inconsistent report contributes zero to the test. -/
theorem StabCode.IsGeneratedBy.frameLine_le_rank (hM : C.IsGeneratedBy M) (s : B → F2)
    (F : Pauli ι) (X : Matrix D D ℂ) :
    (2 : ℝ) ^ C.numLogical * lineWeight (frameLine M s F) X ≤ X.rank * ‖X‖ ^ 2 := by
  by_cases hs : s ∈ Set.range (syndrome M)
  · obtain ⟨E, rfl⟩ := hs
    have ht := lineWeight_partial_isometry (syndromeSpace M (syndrome M E))
      (toMatrix_mem_unitaryGroup F) X
    rw [hM.syndromeSpace_syndrome E, StabCode.finrank_codeSpace, StabCode.numLogical_conj,
      Nat.cast_pow, Nat.cast_ofNat, ← hM.syndromeSpace_syndrome E] at ht
    exact ht
  have hz : lineWeight (frameLine M s F) X = 0 := by
    simp [frameLine, hM.syndromeSpace_eq_bot hs, Submodule.projMatrix_bot, lineWeight]
  rw [hz, mul_zero]
  positivity

namespace KrausFamily

/-- Conditional score for each inserted phase word. This includes every
trace-preserving encoder, adaptive recovery and classical side channel
whose branch operators factor through these `A` atoms at the cut. -/
theorem phase_cut [Fintype I] (hM : C.IsGeneratedBy M) (K : H → I → Matrix D D ℂ)
    (htp : ∀ x, (⟨I, K x⟩ : KrausFamily D D).IsTP)
    (hcut : ∀ i, ∃ (P : Matrix D H ℂ) (Q : Matrix H D ℂ),
      ∀ x, K x i = P * toMatrix (ofZ x) * Q)
    (s : I → B → F2) (F : I → Pauli ι) :
    HasTestBudget (2 ^ C.numLogical) (2 ^ Fintype.card A)
      (fun x => (⟨I, K x⟩ : KrausFamily D D).frameScore M s F) := by
  simp only [frameScore_eq]
  rw [← one_mul ((2 : ℝ) ^ Fintype.card A)]
  refine phase_test K _ htp (fun i => hM.frameLine_le_rank (s i) (F i)) ?_
  intro i
  obtain ⟨P, Q, h⟩ := hcut i
  refine ⟨fun y => vecMulVec (P.col y) (Q.row y), fun y => ?_, fun x => ?_⟩
  · exact_mod_cast rank_vecMulVec_le (P.col y) (Q.row y)
  · rw [h, mul_ofZ_mul_phaseSum]

end KrausFamily
