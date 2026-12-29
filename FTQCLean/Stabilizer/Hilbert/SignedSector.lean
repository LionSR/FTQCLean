/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Stabilizers of nonempty joint eigenspaces

Arbitrary sign changes preserve the underlying binary stabilizer space
whenever the signed checks have a common eigenvector of eigenvalue one.
-/

open Matrix Pauli

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {S : StabCode ι} {G : κ → Pauli ι}

/-- Signing each check by its outcome turns the given joint eigenspace
into a common fixed space. This also holds for an impossible syndrome. -/
theorem _root_.Pauli.fixedSpace_signed (G : κ → Pauli ι) (z : κ → F2) :
    fixedSpace (Set.range fun j => signed (z j) (G j)) = syndromeSpace G z := by
  ext v
  rw [mem_fixedSpace, Set.forall_mem_range, mem_syndromeSpace]
  refine forall_congr' fun j => ?_
  rw [toMatrix_signed, Matrix.smul_mulVec]
  constructor
  · intro hv
    nth_rw 2 [← hv]
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  · intro hv
    rw [hv, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- A nonempty syndrome sector of a possibly redundant generating family
is itself a stabilizer code with precisely the same symplectic data. -/
theorem IsGeneratedBy.exists_sector_code
    (hG : S.IsGeneratedBy G) (z : κ → F2) (hn : syndromeSpace G z ≠ ⊥) :
    ∃ T : StabCode ι, T.IsGeneratedBy (fun j => signed (z j) (G j)) ∧
      T.codeSpace = syndromeSpace G z ∧ T.hat = S.hat := by
  let B (j : κ) := signed (z j) (G j)
  have he : fixedSpace (Set.range B) = syndromeSpace G z := fixedSpace_signed G z
  have hneg : (-1 : Pauli ι) ∉ Subgroup.closure (Set.range B) := by
    intro h
    apply hn
    rw [← he, ← fixedSpace_closure]
    exact fixedSpace_eq_bot_of_neg_one_mem h
  have ht := StabCode.ofChecks_isGeneratedBy B hneg
  exact ⟨_, ht, ht.codeSpace_eq.trans he, by rw [ht.hat_eq, hG.hat_eq]; rfl⟩

end StabCode
