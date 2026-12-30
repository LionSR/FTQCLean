/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.SubsystemRecovery
import QICLean.Channel.Schmidt.Rank
import QICLean.Algebra.Unitary.MatrixGramUnitary
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Algebra.Matrix.MatrixRankBaseChange

/-!
# Unitary recovery for operator quantum error correction

In a physical space of dimension |A| |H| the Gram condition for correcting a
family of errors gives a single unitary mapping all error images into A ⊗ H.
If one of the errors is the identity, the unitary may be arranged to undo the
encoding on that branch with a prescribed embedding of the input gauge into H.
Here we prove the Gram matrix results used for this construction in `UnitaryRecovery`.
-/

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

namespace Reliability.Decode

variable {X Y A G H T J : Type} [Fintype X]

/-- A rank bound suffices to realize a Gram matrix in a prescribed dimension. -/
theorem squeeze [Fintype H] [Finite J] (M : Matrix X J ℂ)
    (hr : M.rank ≤ Fintype.card H) :
    ∃ B : Matrix H J ℂ, Bᴴ * B = Mᴴ * M := by
  classical
  obtain ⟨P, Q, hPQ⟩ := M.exists_mul_eq_of_rank_le hr
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.posSemidef_conjTranspose_mul_self P).nonneg
  let e := (Fintype.equivFin H).symm.toEmbedding
  let L := basisInclusion e
  have he : Lᴴ * L = 1 := basisInclusion_isIsometry e
  have hR' : Rᴴ * R = Pᴴ * P := hR.symm
  refine ⟨L * R * Q, ?_⟩
  rw [← hPQ, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul]
  calc
    _ = Qᴴ * (Rᴴ * (Lᴴ * L) * R) * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.mul_one, hR']; simp only [Matrix.mul_assoc]

/-- Two families of vectors in equally large spaces with identical Gram
matrices differ by a unitary between those spaces. -/
theorem transport [DecidableEq X] [Fintype Y] [DecidableEq Y] [Finite J]
    (M : Matrix X J ℂ) (N : Matrix Y J ℂ)
    (hc : Fintype.card X = Fintype.card Y) (hg : Mᴴ * M = Nᴴ * N) :
    ∃ U : Matrix X Y ℂ, U.IsUnitaryBetween ∧ M = U * N := by
  let L := basisInclusion (Fintype.equivOfCardEq hc.symm).toEmbedding
  have hL : L.IsUnitaryBetween :=
    IsIsometry.isUnitaryBetween_of_card_eq _ (basisInclusion_isIsometry _) hc
  have hL' : Lᴴ * L = 1 := hL.1
  obtain ⟨V, hV⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq M (L * N) (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL', Matrix.one_mul, hg])
  have hv : (V : Matrix X X ℂ).IsIsometry := V.property.1
  refine ⟨V.val * L, IsUnitaryBetween.mul _ _
    (hv.isUnitaryBetween_of_card_eq _ rfl) hL, ?_⟩
  rw [Matrix.mul_assoc, hV]

variable [Fintype A] [DecidableEq A] [Nonempty A] [Fintype H]

/-- If the Gram matrix factors through the identity on A, all the other
information fits in H. -/
theorem split_gram [Finite J] (M : Matrix X (A × J) ℂ) (K : Matrix J J ℂ)
    (hc : Fintype.card X = Fintype.card (A × H))
    (hg : Mᴴ * M = (1 : Matrix A A ℂ) ⊗ₖ K) :
    ∃ B : Matrix H J ℂ, Bᴴ * B = K := by
  classical
  have hr : K.rank ≤ Fintype.card H := by
    have hb := (rank_mul_le_right Mᴴ M).trans M.rank_le_card_height
    rw [hg, rank_kronecker, rank_one, hc, Fintype.card_prod] at hb
    exact Nat.le_of_mul_le_mul_left hb Fintype.card_pos
  let a := Classical.arbitrary A
  let N := M.submatrix id (fun j ↦ (a, j))
  have hN : Nᴴ * N = K := by
    ext i j
    change (Mᴴ * M) (a, i) (a, j) = _
    rw [hg, kronecker_apply, Matrix.one_apply_eq, one_mul]
  have hr' : N.rank ≤ Fintype.card H := by
    rw [← rank_conjTranspose_mul_self, hN]
    exact hr
  obtain ⟨B, hB⟩ := squeeze N hr'
  exact ⟨B, hB.trans hN⟩

end Reliability.Decode
