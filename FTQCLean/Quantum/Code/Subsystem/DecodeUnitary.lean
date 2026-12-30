/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Matrix.Order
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

/-- Families with equal Gram matrices are related by an isometry whenever
the target can contain the whole source. -/
theorem embed [DecidableEq X] [Fintype Y] [Finite J]
    (M : Matrix X J ℂ) (N : Matrix Y J ℂ)
    (hc : Fintype.card X ≤ Fintype.card Y) (hg : Mᴴ * M = Nᴴ * N) :
    ∃ U : Matrix Y X ℂ, Uᴴ * U = 1 ∧ U * M = N := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let L := basisInclusion e
  have hL : Lᴴ * L = 1 := basisInclusion_isIsometry e
  obtain ⟨V, hV, hN⟩ := transport N (L * M) rfl (by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul, hg])
  have hv : Vᴴ * V = 1 := hV.1
  refine ⟨V * L, ?_, by rw [Matrix.mul_assoc, ← hN]⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul, hL]

variable [Fintype A] [DecidableEq A] [Nonempty A] [Fintype H]

omit [Fintype A] in
/-- The factor on the gauge can be realized in every dimension at least
its rank, including when the logical dimension does not divide the ambient one. -/
theorem realize_gram [Finite J] (M : Matrix X (A × J) ℂ) (K : Matrix J J ℂ)
    (hr : K.rank ≤ Fintype.card H) (hg : Mᴴ * M = (1 : Matrix A A ℂ) ⊗ₖ K) :
    ∃ B : Matrix H J ℂ, Bᴴ * B = K := by
  classical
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

/-- If the Gram matrix factors through the identity on A, all the other
information fits in H. -/
theorem split_gram [Finite J] (M : Matrix X (A × J) ℂ) (K : Matrix J J ℂ)
    (hc : Fintype.card X = Fintype.card (A × H))
    (hg : Mᴴ * M = (1 : Matrix A A ℂ) ⊗ₖ K) :
    ∃ B : Matrix H J ℂ, Bᴴ * B = K := by
  classical
  have hb := (rank_mul_le_right Mᴴ M).trans M.rank_le_card_height
  rw [hg, rank_kronecker, rank_one, hc, Fintype.card_prod] at hb
  exact realize_gram M K (Nat.le_of_mul_le_mul_left hb Fintype.card_pos) hg

/-- Concatenate the columns of the corrupted encoders, grouping them by the
logical basis index. -/
def columns (M : T → Matrix X (A × G) ℂ) : Matrix X (A × T × G) ℂ :=
  Matrix.of fun x i ↦ M i.2.1 x (i.1, i.2.2)

/-- The Gram matrix of all error images, with the logical factor removed. -/
def blocks (K : T → T → Matrix G G ℂ) : Matrix (T × G) (T × G) ℂ :=
  Matrix.of fun i j ↦ K i.1 j.1 i.2 j.2

omit [Nonempty A] [Fintype A] in
theorem columns_gram (M : T → Matrix X (A × G) ℂ) (K : T → T → Matrix G G ℂ)
    (hg : ∀ t u, (M t)ᴴ * M u = (1 : Matrix A A ℂ) ⊗ₖ K t u) :
    (columns M)ᴴ * columns M = (1 : Matrix A A ℂ) ⊗ₖ blocks K := by
  ext ⟨a, t, g⟩ ⟨b, u, f⟩
  change ((M t)ᴴ * M u) (a, g) (b, f) = _
  rw [hg, kronecker_apply, kronecker_apply]
  rfl

omit [Nonempty A] [DecidableEq A] [Fintype X] in
theorem columns_output [Fintype T] [Fintype G] (M : T → Matrix X (A × G) ℂ) :
    columns M * (columns M)ᴴ = ∑ t, M t * (M t)ᴴ := by
  ext x y
  simp only [columns, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]

end Reliability.Decode
