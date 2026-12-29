/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Conditions
import QICLean.Algebra.Matrix.MatrixAux
import Mathlib.Analysis.Matrix.PosDef

/-!
# Logical dimension and low-rank exceptions

On a code tensored with an unconstrained workspace, the full dimension
depends on the workspace. A more useful quantity is the minimum dimension
of a nonzero subspace invariant under all logical actions on the code.

Suppose an observable compressed to the code commutes with those actions.
If the observable is nonnegative off an exceptional subspace of smaller
dimension, its compression is nonnegative everywhere. Indeed, a negative
eigenspace of the compression would be invariant, yet would inject into
the exceptional subspace.
-/

open Matrix Module
open scoped ComplexOrder

namespace QCode

variable {n m : Type*} [Fintype n] [DecidableEq n] {Q : QCode n}
    {L : Set (Matrix n n ℂ)} {K : ℕ}

/-- A family of logical actions preserves the code and its orthogonal
complement. Every nonzero invariant subspace in the code has dimension
at least `K`. The actions can act trivially on an arbitrary workspace. -/
structure LogicalDimensionGE (Q : QCode n) (L : Set (Matrix n n ℂ)) (K : ℕ) : Prop where
  commute : ∀ B ∈ L, Commute B Q.projMatrix
  dim : ∀ V : QCode n, V ≤ Q → V ≠ ⊥ →
    (∀ B ∈ L, ∀ x ∈ V, B *ᵥ x ∈ V) → K ≤ finrank ℂ V

/-- **Logical degeneracy excludes low-rank negative exceptions.** The
exceptional directions are specified by the kernel of a short matrix
of linear tests. No choice of logical or workspace basis is needed. -/
theorem LogicalDimensionGE.posSemidef_compress (h : Q.LogicalDimensionGE L K)
    {A : Matrix n n ℂ} (ha : A.IsHermitian)
    (hc : ∀ B ∈ L, Commute B (Q.projMatrix * A * Q.projMatrix))
    (T : Matrix m n ℂ) (hr : T.rank < K)
    (ht : ∀ v, T *ᵥ v = 0 → 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    (Q.projMatrix * A * Q.projMatrix).PosSemidef := by
  let H := Q.projMatrix * A * Q.projMatrix
  have hh : H.IsHermitian := by
    rw [IsHermitian]
    simp only [H, conjTranspose_mul, Submodule.conjTranspose_projMatrix, ha.eq, Matrix.mul_assoc]
  apply hh.posSemidef_iff_eigenvalues_nonneg.2
  intro i
  by_contra! hneg
  let c : ℂ := hh.eigenvalues i
  let V : QCode n := Module.End.eigenspace H.mulVecLin c
  have he (v : n → ℂ) : v ∈ V ↔ H *ᵥ v = c • v := Module.End.mem_eigenspace_iff
  have hv : V ≠ ⊥ := by
    let v := (hh.eigenvectorBasis i).ofLp
    have hv' : v ∈ V := by
      rw [he]
      unfold v c
      rw [hh.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    intro hz
    rw [hz, Submodule.mem_bot] at hv'
    exact hh.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun hv' j)
  have hq : V ≤ Q := by
    intro v hV
    have hne : c ≠ 0 := Complex.ofReal_ne_zero.2 hneg.ne
    apply (Q.smul_mem_iff hne).1
    rw [← (he v).1 hV]
    unfold H
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact Q.projMatrix_mulVec_mem _
  have hd : K ≤ finrank ℂ V := by
    refine h.dim V hq hv fun B hB v hV => (he _).2 ?_
    rw [mulVec_mulVec, ← (hc B hB).eq, ← mulVec_mulVec, (he v).1 hV, mulVec_smul]
  have hi : finrank ℂ V ≤ T.rank := by
    let f := T.mulVecLin.rangeRestrict.comp V.subtype
    rw [← finrank_range_mulVecLin]
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.2 fun v hker => ?_
    rw [Submodule.mem_bot]
    by_contra hn
    have hz : T *ᵥ v.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hker)
    have hpos : 0 ≤ (star v.val ⬝ᵥ (H *ᵥ v.val)).re := by
      rw [show H = Q.projMatrix * A * Q.projMatrix from rfl,
        star_dotProduct_projMatrix_mul_mul_mulVec, Q.projMatrix_mulVec_of_mem (hq v.property)]
      exact ht _ hz
    have hv' : WithLp.toLp 2 v.val ≠ 0 := by
      intro hz'
      exact hn (Subtype.ext (congrArg WithLp.ofLp hz'))
    have hnrm : (star v.val ⬝ᵥ v.val).re = ‖WithLp.toLp 2 v.val‖ ^ 2 :=
      re_star_dotProduct_self_eq_norm_sq _
    rw [(he _).1 v.property, dotProduct_smul, smul_eq_mul, Complex.mul_re, hnrm] at hpos
    simp only [c, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos
    exact (mul_neg_of_neg_of_pos hneg (by positivity)).not_ge hpos
  exact (hr.not_ge (hd.trans hi))

end QCode
