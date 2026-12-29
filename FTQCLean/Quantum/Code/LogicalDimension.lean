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

/-- Logical actions can send any nonzero codeword to any codeword.
The rank-one extension vanishes on the orthogonal complement. -/
theorem exists_action (Q : QCode n) {v w : n → ℂ} (hv : v ∈ Q) (hn : v ≠ 0) (hw : w ∈ Q) :
    ∃ B : Matrix n n ℂ, Commute B Q.projMatrix ∧ B *ᵥ v = w := by
  let A := vecMulVec w (star v)
  have ha : Commute A Q.projMatrix := by
    change vecMulVec w (star v) * Q.projMatrix = Q.projMatrix * vecMulVec w (star v)
    have hstar : star v ᵥ* Q.projMatrix = star v := by
      simpa only [star_mulVec, Submodule.conjTranspose_projMatrix] using
        congrArg star (Q.projMatrix_mulVec_of_mem hv)
    rw [vecMulVec_mul, mul_vecMulVec, Q.projMatrix_mulVec_of_mem hw, hstar]
  have hc : star v ⬝ᵥ v ≠ 0 := mt star_dotProduct_self_eq_zero.1 hn
  refine ⟨(star v ⬝ᵥ v)⁻¹ • A, ha.smul_left _, ?_⟩
  have he : A *ᵥ v = (star v ⬝ᵥ v) • w := by
    rw [show A = vecMulVec w (star v) from rfl, vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [smul_mulVec, he, inv_smul_smul₀ hc]

/-- A code protects its full dimension under its own logical actions. -/
theorem logicalDimensionGE_self (Q : QCode n) :
    Q.LogicalDimensionGE {B | Commute B Q.projMatrix} (finrank ℂ Q) := by
  refine ⟨fun _ h => h, ?_⟩
  intro V hne hv hi
  obtain ⟨v, hv', hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  apply Submodule.finrank_mono
  intro w hw
  obtain ⟨B, hb, he⟩ := Q.exists_action (hne hv') hn hw
  exact he ▸ hi B hb v hv'

/-- Every nonzero eigenspace of an observable supported on the code and
commuting with the logical actions still carries the logical dimension.
Its orthogonal projection also commutes with the actions. -/
theorem LogicalDimensionGE.exists_eigenspace (h : Q.LogicalDimensionGE L K)
    {H : Matrix n n ℂ} (hh : H.IsHermitian) (hr : ∀ v, H *ᵥ v ∈ Q)
    (hc : ∀ B ∈ L, Commute B H) (i : n) (hi : hh.eigenvalues i ≠ 0) :
    ∃ V : QCode n, V ≤ Q ∧ V ≠ ⊥ ∧ K ≤ finrank ℂ V ∧
      (∀ v ∈ V, H *ᵥ v = (hh.eigenvalues i : ℂ) • v) ∧ ∀ B ∈ L, Commute B V.projMatrix := by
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
    apply (Q.smul_mem_iff (show c ≠ 0 from Complex.ofReal_ne_zero.2 hi)).1
    rw [← (he v).1 hV]
    exact hr _
  have stable (B : Matrix n n ℂ) (hb : Commute B H) (v : n → ℂ) (hv' : v ∈ V) :
      B *ᵥ v ∈ V := by
    rw [he, mulVec_mulVec, ← hb.eq, ← mulVec_mulVec, (he v).1 hv', mulVec_smul]
  have hp (B : Matrix n n ℂ) (hb : Commute B H) :
      V.projMatrix * B * V.projMatrix = B * V.projMatrix := by
    apply Matrix.ext_iff_mulVec.2
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact V.projMatrix_mulVec_of_mem (stable B hb _ (V.projMatrix_mulVec_mem _))
  refine ⟨V, hq, hv, h.dim V hq hv (fun B hb => stable B (hc B hb)), fun v => (he v).1, ?_⟩
  intro B hb
  have hb' : Commute Bᴴ H := by
    have ht := congrArg Matrix.conjTranspose (hc B hb).eq
    rw [conjTranspose_mul, conjTranspose_mul, hh.eq] at ht
    exact ht.symm
  have ht := congrArg Matrix.conjTranspose (hp Bᴴ hb')
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Submodule.conjTranspose_projMatrix,
    ← Matrix.mul_assoc] at ht
  exact (hp B (hc B hb)).symm.trans ht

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
  have hmul (v : n → ℂ) : H *ᵥ v ∈ Q := by
    unfold H
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact Q.projMatrix_mulVec_mem _
  obtain ⟨V, hq, _, hd, he, _⟩ := h.exists_eigenspace hh hmul hc i hneg.ne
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
    rw [he _ v.property, dotProduct_smul, smul_eq_mul, Complex.mul_re, hnrm] at hpos
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hpos
    exact (mul_neg_of_neg_of_pos hneg (by positivity)).not_ge hpos
  exact (hr.not_ge (hd.trans hi))

end QCode
