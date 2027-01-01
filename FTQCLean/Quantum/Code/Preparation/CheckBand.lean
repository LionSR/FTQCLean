/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.CommutingChecks
import FTQCLean.ForMathlib.Matrix.CommutingProduct

/-!
# Coherent bands of commuting checks

A band accepts a collection of full joint sectors without learning the
sector inside the band. Each sector has a specified set of failed checks.
Positive operators commuting with all checks can be compared separately
on each accepted sector without losing a factor for the number of sectors.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QCode

variable {n κ Ω : Type*} [Fintype n] [DecidableEq n] [DecidableEq κ]
    {Q : QCode n} {P : JointTests κ n} {A : Finset Ω} {V : Ω → QCode n}
    {F : Ω → Finset κ} {y : Ω}

theorem JointTests.isStarProjection (P : JointTests κ n) (J : Finset κ) :
    IsStarProjection (P.joint J) :=
  ⟨by rw [IsIdempotentElem, P.union, union_self], P.hermitian J⟩

theorem JointTests.commute (P : JointTests κ n) (J K : Finset κ) :
    Commute (P.joint J) (P.joint K) := by
  change _ * _ = _ * _
  rw [P.union, P.union, union_comm]

/-- Coherent acceptance of a family of binary check outcomes. Empty
sectors are allowed. `F y` records the checks failing on sector `y`. -/
structure CheckBand (Q : QCode n) (P : JointTests κ n) (A : Finset Ω)
    (V : Ω → QCode n) (F : Ω → Finset κ) : Prop where
  proj : Q.projMatrix = ∑ y ∈ A, (V y).projMatrix
  sector : ∀ y ∈ A, ∀ v, v ∈ V y ↔ ∀ k, P.joint {k} *ᵥ v = if k ∈ F y then 0 else v

namespace CheckBand

theorem joint_sector (h : Q.CheckBand P A V F) (hy : y ∈ A) (J : Finset κ) :
    P.joint J * (V y).projMatrix = if Disjoint J (F y) then (V y).projMatrix else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [P.empty]
  | insert i J _ ih =>
    rw [← singleton_union, ← P.union, Matrix.mul_assoc, ih]
    by_cases hj : Disjoint J (F y)
    · rw [ite_eq_left hj]
      apply Matrix.ext_iff_mulVec.2
      intro v
      rw [← mulVec_mulVec, (h.sector y hy _).1 ((V y).projMatrix_mulVec_mem v) i]
      by_cases hi : i ∈ F y <;> simp [hj, hi]
    · simp [hj]

theorem commute_sector (h : Q.CheckBand P A V F) (hy : y ∈ A)
    {B : Matrix n n ℂ} (hB : 0 ≤ B) (hc : ∀ k, Commute B (P.joint {k})) :
    Commute B (V y).projMatrix := by
  have hm {v : n → ℂ} (hv : v ∈ V y) : B *ᵥ v ∈ V y := by
    refine (h.sector y hy _).2 fun k => ?_
    rw [mulVec_mulVec, ← (hc k).eq, ← mulVec_mulVec, (h.sector y hy _).1 hv k]
    split <;> simp
  apply Matrix.ext_iff_mulVec.2
  intro v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine eq_of_forall_star_dotProduct_eq (hm ((V y).projMatrix_mulVec_mem _))
    ((V y).projMatrix_mulVec_mem _) fun u hu => ?_
  rw [(V y).star_dotProduct_projMatrix_mulVec hu,
    Matrix.star_dotProduct_mulVec B, hB.posSemidef.isHermitian.eq,
    (V y).star_dotProduct_projMatrix_mulVec (hm hu),
    Matrix.star_dotProduct_mulVec B, hB.posSemidef.isHermitian.eq]

/-- **Sectorwise comparison.** The two operators may have an arbitrary
ratio outside the accepted band. -/
theorem compare (h : Q.CheckBand P A V F) {B C : Matrix n n ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hB : ∀ k, Commute B (P.joint {k}))
    (hC : ∀ k, Commute C (P.joint {k})) (hr : ∀ y ∈ A,
      ∃ r : ℝ, r ≤ t ∧ B * (V y).projMatrix = r • (C * (V y).projMatrix)) :
    Q.projMatrix * B * Q.projMatrix ≤ t • C := by
  have hq : Commute B Q.projMatrix := by
    rw [h.proj]
    exact Commute.sum_right _ _ _ fun _ hy => h.commute_sector hy hb hB
  have hcq : Commute C Q.projMatrix := by
    rw [h.proj]
    exact Commute.sum_right _ _ _ fun _ hy => h.commute_sector hy hc hC
  have hp (W : QCode n) : IsStarProjection W.projMatrix :=
    ⟨W.projMatrix_mul_self, W.conjTranspose_projMatrix⟩
  rw [← hq.eq, Matrix.mul_assoc, Q.projMatrix_mul_self]
  calc
    _ ≤ t • (C * Q.projMatrix) := by
      rw [h.proj, Matrix.mul_sum, Matrix.mul_sum, Finset.smul_sum]
      refine sum_le_sum fun y hy => ?_
      obtain ⟨r, hrt, he⟩ := hr y hy
      rw [he]
      exact smul_le_smul_of_nonneg_right hrt
        ((h.commute_sector hy hc hC).mul_nonneg hc (hp _).nonneg)
    _ ≤ _ := by
      apply smul_le_smul_of_nonneg_left _ ht
      rw [← sub_nonneg, ← Matrix.mul_one C, Matrix.mul_assoc, Matrix.one_mul, ← Matrix.mul_sub]
      exact ((Commute.one_right _).sub_right hcq).mul_nonneg hc (hp Q).one_sub_nonneg

end CheckBand

end QCode
