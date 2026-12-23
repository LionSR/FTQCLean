/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The matrix determinant lemma without invertibility

Mathlib's `Matrix.det_add_replicateCol_mul_replicateRow` needs `IsUnit A.det`. Its TODO asks
for the general identity

  `det (A + u vᵀ) = det A + vᵀ adj(A) u`,

which holds over every commutative ring. We prove it by a universal argument. Set
`g = X • 1 + A` over `R[X]`. Then `det g` is monic, hence regular, so `R[X]` embeds into the
localization `R[X][(det g)⁻¹]`. There `det g` is a unit and the invertible case applies.
Evaluating at `X = 0` gives the identity for `A`.

* `MatrixDetLemma.defect_eq_zero_of_isUnit` : the invertible case, in adjugate form.
* `MatrixDetLemma.det_add_vecMulVec` : **the matrix determinant lemma** in general.
* `MatrixDetLemma.det_one_add_vecMulVec` : `det (1 + u vᵀ) = 1 + vᵀ u`.
* `MatrixDetLemma.det_add_vecMulVec_single` : updating along `eⱼ`.

## References

* D. A. Harville, *Matrix Algebra From a Statistician's Perspective*, Springer (1997), §18.1.
-/

open Matrix Polynomial

namespace MatrixDetLemma

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The defect in the matrix determinant lemma. -/
def defect (A : Matrix n n R) (u v : n → R) : R :=
  (A + vecMulVec u v).det - A.det - v ⬝ᵥ (adjugate A *ᵥ u)

theorem map_defect {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix n n R) (u v : n → R) :
    f (defect A u v) = defect (f.mapMatrix A) (f ∘ u) (f ∘ v) := by
  have h : f.mapMatrix (A + vecMulVec u v) = f.mapMatrix A + vecMulVec (f ∘ u) (f ∘ v) := by
    ext i j
    simp [vecMulVec_apply]
  have h2 : (f ∘ (A.adjugate *ᵥ u)) = (f.mapMatrix A).adjugate *ᵥ (f ∘ u) := by
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, ← RingHom.map_adjugate]
    rfl
  simp only [defect, map_sub, RingHom.map_det, h, RingHom.map_dotProduct, h2]

theorem defect_eq_zero_of_isUnit {A : Matrix n n R} (hA : IsUnit A.det) (u v : n → R) :
    defect A u v = 0 := by
  have h := det_add_replicateCol_mul_replicateRow (ι := Unit) hA u v
  rw [← vecMulVec_eq] at h
  have hM : (replicateRow Unit v * A⁻¹ * replicateCol Unit u) () () =
      Ring.inverse A.det * (v ⬝ᵥ (adjugate A *ᵥ u)) := by
    simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, inv_def,
      Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [defect, h, Matrix.det_unique (1 + replicateRow Unit v * A⁻¹ * replicateCol Unit u),
    Matrix.add_apply, hM, one_apply_eq]
  have hr : A.det * Ring.inverse A.det = 1 := Ring.mul_inverse_cancel _ hA
  linear_combination (v ⬝ᵥ (adjugate A *ᵥ u)) * hr

/-- **The matrix determinant lemma** over any commutative ring:
`det (A + u vᵀ) = det A + vᵀ adj(A) u`. -/
theorem det_add_vecMulVec (A : Matrix n n R) (u v : n → R) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (adjugate A *ᵥ u) := by
  let g : Matrix n n R[X] := A.map C + (X : R[X]) • (1 : Matrix n n R[X])
  have hreg : IsRegular g.det := by
    refine Polynomial.Monic.isRegular ?_
    simp only [g, Polynomial.Monic.def, ← Polynomial.leadingCoeff_det_X_one_add_C A, add_comm]
  let L := Localization.Away g.det
  have hinj : Function.Injective (algebraMap R[X] L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr hreg.mem_nonZeroDivisors)
  have hunit : IsUnit ((algebraMap R[X] L).mapMatrix g).det := by
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit _
  have h0 : defect g (C ∘ u) (C ∘ v) = 0 :=
    hinj (by rw [map_defect, map_zero]; exact defect_eq_zero_of_isUnit hunit _ _)
  have h1 := congrArg (evalRingHom 0) h0
  rw [map_defect, map_zero] at h1
  have hg : (evalRingHom 0).mapMatrix g = A := by
    ext i j
    simp [g]
  have hu : (evalRingHom (0 : R)) ∘ (C ∘ u) = u := by funext i; simp
  have hv : (evalRingHom (0 : R)) ∘ (C ∘ v) = v := by funext i; simp
  rw [hg, hu, hv, defect] at h1
  linear_combination h1

/-- The column form `det (A + u vᵀ)` with `replicateCol`/`replicateRow`. -/
theorem det_add_replicateCol_mul_replicateRow' {ι : Type*} [Unique ι] (A : Matrix n n R)
    (u v : n → R) :
    (A + replicateCol ι u * replicateRow ι v).det = A.det + v ⬝ᵥ (adjugate A *ᵥ u) := by
  rw [← vecMulVec_eq, det_add_vecMulVec]

/-- Rank-one updates of the identity: `det (1 + u vᵀ) = 1 + v ⬝ u`. -/
theorem det_one_add_vecMulVec (u v : n → R) : (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [det_add_vecMulVec, det_one, adjugate_one, one_mulVec]

/-- Determinant of a matrix with one column replaced, expanded through the adjugate:
the cofactor expansion `det (A + u eⱼᵀ) = det A + (adj A *ᵥ u) j`. -/
theorem det_add_vecMulVec_single (A : Matrix n n R) (u : n → R) (j : n) :
    (A + vecMulVec u (Pi.single j 1)).det = A.det + (adjugate A *ᵥ u) j := by
  rw [det_add_vecMulVec, single_dotProduct, one_mul]

end MatrixDetLemma
