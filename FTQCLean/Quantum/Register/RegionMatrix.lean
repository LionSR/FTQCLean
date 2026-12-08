/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Sites.RegionMatrix

/-!
# Placement and regional matrices: lemmas not yet in QICLean

A register is a system of sites in the sense of QICLean's sites layer: a finite type of sites
`V` with a basis type `X v` at each site. Its configurations are `ManyBody.Config X`, the cut of
a configuration along a region `D` is `ManyBody.cutEquiv X D`, the operator `K ⊗ 1` of a matrix
`K` on `D` is `ManyBody.place D K`, and the partial trace onto `D` is
`ManyBody.regionMatrix A D`. This file holds the generic lemmas about them that QICLean does not
have yet; they are to move upstream to QICLean (`QICLean/ManyBody/Sites/RegionMatrix.lean`).

Source: Gottesman, Sections 1.3 and 2.4.2 (registers, p. 32), proof of Proposition 2.12 (p. 41).

## Main statements

* `ManyBody.sum_cutEquiv`: a sum over configurations, split along a cut.
* `ManyBody.trace_place_mul`: `Tr ((K ⊗ 1) A) = Tr (K Tr_{Dᶜ} A)`.
* `ManyBody.regionMatrix_add`, `ManyBody.regionMatrix_smul`,
  `ManyBody.regionMatrix_conjTranspose`, `ManyBody.regionMatrix_place`.
-/

open Matrix
open scoped Kronecker

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]

/-- Summing a function of configurations along the cut by `D`: first over the part on `D`,
then over the part off `D`. -/
theorem sum_cutEquiv (D : Finset V) (f : Config X → ℂ) :
    ∑ σ, f σ = ∑ a : RegionConfig X D, ∑ y : ComplConfig X D, f ((cutEquiv X D).symm (a, y)) := by
  rw [← Fintype.sum_prod_type', Equiv.sum_comp (cutEquiv X D).symm f]

/-- The partial trace is dual to placement: `Tr ((K ⊗ 1) A) = Tr (K Tr_{Dᶜ} A)`. This is the
identity that turns a statement about expectation values of operators supported on `D` into a
statement about reduced states (Gottesman, proof of Proposition 2.12, p. 41). -/
theorem trace_place_mul [∀ v, DecidableEq (X v)] (D : Finset V)
    (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) (A : Matrix (Config X) (Config X) ℂ) :
    (place D K * A).trace = (K * regionMatrix A D).trace := by
  have hK : ∀ (a b : RegionConfig X D) (y z : ComplConfig X D),
      place D K ((cutEquiv X D).symm (a, y)) ((cutEquiv X D).symm (b, z)) =
        if y = z then K a b else 0 := fun a b y z ↦ by
    simp [place, one_apply]
  simp only [trace, diag_apply, mul_apply, regionMatrix_apply, Finset.mul_sum, sum_cutEquiv D, hK,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

/-- The partial trace is additive. -/
theorem regionMatrix_add (A B : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    regionMatrix (A + B) D = regionMatrix A D + regionMatrix B D := by
  ext a b
  simp [Finset.sum_add_distrib]

/-- The partial trace is homogeneous. -/
theorem regionMatrix_smul (c : ℂ) (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    regionMatrix (c • A) D = c • regionMatrix A D := by
  ext a b
  simp [Finset.mul_sum]

/-- The partial trace commutes with the conjugate transpose. -/
theorem regionMatrix_conjTranspose (A : Matrix (Config X) (Config X) ℂ) (D : Finset V) :
    (regionMatrix A D)ᴴ = regionMatrix Aᴴ D := by
  ext a b
  simp [conjTranspose_apply]

/-- The partial trace of `K ⊗ 1` over the sites outside `D` is `K` times the dimension of the
complementary register. -/
theorem regionMatrix_place [∀ v, DecidableEq (X v)] (D : Finset V)
    (K : Matrix (RegionConfig X D) (RegionConfig X D) ℂ) :
    regionMatrix (place D K) D = (Fintype.card (ComplConfig X D) : ℂ) • K := by
  ext a b
  simp [place_apply_cutEquiv_symm]

end ManyBody
