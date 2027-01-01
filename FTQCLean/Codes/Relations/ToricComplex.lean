/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Reindex
import FTQCLean.Stabilizer.ProductCodes.Homological.HomologicalReindex

/-!
# The homological toric code is the stabilizer toric code

The library builds the two-dimensional toric code twice: as the CSS code at degree `1` of the
toric complex `BasedComplex.toric2D L hL` (the tensor product `(point ⊗ circle) ⊗ circle` of
cyclic based complexes), and as the hypergraph product `toricCode L hL` of the cyclic repetition
check with itself. This file shows that the two are the same code up to a relabelling of the
qubits (`CodeRelations.toric2D_css_eq_reindex_toricCode`).

The proof composes four relabellings: the unit law `point ⊗ circle ≅ circle` with
functoriality of the tensor product (`BasedComplex.CellEquiv`), the identification of the tensor
product of two two-term complexes with the hypergraph product (`BasedComplex.css_tensor_ofMatrix`),
and the reflection identity `Rᵀ i j = R (i - 1) j` of the cyclic repetition check
(`hgp_ringRepCheck_transpose`).

Zoo entry related here (ids of <https://errorcorrectionzoo.org/c/ID>): `toric`.

## Main statements

* `CodeRelations.toric2D_css_eq_reindex_toricCode`: `(toric2D L hL).css 0` is `toricCode L hL`
  relabelled along `CodeRelations.toric2DQubitEquiv L hL`.
* `CodeRelations.distance_toric2D_css`: the homological toric code has distance `L`.
-/

namespace CodeRelations

open BasedComplex Matrix

/-- The relabelling of the cells of the toric complex `(point ⊗ circle) ⊗ circle` by those of
`circle ⊗ circle`. -/
def toric2DCellEquiv (L : ℕ) (hL : 2 ≤ L) :
    CellEquiv (toric2D L hL) ((circleComplex L hL).tensor (circleComplex L hL)) :=
  (CellEquiv.pointTensor (circleComplex L hL)).symm.tensor (CellEquiv.refl _)

/-- The relabelling of the qubits `(Fin L × Fin L) ⊕ (Fin L × Fin L)` of `toricCode L hL` by
the edges of the toric complex `toric2D L hL`. -/
def toric2DQubitEquiv (L : ℕ) (hL : 2 ≤ L) :
    (Fin L × Fin L) ⊕ (Fin L × Fin L) ≃ (toric2D L hL).Cell 1 :=
  (hgpQubitEquiv (finRotate L).symm (Equiv.refl _)).symm.trans
    ((twoTermEquiv₁ (ringRepCheck L hL) (ringRepCheck L hL)ᵀ).symm.trans
      ((toric2DCellEquiv L hL).equiv 1).symm)

/-- **The homological toric code is the stabilizer toric code**: the CSS code at degree `1` of
the toric complex `toric2D L hL` is the toric code `toricCode L hL` (the hypergraph product of
the cyclic repetition check with itself), with the qubits relabelled along
`toric2DQubitEquiv L hL`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/toric> -/
theorem toric2D_css_eq_reindex_toricCode (L : ℕ) (hL : 2 ≤ L) :
    (toric2D L hL).css 0 = (toricCode L hL).reindex (toric2DQubitEquiv L hL) := by
  have h : ((circleComplex L hL).tensor (circleComplex L hL)).css 0 =
      (CSSCode.hgp (ringRepCheck L hL) (ringRepCheck L hL)ᵀ).reindex
        (twoTermEquiv₁ (ringRepCheck L hL) (ringRepCheck L hL)ᵀ).symm :=
    css_tensor_ofMatrix (ringRepCheck L hL) (ringRepCheck L hL)ᵀ
  rw [(toric2DCellEquiv L hL).css_eq, h, hgp_ringRepCheck_transpose]
  rfl

/-- The homological toric code `(toric2D L hL).css 0` has distance `L`. -/
theorem distance_toric2D_css (L : ℕ) (hL : 2 ≤ L) :
    ((toric2D L hL).css 0).toStabCode.distance = L := by
  rw [toric2D_css_eq_reindex_toricCode, CSSCode.distance_reindex, distance_toricCode]

end CodeRelations
