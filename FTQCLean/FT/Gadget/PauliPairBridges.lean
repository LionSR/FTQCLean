/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Pairs
import FTQCLean.Symplectic.Weight
import FTQCLean.FT.Tower.CSS.Circuits.PhasePoint
import FTQCLean.FT.MeasurementFree.SteaneEC
import FTQCLean.FT.Gadget.BaconShorExRec

/-!
# Phase-free Pauli operators as pairs of bit vectors

Several developments write a Pauli operator without its phase as a pair `(x, z)` of bit
vectors, an abbreviation of `(Q → F2) × (Q → F2)`: `TowerCoherent.Fr`, `MeasurementFree.Flt`,
`MeasurementFreeSteane.PauliErr`, `DataErr`, and the branch's `CSSTower.SP`. That pair type is the
codomain of `Symp.equivProd`, so each of them is a symplectic vector in the library's sense. This
file states the operations they use through `Symp`:

* the matrix `CSSTower.pmat a b` of `X^a Z^b`, through which the matrices of `Fr`, `Flt` and `SP`
  are defined, is `Pauli.toMatrix` of the Pauli operator of the symplectic vector `(a | b)`;
* the support `MeasurementFreeSteane.suppP` of a `PauliErr` is `Symp.support`, so its size is
  `Symp.weight`;
* the maps `BaconShorExRec.toD`, `ofD` between frames and data errors are `Symp.equivProd` and its
  inverse.
-/

namespace CSSTower

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The matrix of `X^a Z^b` is `Pauli.toMatrix` of the symplectic vector `(a | b)`.** -/
theorem pmat_eq_toMatrix_equivProd (a b : Q → F2) :
    pmat a b = Pauli.toMatrix (GenPauli.ofSymp (Symp.equivProd.symm (a, b)) : Pauli Q) :=
  rfl

/-- The matrix of a pair, through `Symp.equivProd`. -/
theorem pmat_fst_snd (w : (Q → F2) × (Q → F2)) :
    pmat w.1 w.2 = Pauli.toMatrix (GenPauli.ofSymp (Symp.equivProd.symm w) : Pauli Q) :=
  rfl

end CSSTower

namespace MeasurementFreeSteane

/-- **The support of a Pauli error is the support of its symplectic vector.** -/
theorem suppP_eq_support (E : PauliErr) : suppP E = Symp.support (Symp.equivProd.symm E) := by
  ext i
  simp [suppP, mem_supp7, Symp.mem_support]

/-- The number of qubits a Pauli error acts on is the weight of its symplectic vector. -/
theorem card_suppP (E : PauliErr) : (suppP E).card = Symp.weight (Symp.equivProd.symm E) := by
  rw [suppP_eq_support]
  rfl

end MeasurementFreeSteane

namespace BaconShorExRec

/-- `toD` is `Symp.equivProd`. -/
theorem toD_eq (v : Symp (Fin 3 × Fin 3) F2) : toD v = Symp.equivProd v := rfl

/-- `ofD` is the inverse of `Symp.equivProd`. -/
theorem ofD_eq (d : BaconShorExtraction.DataErr (Fin 3 × Fin 3)) :
    ofD d = Symp.equivProd.symm d := rfl

end BaconShorExRec
