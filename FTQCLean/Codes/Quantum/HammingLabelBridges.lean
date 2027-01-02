/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.SteaneLabels
import FTQCLean.Codes.Quantum.Distillation.Correct
import FTQCLean.FT.Flag.Codes.QRM15
import FTQCLean.FT.MeasurementFree.Universal.Magic.Code
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryY

/-!
# The binary-label copies of the Hamming matrices

Several developments number the qubits of a Hamming (or simplex) code by `Fin n` and take as the
column of the qubit `q` the binary expansion of `q + 1`, row `k` the bit of weight `2 ^ k`. The
library's general matrix `binaryHammingMatrix κ` instead indexes each column by the nonzero vector
itself. This file identifies the local copies with the shared ones:

* for fifteen qubits, `Hamming15.labelEquiv : Fin 15 ≃ {v : Fin 4 → F2 // v ≠ 0}` sends `q` to
  the binary digits of `q + 1`, and `binaryHammingMatrix (Fin 4)` relabelled along it is the
  matrix of `PauliFrame.FlagQRM15.vecOf`, of `HilbertMB.MFGad.rmH` and of `BS5Fac.gen`; the
  syndrome `DistillCorrect.syn` is the syndrome of that matrix;
* for seven qubits, `BS5Fac.gen` is `Hamming743.labelMatrix`.

## Main statements

* `Hamming15.labelEquiv_eq_qb`: the equivalence is the map `PauliFrame.FlagQRM15.qb`.
* `Hamming15.of_vecOf`, `Hamming15.of_ofBool_rmH`, `Hamming15.of_ofBool_gen`: the three
  `4 × 15` matrices are the relabelled binary Hamming matrix.
* `Hamming15.distill_syn`: the syndrome of the 15-to-1 distillation, in the labels.
* `Hamming743.of_ofBool_gen`: the generators of the `[7, 3, 4]` simplex code are
  `Hamming743.labelMatrix`.
-/

open Matrix

namespace Hamming15

/-- **The fifteen qubits as the nonzero vectors of `𝔽₂⁴`**: the qubit `q` is the vector of the
binary digits of `q + 1`, coordinate `k` the bit of weight `2 ^ k`. -/
def labelEquiv : Fin 15 ≃ {v : Fin 4 → F2 // v ≠ 0} where
  toFun q := ⟨fun k => F2.ofNatBit (q.val + 1) k.val, by revert q; decide +kernel⟩
  invFun v := ⟨(∑ k, (v.val k).val * 2 ^ k.val) - 1, by revert v; decide +kernel⟩
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

/-- The coordinate `k` of the label of the qubit `q` is the bit `k` of `q + 1`. -/
@[simp]
theorem labelEquiv_apply_val (q : Fin 15) (k : Fin 4) :
    (labelEquiv q).val k = F2.ofNatBit (q.val + 1) k.val :=
  rfl

/-- The digits `PauliFrame.FlagQRM15.vecOf` are the labels. -/
theorem vecOf_eq_labelEquiv (q : Fin 15) :
    PauliFrame.FlagQRM15.vecOf q = (labelEquiv q).val := by
  revert q
  decide +kernel

/-- The qubit map `PauliFrame.FlagQRM15.qb` is the labelling. -/
theorem labelEquiv_eq_qb (q : Fin 15) : labelEquiv q = PauliFrame.FlagQRM15.qb q :=
  Subtype.ext (vecOf_eq_labelEquiv q).symm

/-- The matrix with the columns `PauliFrame.FlagQRM15.vecOf` is the relabelled binary Hamming
matrix. -/
theorem of_vecOf :
    (Matrix.of fun k q => PauliFrame.FlagQRM15.vecOf q k) =
      (binaryHammingMatrix (Fin 4)).submatrix id labelEquiv := by
  ext k q
  exact congrFun (vecOf_eq_labelEquiv q) k

/-- The check matrix `HilbertMB.MFGad.rmH` of the measurement-free magic state factory is the
relabelled binary Hamming matrix. -/
theorem of_ofBool_rmH :
    (Matrix.of fun k q => F2.ofBool (HilbertMB.MFGad.rmH q k)) =
      (binaryHammingMatrix (Fin 4)).submatrix id labelEquiv := by
  ext k q
  change F2.ofBool (HilbertMB.MFGad.rmH q k) = F2.ofNatBit (q.val + 1) k.val
  revert k q
  decide +kernel

/-- The generators `BS5Fac.gen` of the `[15, 4, 8]` simplex code are the rows of the relabelled
binary Hamming matrix. -/
theorem of_ofBool_gen :
    (Matrix.of fun (k : Fin 4) (q : Fin 15) => F2.ofBool (BS5Fac.gen k q)) =
      (binaryHammingMatrix (Fin 4)).submatrix id labelEquiv := by
  ext k q
  change F2.ofBool (BS5Fac.gen k q) = F2.ofNatBit (q.val + 1) k.val
  revert k q
  decide +kernel

/-- The syndrome `DistillCorrect.syn` of a phase error is the syndrome, for the relabelled binary
Hamming matrix, of the error read on the labels. -/
theorem distill_syn (e : {v : Fin 4 → F2 // v ≠ 0} → F2) :
    DistillCorrect.syn e =
      (binaryHammingMatrix (Fin 4)).submatrix id labelEquiv *ᵥ (e ∘ labelEquiv) := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm]
  rfl

end Hamming15

namespace Hamming743

/-- The generators `BS5Fac.gen` of the `[7, 3, 4]` simplex code are the rows of
`Hamming743.labelMatrix`. -/
theorem of_ofBool_gen :
    (Matrix.of fun (k : Fin 3) (q : Fin 7) => F2.ofBool (BS5Fac.gen k q)) = labelMatrix := by
  ext k q
  rw [labelMatrix_apply]
  change F2.ofBool (BS5Fac.gen k q) = F2.ofNatBit (q.val + 1) k.val
  revert k q
  decide +kernel

end Hamming743
