/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CodeSurgery.CodeGrowthStep
import FTQCLean.FT.AlgorithmicFT.CNOT.Layer
import FTQCLean.FT.AlgorithmicFT.Fold.JointLayers

/-!
# Structures with check matrices, as `CSSCode`s

Several fault-tolerance structures carry the two check matrices `HX`, `HZ` of a CSS code next to
their circuit data, without a map to the library's `CSSCode`. This file gives each of them the
map `toCSSCode := CSSCode.ofCheck HX HZ _`, so that the facts proved for `CSSCode` (its stabilizer
code, number of logical qubits, distance) apply to them.

* `CodeGrowth.Code` carries the orthogonality `HX * HZᵀ = 0` as a field; its logical operators
  are logical operators of the CSS code, and `Code.ofCheck` is a right inverse.
* `AFT.CNOTCircuit` and `AFT.FoldCode` do not carry the orthogonality (the statements about
  them do not need it); their `toCSSCode` takes it as a hypothesis. For `FoldCode` the `X` checks
  are the `Z` checks composed with the fold `σ` (arXiv:2406.17653).

## Main definitions

* `CodeGrowth.Code.toCSSCode`, `AFT.CNOTCircuit.toCSSCode`, `AFT.FoldCode.toCSSCode`.

## Main statements

* `CodeGrowth.Code.xL_mem_C_Z_dual`, `CodeGrowth.Code.zL_mem_C_X_dual`: the logical operators of
  the code commute with the checks of the other type.
* `CodeGrowth.Code.ofCheck_toCSSCode`: the code built from a `CSSCode.ofCheck` returns it.
-/

open Matrix

namespace CodeGrowth.Code

variable {P QX QZ : Type} [Fintype P] [Fintype QX] [Fintype QZ] (C : Code P QX QZ)

/-- **The CSS code of a one-logical-qubit code**: the CSS code of its check matrices. -/
def toCSSCode : CSSCode P :=
  CSSCode.ofCheck C.HX C.HZ C.orth

@[simp] theorem toCSSCode_C_X : C.toCSSCode.C_X = LinearCode.ofGenerator C.HX := rfl

@[simp] theorem toCSSCode_C_Z : C.toCSSCode.C_Z = LinearCode.ofGenerator C.HZ := rfl

/-- The logical `X̄` commutes with the `Z` checks. -/
theorem xL_mem_C_Z_dual : C.xL ∈ C.toCSSCode.C_Z.dual := by
  rw [toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact C.hxL

/-- The logical `Z̄` commutes with the `X` checks. -/
theorem zL_mem_C_X_dual : C.zL ∈ C.toCSSCode.C_X.dual := by
  rw [toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact C.hzL

/-- The code built by `Code.ofCheck` from check matrices has the CSS code of those matrices. -/
theorem ofCheck_toCSSCode (HX : Matrix QX P F2) (HZ : Matrix QZ P F2) (xL zL : P → F2)
    (orth : HX * HZᵀ = 0) (hxL : HZ *ᵥ xL = 0) (hzL : HX *ᵥ zL = 0) (cross : xL ⬝ᵥ zL = 1)
    (hk : (CSSCode.ofCheck HX HZ orth).toStabCode.numLogical = 1) :
    (Code.ofCheck HX HZ xL zL orth hxL hzL cross hk).toCSSCode = CSSCode.ofCheck HX HZ orth :=
  rfl

end CodeGrowth.Code

namespace AFT

/-- **The CSS code of a CNOT circuit**, given that its check matrices commute. -/
def CNOTCircuit.toCSSCode {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [Fintype κX] [Fintype κZ]
    (C : CNOTCircuit B ι κX κZ LX LZ) (h : C.HX * C.HZᵀ = 0) : CSSCode ι :=
  CSSCode.ofCheck C.HX C.HZ h

/-- **The CSS code of a fold code**: `Z` checks `H`, `X` checks `H` composed with the fold `σ`,
given that they commute. -/
def FoldCode.toCSSCode {ι κ Lg : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : FoldCode ι κ Lg) (h : Q.H.submatrix id Q.σ * Q.Hᵀ = 0) : CSSCode ι :=
  CSSCode.ofCheck (Q.H.submatrix id Q.σ) Q.H h

end AFT
