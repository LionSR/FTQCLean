/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryColumnCover
import FTQCLean.FT.Threshold.SteaneOuterRecordedRates

/-! # Seven physical three-round error corrections on a resident encoded bank

The matrix acts on the seven input rows in parallel. Its columns evaluate
the original twelve-factory EC of each row at its own complete transcript.
The transfer holds for every superposition of the seven inner logical bits. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Ancilla.FactoryHistory Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer.Resident

abbrev Banks := Wire → Six
abbrev Readings := Wire → ECRaw

noncomputable def ecMatrix (v : Six) (r : ECRaw) : Matrix Word Word ℂ :=
  Matrix.of fun y x => nativeEC v r (Pi.single x 1) y

theorem row_apply (v : Six) (r : ECRaw) (d : Ket) : ecMatrix v r *ᵥ d = nativeEC v r d := by
  have mat : ecMatrix v r = LinearMap.toMatrix' ((normalizedEC v).branch r) := by
    ext y x
    exact congrFun (normalized_ec v r (Pi.single x 1)) y
  rw [mat,LinearMap.toMatrix'_mulVec,normalized_ec]

noncomputable def rows (v : Banks) (r : Readings) := piKronecker fun j => ecMatrix (v j) (r j)

noncomputable def rowWeight (v : Banks) (E : Frames) (r : Readings) :=
  ∏ j, (normalizedEC (v j)).amp (E j) (r j)

def outgoing (v : Banks) (E : Frames) : Frames := fun j => (normalizedEC (v j)).out (E j)

private theorem encoded_row (v : Six) (r : ECRaw) (P : Pauli Wire) :
    ecMatrix v r * Pauli.toMatrix P * BareRead.Nested.encoder =
      (normalizedEC v).amp P r •
        (Pauli.toMatrix ((normalizedEC v).out P) * BareRead.Nested.encoder) := by
  ext y b
  rw [Matrix.smul_apply, smul_eq_mul,
    ← Matrix.col_apply (ecMatrix v r * Pauli.toMatrix P * BareRead.Nested.encoder) b y,
    ← Matrix.col_apply (Pauli.toMatrix ((normalizedEC v).out P) * BareRead.Nested.encoder) b y,
    col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,← mulVec_mulVec,row_apply,normalized_ec]
  exact congrFun (WaitHistory.EC.transfer _ _ P (bitKet_encoded b)) y

theorem parallel_transfer (v : Banks) (r : Readings) (E : Frames) (z : Ket) :
    rows v r *ᵥ applyFrames E (inner *ᵥ z) =
      rowWeight v E r • applyFrames (outgoing v E) (inner *ᵥ z) := by
  rw [← frames_matrix,← frames_matrix]
  simp only [rows,frameMatrix,Nested.inner,mulVec_mulVec,piKronecker_mul]
  simp_rw [← Matrix.mul_assoc,encoded_row]
  rw [piKronecker_pi_smul,Matrix.smul_mulVec]
  rfl

theorem target_transfer (v : Banks) (r : Readings) (E : Frames) (a : Axis) :
    rows v r *ᵥ applyFrames E (target a) =
      rowWeight v E r • applyFrames (outgoing v E) (target a) := by
  simpa only [target,BareRead.Nested.encodeTwice,← mulVec_mulVec,Nested.inner] using
    parallel_transfer v r E (BareRead.Nested.encoder *ᵥ basisKet a)

theorem rows_mass (v : Banks) (E : Frames) : ∑ r, Complex.normSq (rowWeight v E r) = 1 := by
  simp only [rowWeight,map_prod]
  rw [← Fintype.prod_sum (fun (j : Wire) (r : ECRaw) =>
    Complex.normSq ((normalizedEC (v j)).amp (E j) r))]
  simp [WaitHistory.EC.mass]

end Steane713.Ancilla.Preparation.Outer.Resident
