/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterCoupling

/-! # Parallel candidate conversion and destructive outer verifier readout

The basis is fixed by the requested preparation, independently of the verifier
outcomes. Each surviving candidate location is an H or an idle. The verifier
returns 49 physical measurement outcomes from the native destructive read. -/

open Matrix Finset QuantumCircuit Steane713.Syndrome Steane713.Syndrome.Extraction
open Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

noncomputable def basisBlock (a : Axis) := piKronecker fun _ : Wire => BareRead.basis a

private theorem basis_apply (a : Axis) (d : Ket) : basisBlock a *ᵥ d = basisMap a d := by
  cases a
  · simp [basisBlock,BareRead.basis,basisMap]
  · rfl

private theorem intertwine (a : Axis) :
    basisBlock a * BareRead.Nested.encoder = BareRead.Nested.encoder * BareRead.basis a := by
  ext x b
  change (basisBlock a * BareRead.Nested.encoder).col b x =
    (BareRead.Nested.encoder * BareRead.basis a).col b x
  rw [col_mul_eq_mulVec_col,col_mul_eq_mulVec_col]
  have eq := BareRead.rotated a (Pi.single b 1)
  rw [← BareRead.Nested.encoder_apply,← basis_apply,← BareRead.Nested.encoder_apply,
    mulVec_single_one,mulVec_single_one] at eq
  exact congrFun eq x

noncomputable def target (a : Axis) := BareRead.Nested.encodeTwice *ᵥ basisKet a

theorem basis_zero (a : Axis) : (piKronecker fun _ : Wire => basisBlock a) *ᵥ zero = target a := by
  unfold zero target
  rw [BareRead.Nested.encodeTwice,col_mul_eq_mulVec_col,mulVec_mulVec,piKronecker_mul]
  simp only [intertwine]
  rw [← piKronecker_mul (fun _ : Wire => BareRead.Nested.encoder) (fun _ => BareRead.basis a),
    ← mulVec_mulVec,← mulVec_mulVec]
  apply congrArg (_ *ᵥ ·)
  change (basisBlock a * BareRead.Nested.encoder).col 0 = _
  rw [intertwine,col_mul_eq_mulVec_col,basisKet,mulVec_single_one]

abbrev FinishPath (a : Axis) (l : Labels) := ∀ j, (finish a (l j)).Index

noncomputable def finalRows (a : Axis) (l : Labels) (p : FinishPath a l) :=
  piKronecker fun j => (finish a (l j)).kraus KrausGate.ev (p j)

def finalFrame (a : Axis) (l : Labels) (E : Frames) : Frames := words l * fun j => inBasis a (E j)

theorem final_run (a : Axis) (l : Labels) (p : FinishPath a l) (E : Frames) :
    finalRows a l p *ᵥ applyFrames E zero = applyFrames (finalFrame a l E) (target a) := by
  have onsite (j : Wire) : (finish a (l j)).kraus KrausGate.ev (p j) =
      Pauli.toMatrix (words l j) * basisBlock a := by
    generalize p j = q
    unfold finish at q ⊢
    rw [Layer.kraus_ofOnsite]
    change piKronecker (fun i => Bare.matrix (l j i) * BareRead.basis a) = _
    rw [← piKronecker_mul _ _,BareRead.signed_matrix]
    rfl
  have commute (j : Wire) : basisBlock a * Pauli.toMatrix (E j) =
      Pauli.toMatrix (inBasis a (E j)) * basisBlock a := by
    cases a
    · simp [basisBlock,BareRead.basis,inBasis]
    · exact Clifford.transversalH_mul_toMatrix _
  simp only [finalRows,onsite,← frames_matrix,mulVec_mulVec,frameMatrix,piKronecker_mul,
    Matrix.mul_assoc,commute]
  rw [← basis_zero a,mulVec_mulVec,piKronecker_mul]
  simp only [finalFrame,Pi.mul_apply,map_mul,Matrix.mul_assoc]

theorem native_read (l : Labels) : BareRead.Nested.readTwice .bit l = leaves l := by
  apply congrArg piKronecker
  funext j
  ext m x
  unfold BareRead.Nested.rows BareRead.circuit
  rw [Matrix.of_apply,Circuit.kraus_ofLayer]
  unfold BareRead.layer
  rw [Layer.kraus_ofOnsite]
  change (∏ i, (BareRead.basis .bit * Bare.matrix (l j i)) (m i) (x i)) = _
  simp [BareRead.basis,piKronecker_apply]

theorem read_run (l : Labels) (F : Frames) (m : Words) :
    (BareRead.Nested.readTwice .bit l *ᵥ applyFrames F zero) m =
      applyFrames (words l * F) zero m := by
  rw [native_read,leaves_eq,frames_matrix,frames_mul]

theorem actual_verification {F : Frames} {m : Words} (nz : applyFrames F zero m ≠ 0) :
    accepts (decoded m) = accepts (decoded fun j => (F j).x) := by
  let x : Words := fun j => (F j).x
  have valid : Valid (m-x) := by
    have keep := right_ne_zero_of_mul nz
    change zero (m-x) ≠ 0 at keep
    classical
    by_contra no
    exact keep (by simp [zero_entry,no])
  simpa only [sub_add_cancel] using verified_shift valid x

end Steane713.Ancilla.Preparation.Outer
