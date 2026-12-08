/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteanePrepDecoder

/-! # The actual logical error bit of a preparation

The two target states are the positive Z and X eigenstates. A logical Pauli
can spoil that eigenvalue or fix it up to a phase. This distinction matters
when assigning an undetected preparation error to a physical history. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.HadamardRect Steane713.Syndrome.CNOT Steane713.Ancilla.FactoryHistory

namespace Steane713.Ancilla.Preparation

def errorBit (a : Axis) (P : Bare.Label) : F2 :=
  match a with | .bit => P.x () | .phase => P.z ()

noncomputable def eigenphase (a : Axis) (P : Bare.Label) : ℂ :=
  Pauli.phaseChar P.phase * match a with
    | .bit => 1
    | .phase => (-1) ^ (P.x () * P.z ()).val

theorem eigenphase_mass (a : Axis) (P : Bare.Label) : Complex.normSq (eigenphase a P) = 1 := by
  cases a <;> simp [eigenphase, Pauli.phaseChar_apply, Complex.normSq_mul]

private theorem bit_sum (f : F2 → ℂ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

theorem eigenstate (a : Axis) (P : Bare.Label) :
    Bare.matrix P *ᵥ basisKet a = eigenphase a P • (BareRead.basis a).col (errorBit a P) := by
  funext t
  have cond (u b : F2) : (fun _ : Unit => u) = (fun _ => b) + P.x ↔ u = b + P.x () :=
    ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
  simp only [basisKet, Matrix.mulVec, dotProduct, bit_sum, Bare.matrix,
    submatrix_apply, Pauli.toMatrix_apply, cond, Fintype.sum_unique, eigenphase, errorBit,
    Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
  rcases F2.eq_zero_or_eq_one (P.x ()) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (P.z ()) with hz | hz <;>
    rcases F2.eq_zero_or_eq_one t with rfl | rfl <;> cases a <;>
    norm_num [BareRead.basis,Qubit.hadamard,Matrix.one_apply,hx,hz,Pauli.phaseChar_apply,
      show (1 : F2) + 1 = 0 from rfl,show (1 : F2).val = 1 from rfl]

def wrong (a : Axis) (v : Seed) : F2 := errorBit a (label a v)

theorem good_bit (a : Axis) (v : Seed) (one : v.path.card ≤ 1)
    (ok : accepts (verifierFrame v.history).x = true) : wrong a v = 0 := by
  unfold wrong
  rw [accepted_scalar a v one ok]
  cases a <;> rfl

end Steane713.Ancilla.Preparation
