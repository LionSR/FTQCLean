/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Propagation

/-!
# Errors of `Z` type on the input do not change the record law

Every qubit of a circuit starts in `|0⟩`, which is fixed by `Z`. A Pauli error of `Z` type on the
input `|0…0⟩` therefore changes nothing physically, but it does flip the measurement record by a
definite vector, the flip `Frag.flipIn v 0` of the input error `v`. So the law of the ideal record
is invariant under translation by this flip (`Frag.recLaw_add_flipIn`), and an input error of `Z`
type can be added to the faults of a circuit without changing its outcome distribution
(`Circ.out_add_flipIn`).

This is used in level reduction: a fault-tolerant preparation of `|0̄⟩` may leave its block with
the logical error `Z̄`, which acts trivially on `|0̄⟩` (Gottesman, Definition 10.14: the target is
the encoded state, not the code space). At the level below, this is a `Z` error on the input of
the qubit, which the simulated circuit may carry without effect.

The proof pushes the input error through the branch operators
(`FlatCircuit.branchOp_mul_toMatrix`, the exact Pauli intertwining of Delfosse–Paetznick,
arXiv:2304.05943, Proposition 1).

## Main statements

* `FTQCLean.Tower.FlatCircuit.branchOp_mul_toMatrix`: a Pauli operator on the input passes through
  every branch operator, shifting the record by its flip.
* `FTQCLean.Tower.Frag.recLaw_add_flipIn`: the ideal record law is invariant under the flip of an
  input error of `Z` type.
-/

open Finset Matrix QuantumCircuit FTQCLean.Semantics

namespace FTQCLean.Tower

namespace FlatCircuit

open _root_.FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem pauliFlipVec_cons_gate (g : CliffordGate Q) (c : _root_.FlatCircuit Q) (E : Pauli Q)
    (m : Fin (numMeas c)) :
    pauliFlipVec (CircuitInstr.gate g :: c) 0 E m = pauliFlipVec c 0 (g.toPauliAut E) m := by
  simp only [pauliFlipVec, Fin.val_zero, zero_le, ite_true, cliffordBetween_zero]
  erw [measStep_cons_gate, measPauli_cons_gate]
  simp [cliffordPrefix, List.take_succ_cons]

theorem pauliFlipVec_cons_mpp_zero (P : Pauli Q) (c : _root_.FlatCircuit Q) (E : Pauli Q) :
    pauliFlipVec (CircuitInstr.mpp P :: c) 0 E (0 : Fin (numMeas c + 1)) =
      Symp.form E.toSymp P.toSymp := by
  simp [pauliFlipVec]

theorem pauliFlipVec_cons_mpp_succ (P : Pauli Q) (c : _root_.FlatCircuit Q) (E : Pauli Q)
    (m : Fin (numMeas c)) :
    pauliFlipVec (CircuitInstr.mpp P :: c) 0 E m.succ = pauliFlipVec c 0 E m := by
  simp [pauliFlipVec, cliffordPrefix]

private theorem branchOp_mul_toMatrix_gate (g : CliffordGate Q) (c : _root_.FlatCircuit Q)
    (ih : ∀ (r : Fin (numMeas c) → F2) (E : Pauli Q), branchOp c r * Pauli.toMatrix E =
      Pauli.toMatrix (cliffordAut c E) * branchOp c (r + pauliFlipVec c 0 E))
    (r : Fin (numMeas c) → F2) (E : Pauli Q) :
    branchOp (CircuitInstr.gate g :: c) r * Pauli.toMatrix E =
      Pauli.toMatrix (cliffordAut (CircuitInstr.gate g :: c) E) *
        branchOp (CircuitInstr.gate g :: c)
          (fun m => r m + pauliFlipVec (CircuitInstr.gate g :: c) 0 E m) := by
  have hfv : pauliFlipVec (CircuitInstr.gate g :: c) 0 E = pauliFlipVec c 0 (g.toPauliAut E) :=
    funext fun m => pauliFlipVec_cons_gate g c E m
  calc branchOp (CircuitInstr.gate g :: c) r * Pauli.toMatrix E
      = branchOp c r * (g.toMatrix * Pauli.toMatrix E) := Matrix.mul_assoc _ _ _
    _ = branchOp c r * Pauli.toMatrix (g.toPauliAut E) * g.toMatrix := by
        rw [CliffordGate.toMatrix_mul_toMatrix, ← Matrix.mul_assoc, CliffordGate.toPauliAut_apply]
    _ = _ := by
        rw [ih, Matrix.mul_assoc, hfv]
        rfl

private theorem branchOp_mul_toMatrix_mpp (P : Pauli Q) (c : _root_.FlatCircuit Q)
    (ih : ∀ (r : Fin (numMeas c) → F2) (E : Pauli Q), branchOp c r * Pauli.toMatrix E =
      Pauli.toMatrix (cliffordAut c E) * branchOp c (r + pauliFlipVec c 0 E))
    (r : Fin (numMeas (CircuitInstr.mpp P :: c)) → F2) (E : Pauli Q) :
    branchOp (CircuitInstr.mpp P :: c) r * Pauli.toMatrix E =
      Pauli.toMatrix (cliffordAut (CircuitInstr.mpp P :: c) E) *
        branchOp (CircuitInstr.mpp P :: c) (r + pauliFlipVec (CircuitInstr.mpp P :: c) 0 E) := by
  calc branchOp (CircuitInstr.mpp P :: c) r * Pauli.toMatrix E
      = branchOp c (fun m : Fin (numMeas c) => r m.succ) *
          (Pauli.measProj P (r (0 : Fin (numMeas c + 1))) * Pauli.toMatrix E) :=
        Matrix.mul_assoc _ _ _
    _ = branchOp c (fun m : Fin (numMeas c) => r m.succ) * Pauli.toMatrix E *
          Pauli.measProj P (r (0 : Fin (numMeas c + 1)) + Symp.form E.toSymp P.toSymp) := by
        rw [measProj_mul_toMatrix, ← Matrix.mul_assoc]
    _ = _ := by
        rw [ih, Matrix.mul_assoc]
        simp only [cliffordAut_cons, CircuitInstr.toPauliAut_mpp, mul_one]
        congr 2

/-- **A Pauli operator on the input passes through every branch operator** (Delfosse–Paetznick,
arXiv:2304.05943, Proposition 1): the branch operator of the record `r` after `E` is the
propagated operator after the branch operator of the record shifted by the flip of `E`. -/
theorem branchOp_mul_toMatrix (c : _root_.FlatCircuit Q) (r : Fin (numMeas c) → F2)
    (E : Pauli Q) :
    branchOp c r * Pauli.toMatrix E =
      Pauli.toMatrix (cliffordAut c E) * branchOp c (r + pauliFlipVec c 0 E) := by
  induction c generalizing E with
  | nil => simp [branchOp]
  | cons instr c ih =>
    cases instr with
    | gate g => exact branchOp_mul_toMatrix_gate g c ih r E
    | mpp P => exact branchOp_mul_toMatrix_mpp P c ih r E

end FlatCircuit

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- An input error of `Z` type fixes the input state `|0…0⟩`. -/
theorem toMatrix_mul_ρ₀ {v : Symp Q F2} (hv : Symp.x v = 0) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) * ρ₀ *
      (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q))ᴴ = ρ₀ := by
  have he : Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) *ᵥ (Pi.single 0 1 : (Q → F2) → ℂ) =
      Pi.single 0 1 := by
    rw [Pauli.toMatrix, GenPauli.toMatrix_mulVec_single]
    simp [hv]
  rw [ρ₀, Matrix.mul_vecMulVec, he, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, he]

/-- **The ideal record law is invariant under the flip of an input error of `Z` type.** -/
theorem recLaw_add_flipIn {v : Symp Q F2} (hv : Symp.x v = 0) (s : P.Loc → F2) :
    P.recLaw (s + P.flipIn v 0) = P.recLaw s := by
  set E : Pauli Q := GenPauli.ofSymp v
  set sh := P.flat.pauliFlipVec 0 E
  have hsh : P.flipIn v 0 = P.locRecord sh := by
    rw [flipIn, FlatCircuit.recordShift_eq_sum_pauliFlipVec, add_zero]
    congr 1
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · refine FlatCircuit.pauliFlipVec_congr _ _ ?_
      simp [stepFaultIn, E]
    · intro t _
      refine (FlatCircuit.pauliFlipVec_congr _ _ ?_).trans (FlatCircuit.pauliFlipVec_one _ _)
      simp [stepFaultIn, Fin.succ_ne_zero]
  have hlaw : ∀ r, P.law (r + sh) = P.law r := by
    intro r
    have h := FlatCircuit.branchOp_mul_toMatrix P.flat r E
    set B := FlatCircuit.branchOp P.flat r
    set B' := FlatCircuit.branchOp P.flat (r + sh)
    set M := Pauli.toMatrix E
    set U := Pauli.toMatrix (P.flat.cliffordAut E)
    calc P.law (r + sh) = ((U * B') * ρ₀ * (U * B')ᴴ).trace.re := by
          rw [trace_mul_left_unitary (Pauli.toMatrix_mem_unitaryGroup _)]
          rfl
      _ = (B * (M * ρ₀ * Mᴴ) * Bᴴ).trace.re := by
          rw [← h, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = P.law r := by rw [toMatrix_mul_ρ₀ hv]; rfl
  rw [hsh]
  unfold recLaw
  rw [sum_filter, sum_filter]
  refine (Fintype.sum_equiv (Equiv.addRight sh)
    (fun r => if P.locRecord r = s then P.law (r + sh) else 0) _ fun r => ?_).symm.trans ?_
  · simp only [Equiv.coe_addRight, P.locRecord_add, add_left_inj]
  · exact sum_congr rfl fun r _ => by split_ifs <;> simp [hlaw]

end Frag

end FTQCLean.Tower
