/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GHZDoubleCheckTFaults
import FTQCLean.Machine.Schedule

/-!
# The noiseless double check with `T` gates

draft
-/

open Matrix FTQCLean.Cert MaskFlip FTQCLean.Semantics ComplexConjugate

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The branch operator of a circuit of gates is the matrix of the gates. -/
theorem branchOp_map_gate (gs : CliffordCircuit ι)
    (r : Fin (numMeas (gs.map CircuitInstr.gate)) → F2) :
    branchOp (gs.map CircuitInstr.gate) r = CliffordCircuit.toMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    exact congrArg (· * g.toMatrix) (ih r)

/-- **Measurements of stabilizers of the state**: if `P v = v` for every measured `P`, the
branch operator at the record `r` sends `v` to `v` when `r = 0` and to `0` otherwise. -/
theorem branchOp_map_mpp_mulVec (Ps : List (Pauli ι)) (v : (ι → F2) → ℂ)
    (hv : ∀ P ∈ Ps, Pauli.toMatrix P *ᵥ v = v)
    (r : Fin (numMeas (Ps.map CircuitInstr.mpp)) → F2) :
    branchOp (Ps.map CircuitInstr.mpp) r *ᵥ v = if ∀ m, r m = 0 then v else 0 := by
  induction Ps with
  | nil =>
    rw [ite_eq_left fun m => m.elim0]
    exact Matrix.one_mulVec v
  | cons P Ps ih =>
    let n := numMeas (Ps.map CircuitInstr.mpp)
    let r' : Fin (n + 1) → F2 := r
    change (branchOp (Ps.map CircuitInstr.mpp) (fun m => r' m.succ) *
      Pauli.measProj P (r' 0)) *ᵥ v = if ∀ m, r' m = 0 then v else 0
    have hP : Pauli.measProj P (r' 0) *ᵥ v = if r' 0 = 0 then v else 0 := by
      rw [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        toMatrix_signed_eq_smul, Matrix.smul_mulVec, hv P (List.mem_cons_self ..)]
      rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (r' 0) with hb | hb
      · rw [hb, ite_eq_left rfl]
        simp only [ZMod.val_zero, pow_zero, one_smul]
        rw [← two_smul ℂ v, smul_smul]
        norm_num
      · rw [hb, ite_eq_right (by decide)]
        simp [show (1 : F2).val = 1 from rfl]
    rw [← Matrix.mulVec_mulVec, hP]
    by_cases h0 : r' 0 = 0
    · rw [ite_eq_left h0, ih (fun P hP => hv P (List.mem_cons_of_mem _ hP))]
      congr 1
      apply propext
      constructor
      · intro h m
        refine Fin.cases h0 (fun m => h m) m
      · intro h m
        exact h m.succ
    · rw [ite_eq_right h0, Matrix.mulVec_zero, ite_eq_right (fun h => h0 (h 0))]

/-- The matrix of a circuit of involutions followed by the same gates in reverse order is the
identity. -/
theorem _root_.CliffordCircuit.toMatrix_reverse_mul (C : CliffordCircuit ι)
    (hC : ∀ g ∈ C, g.toMatrix * g.toMatrix = 1) :
    CliffordCircuit.toMatrix C.reverse * CliffordCircuit.toMatrix C = 1 := by
  have happ : ∀ C₁ C₂ : CliffordCircuit ι, CliffordCircuit.toMatrix (C₁ ++ C₂) =
      CliffordCircuit.toMatrix C₂ * CliffordCircuit.toMatrix C₁ := by
    intro C₁ C₂
    induction C₁ with
    | nil => exact (Matrix.mul_one _).symm
    | cons g C₁ ih =>
      change CliffordCircuit.toMatrix (C₁ ++ C₂) * g.toMatrix = _
      rw [ih, Matrix.mul_assoc]
      rfl
  induction C with
  | nil => exact Matrix.mul_one _
  | cons g C ih =>
    rw [List.reverse_cons, happ]
    change CliffordCircuit.toMatrix [g] * CliffordCircuit.toMatrix C.reverse *
      (CliffordCircuit.toMatrix C * g.toMatrix) = 1
    have hg : CliffordCircuit.toMatrix [g] = g.toMatrix := Matrix.one_mul _
    rw [hg, Matrix.mul_assoc, ← Matrix.mul_assoc (CliffordCircuit.toMatrix C.reverse),
      ih (fun h hh => hC h (List.mem_cons_of_mem _ hh)), Matrix.one_mul,
      hC g (List.mem_cons_self ..)]

end FlatCircuit

theorem Clifford.cnot_mul_self' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s t : ι} (hst : s ≠ t) : Clifford.cnot s t * Clifford.cnot s t = 1 := by
  have hC := Clifford.cnot_mem_unitaryGroup hst
  have hCH : (Clifford.cnot s t)ᴴ = Clifford.cnot s t := by
    ext x y
    rw [Matrix.conjTranspose_apply, Clifford.cnot, Matrix.of_apply, Matrix.of_apply]
    have hiff : y = Function.update x t (x t + x s) ↔
        x = Function.update y t (y t + y s) := by
      constructor <;> intro h <;> funext i <;> by_cases hi : i = t
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
      · subst hi; simp [h, Function.update_of_ne hst, add_assoc, F2.add_self]
      · simp [h, hi]
    simp only [hiff]; split_ifs <;> simp
  have := Unitary.star_mul_self_of_mem hC
  rwa [Matrix.star_eq_conjTranspose, hCH] at this

namespace GHZDoubleCheckT

open GHZDoubleCheck

/-- The controlled-NOT gate of a pair, as in `cx`. -/
def cxGate (c t : Fin 13) : CliffordGate (Fin 13) :=
  if h : c = t then .pauli 1 else .CNOT c t h

theorem toInstr_cx (c t : Fin 13) : (cx c t).toInstr = .gate (cxGate c t) := by
  unfold cx cxGate
  split <;> rfl

theorem cxGate_toMatrix_mul_self (c t : Fin 13) :
    (cxGate c t).toMatrix * (cxGate c t).toMatrix = 1 := by
  unfold cxGate
  split
  · change Pauli.toMatrix 1 * Pauli.toMatrix 1 = 1
    rw [map_one, Matrix.one_mul]
  · exact Clifford.cnot_mul_self' ‹_›

/-- The folding gates as a circuit of Clifford gates. -/
def foldCirc : CliffordCircuit (Fin 13) := foldPairs.map fun p => cxGate p.1 p.2

theorem toFlat_foldGates : toFlat foldGates = foldCirc.map CircuitInstr.gate := by
  simp only [toFlat, foldGates, foldCirc, List.map_map]
  congr 1
  funext p
  exact toInstr_cx p.1 p.2

theorem toFlat_foldGates_reverse :
    toFlat foldGates.reverse = foldCirc.reverse.map CircuitInstr.gate := by
  rw [toFlat, List.map_reverse, ← toFlat, toFlat_foldGates, List.map_reverse]

/-- The partners measured in `X`. -/
def prepPaulis : List (Pauli (Fin 13)) := partners.map Pauli.X

theorem toFlat_partnerPrep : toFlat partnerPrep = prepPaulis.map CircuitInstr.mpp := by
  simp only [toFlat, partnerPrep, prepPaulis, List.map_map]
  congr 1
  funext q
  change CircuitInstr.mpp (maskPauli 13 (2 ^ q.val) 0) = CircuitInstr.mpp (Pauli.X q)
  congr 1
  revert q
  decide +kernel

/-- The root measurement `X_5`. -/
theorem toFlat_root : toFlat [MInstr.mpp (2 ^ 5) 0] = [CircuitInstr.mpp (Pauli.X (5 : Fin 13))] := by
  change [CircuitInstr.mpp (maskPauli 13 (2 ^ 5) 0)] = _
  congr 3
  decide +kernel

/-- `X` on the data and on the partners `1, 6, 9, 12`: the root `X_5` measured after the folding
gates, pulled back to their input. -/
def rootBack : Pauli (Fin 13) := xOn dataSet * (Pauli.X (1 : Fin 13) * Pauli.X 6 * Pauli.X 9 * Pauli.X 12)

theorem foldCirc_apply_signed (b : F2) :
    foldCirc.apply (Pauli.signed b rootBack) = Pauli.signed b (Pauli.X (5 : Fin 13)) := by
  revert b
  decide +kernel

theorem measProj_root_mul (b : F2) :
    Pauli.measProj (Pauli.X (5 : Fin 13)) b * CliffordCircuit.toMatrix foldCirc =
      CliffordCircuit.toMatrix foldCirc * Pauli.measProj rootBack b := by
  simp only [Pauli.measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, CliffordCircuit.toMatrix_mul_toMatrix, foldCirc_apply_signed]

end GHZDoubleCheckT
