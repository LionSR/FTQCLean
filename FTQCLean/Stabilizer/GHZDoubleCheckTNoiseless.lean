/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GHZDoubleCheckTFaults

/-!
# The noiseless double check with `T` gates

draft
-/

open Matrix FTQCLean.Cert MaskFlip FTQCLean.Semantics ComplexConjugate

namespace FlatCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem numMeas_append (c₁ c₂ : FlatCircuit ι) :
    numMeas (c₁ ++ c₂) = numMeas c₁ + numMeas c₂ := by
  induction c₁ with
  | nil => simp
  | cons i c ih =>
    cases i with
    | gate g => exact ih
    | mpp P => change numMeas (c ++ c₂) + 1 = numMeas c + 1 + numMeas c₂; omega

/-- **The branch operator of a concatenation**: the branch operator of `c₂` at its part of the
record times the branch operator of `c₁` at its part. -/
theorem branchOp_append (c₁ c₂ : FlatCircuit ι) (r : Fin (numMeas (c₁ ++ c₂)) → F2) :
    branchOp (c₁ ++ c₂) r =
      branchOp c₂ (fun m => r ⟨numMeas c₁ + m, by rw [numMeas_append]; omega⟩) *
        branchOp c₁ (fun m => r ⟨m, by rw [numMeas_append]; omega⟩) := by
  induction c₁ with
  | nil =>
    change branchOp c₂ r = _ * 1
    rw [Matrix.mul_one]
    congr 1
    funext m
    congr 1
    ext
    simp
  | cons i c ih =>
    cases i with
    | gate g =>
      change branchOp (c ++ c₂) r * g.toMatrix = _
      rw [ih r, Matrix.mul_assoc]
      rfl
    | mpp P =>
      change branchOp (c ++ c₂) (fun m => r m.succ) * Pauli.measProj P (r 0) = _
      rw [ih, Matrix.mul_assoc]
      change _ = branchOp c₂ _ * (branchOp c _ * Pauli.measProj P _)
      congr 2
      · funext m
        congr 1
        ext
        simp only [Fin.val_succ]
        change numMeas c + m + 1 = numMeas c + 1 + m
        omega

/-- The branch operator of a circuit of gates is the matrix of the gates. -/
theorem branchOp_map_gate (gs : CliffordCircuit ι)
    (r : Fin (numMeas (gs.map CircuitInstr.gate)) → F2) :
    branchOp (gs.map CircuitInstr.gate) r = CliffordCircuit.toMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change branchOp (gs.map CircuitInstr.gate) r * g.toMatrix = _
    rw [ih]
    rfl

end FlatCircuit
