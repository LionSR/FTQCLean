/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Encoding
import FTQCLean.FT.Surface.Register.TGadget

/-!
# Logical gates and compiled register gadgets

The source gates are specified by their action on ordinary bit strings,
then extended linearly. The compiler uses the same extra work patch
for every gate, returning it to encoded zero before the continuation.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Logical

variable {n m : ℕ}
open SurfaceCNOT

/-- Linear extension from computational basis states. -/
noncomputable def linear (f : Bits n → State n) (ψ : State n) : State n :=
  ∑ x, ψ x • f x

noncomputable def ket (x : Bits n) : State n := Pi.single x 1

theorem encode_ket (m : ℕ) (x : Bits n) : encode m (ket x) = basis m (extend x) := by
  rw [encode, ket, Matrix.mulVec_single_one]
  rfl

/-- H, the phase T and controlled NOT. -/
inductive Gate (n : ℕ)
  | had (i : Fin n)
  | phase (i : Fin n)
  | cnot (c t : Fin n) (ne : c ≠ t)

namespace Gate

noncomputable def column : Gate n → Bits n → State n
  | .had i, x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (ket (Function.update x i 0) + ((-1 : ℂ) ^ (x i).val) • ket (Function.update x i 1))
  | .phase i, x =>
      (if x i = 0 then 1 else Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) • ket x
  | .cnot c t _, x => ket (Function.update x t (x t + x c))

noncomputable def apply (g : Gate n) : State n → State n := linear g.column

noncomputable def logical (m : ℕ) : Gate n →
    Matrix (SurfReg (n + 1) m) (SurfReg (n + 1) m) ℂ
  | .had i => Memory.Gate.had.ideal i.succ m
  | .phase i => Gadget.phase i.succ m
  | .cnot c t _ => cnotL c.succ t.succ

def gadget : Gate n → Gadget (n + 1) 8
  | .had i => .step (.gate .had i.succ 0 (Fin.succ_ne_zero i)) fun _ => .halt
  | .phase i => Gadget.inject (Fin.succ_ne_zero i).symm
  | .cnot c t _ => Gadget.cnot (Fin.succ_ne_zero c) (Fin.succ_ne_zero t).symm

theorem logical_isometry (g : Gate n) (m : ℕ) :
    (g.logical m)ᴴ * g.logical m = 1 := by
  cases g with
  | had i => exact Memory.Gate.had.isometry _ _
  | phase i => exact Gadget.phase_isometry _ _
  | cnot c t ne => exact Gadget.cnot_isometry (by simpa using ne : c.succ ≠ t.succ)

theorem gadget_lands (g : Gate n) (m : ℕ) (ψ : State n) :
    g.gadget.Lands (encode m ψ) (g.logical m *ᵥ encode m ψ) := by
  cases g with
  | had i =>
    rw [gadget]
    refine Gadget.gate _ _ _ ?_
    rw [Gadget.Lands]
    exact ⟨1, (one_smul ..).symm⟩
  | phase i => exact Gadget.inject_lands _ (encode_mem _ _) (encode_clean _ _)
  | cnot c t ne =>
    exact Gadget.cnot_lands _ _ (by simpa using ne : c.succ ≠ t.succ)
      (encode_mem _ _) (encode_clean _ _)

theorem x_basis (m : ℕ) (x : Bits n) (i : Fin n) :
    XL i.succ *ᵥ basis m (extend x) = basis m (extend (Function.update x i (x i + 1))) := by
  funext u
  rw [XL, patch_basis, extend_succ, basis_update]
  rw [show Pauli.ofX (surfaceXLog m) = (surfaceLogicalBlock m).logX from rfl,
    LogicalBlock.logX_mulVec_ket]

theorem z_basis (m : ℕ) (x : Bits n) (i : Fin n) :
    ZL i.succ *ᵥ basis m (extend x) = ((-1 : ℂ) ^ (x i).val) • basis m (extend x) := by
  funext u
  rw [ZL, patch_basis, Pi.smul_apply, basis_at i.succ, extend_succ,
    show Pauli.ofZ (surfaceZLogRight m) = (surfaceLogicalBlock m).logZ from rfl,
    LogicalBlock.logZ_mulVec_ket, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem cnot_basis (m : ℕ) (x : Bits n) (c t : Fin n) (ne : c ≠ t) :
    cnotL c.succ t.succ *ᵥ basis m (extend x) =
      basis m (extend (Function.update x t (x t + x c))) := by
  simp only [cnotL, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, x_basis, z_basis, Function.update_of_ne ne]
  rcases F2.eq_zero_or_eq_one (x c) with hc | hc
  · simp [hc]
    module
  · simp [hc, ZMod.val_one]
    module

theorem logical_basis (g : Gate n) (m : ℕ) (x : Bits n) :
    g.logical m *ᵥ basis m (extend x) = encode m (g.column x) := by
  cases g with
  | cnot c t ne => rw [logical, column, encode_ket, cnot_basis m x c t ne]
  | phase i =>
    rw [logical, Gadget.phase, column, encode, Matrix.mulVec_smul, ← encode, encode_ket]
    funext u
    rw [patch_basis, Pi.smul_apply, basis_at i.succ, extend_succ, LogicalBlock.logT,
      LogicalBlock.logPhase_mulVec_ket, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  | had i =>
    rw [logical, Memory.Gate.ideal, Memory.Gate.matrix, column, encode, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [← encode, ← encode, encode_ket, encode_ket]
    funext u
    rw [patch_basis, extend_succ, hadT_ket, LogicalBlock.ketX]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, basis_update]
    ring

theorem logical_apply (g : Gate n) (m : ℕ) (ψ : State n) :
    g.logical m *ᵥ encode m ψ = encode m (g.apply ψ) := by
  rw [encode_sum, apply, linear, encode, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, logical_basis, encode]

theorem apply_mass (g : Gate n) (ψ : State n) : mass (g.apply ψ) = mass ψ := by
  rw [← encode_mass 0, ← logical_apply, mass_isometry (g.logical_isometry _), encode_mass]

theorem follow {Y : Type} [DecidableEq Y] {s k : ℕ} (g : Gate n)
    (select : Act (n + 1) → Fin s) (P : Controller (n + 1) s Y k)
    (m : ℕ) (ψ : State n) :
    (g.gadget.follow select P).ideal (encode m ψ) = P.ideal (encode m (g.apply ψ)) := by
  rw [← logical_apply]
  exact Gadget.follow_eq select P (g.gadget_lands m ψ) (mass_isometry (g.logical_isometry m) _)

end Gate

end LatticeSurgery.Seam.Parallel.Register.Logical
