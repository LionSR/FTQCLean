/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Gadget

/-!
# Feedback-corrected lattice-surgery CNOT

This instantiates `SurfaceCNOT.cnot_composite` on the recorded instruments.
The control Z and target X corrections use the decoded parity and readout
bits. Each correction has a noisy two-patch memory step. The initial
and final work patch is encoded zero.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}
open SurfaceCNOT

namespace Gadget

def controlled (b : F2) (g : Memory.Gate) := if b = 0 then Memory.Gate.idle else g

theorem controlled_ideal (b : F2) (g : Memory.Gate) (i : Fin n) (m : ℕ) :
    (controlled b g).ideal i m = pw b (g.ideal i m) := by
  unfold controlled pw
  split_ifs
  · rw [Memory.Gate.ideal, Memory.Gate.matrix, onPatch_one]
  · rfl

theorem controlled_x (b : F2) (i : Fin n) (m : ℕ) :
    (controlled b .x).ideal i m = pw b (XL i) := controlled_ideal b .x i m

theorem controlled_z (b : F2) (i : Fin n) (m : ℕ) :
    (controlled b .z).ideal i m = pw b (ZL i) := controlled_ideal b .z i m

theorem pw_z_self (b : F2) (i : Fin n) :
    pw b (ZL (m := m) i) * pw b (ZL i) = 1 := by
  unfold pw
  split_ifs
  · rw [Matrix.one_mul]
  · exact ZL_mul_self _

theorem pw_x_self (b : F2) (i : Fin n) :
    pw b (XL (m := m) i) * pw b (XL i) = 1 := by
  unfold pw
  split_ifs
  · rw [Matrix.one_mul]
  · exact XL_mul_self _

variable {c a t : Fin n}

private theorem adjoint_of_involution {X : Type} [Fintype X] [DecidableEq X]
    {U : Matrix X X ℂ} (h : Uᴴ * U = 1) (sq : U * U = 1) : Uᴴ = U := by
  calc Uᴴ = Uᴴ * (U * U) := by rw [sq, Matrix.mul_one]
    _ = U := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]

theorem cnot_isometry (hct : c ≠ t) :
    (cnotL (m := m) c t)ᴴ * cnotL c t = 1 := by
  have hz : (ZL (m := m) c)ᴴ = ZL c :=
    adjoint_of_involution (Memory.Gate.z.isometry c m) (ZL_mul_self _)
  have hx : (XL (m := m) t)ᴴ = XL t :=
    adjoint_of_involution (Memory.Gate.x.isometry t m) (XL_mul_self _)
  have self : (cnotL (m := m) c t)ᴴ = cnotL c t := by
    simp [cnotL, Matrix.conjTranspose_mul, hz, hx, ZL_comm_XL hct]
  rw [self, cnotL_mul_self hct]

/-- Six instructions. The capacity of eight matches the worst case
of the T gadget. The two remaining instructions are unused. -/
def cnot (hca : c ≠ a) (hat : a ≠ t) : Gadget n 8 :=
  .step (.read a .plus) fun _ =>
  .step (.merge ⟨c, a, hca, false⟩) fun u =>
  .step (.merge ⟨a, t, hat, true⟩) fun v =>
  .step (.read a .zero) fun w =>
  .step (.gate (controlled v .z) c a hca) fun _ =>
  .step (.gate (controlled (u + w) .x) t a hat.symm) fun _ =>
  .halt

theorem cnot_lands (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (clean : Clean a ψ) :
    (cnot hca hat).Lands ψ (cnotL c t *ᵥ ψ) := by
  unfold cnot
  refine read _ _ _ enc fun b => ?_
  refine merge _ _ fun u => ?_
  refine merge _ _ fun v => ?_
  let y := b • surfaceXLog m
  let left : Pair n := ⟨c, a, hca, false⟩
  let right : Pair n := ⟨a, t, hat, true⟩
  have enc₁ := Readout.maps a (Target.mem m .plus) y enc
  have enc₂ := left.maps u enc₁
  have enc₃ := right.maps v enc₂
  refine read _ _ _ enc₃ fun w => ?_
  refine gate _ _ _ ?_
  refine gate _ _ _ ?_
  rw [Lands, controlled_x, controlled_z]
  refine ⟨SurfaceCNOT.cnotScalar m u v w * Target.ket m .zero y, ?_⟩
  have act :
      Readout.ideal a (Target.ket m .zero) (w • surfaceXLog m) *ᵥ
        (right.ideal m v *ᵥ (left.ideal m u *ᵥ
          (Readout.ideal a (Target.ket m .plus) y *ᵥ ψ))) =
      SurfaceCNOT.cnotScalar m u v w • ((cnotFrame c t u v w * cnotL c t *
        Readout.ideal a (Target.ket m .zero) y) *ᵥ ψ) := by
    rw [right.ideal_rough rfl]
    simp only [Readout.ideal, Readout.replace, left, Pair.ideal, Pair.oriented,
      Bool.false_eq_true, ↓reduceIte, Target.ket]
    exact cnot_composite hca hat hct y ((surfaceLogicalBlock m).ket 0) u v w enc
  rw [act, ← Matrix.mulVec_mulVec, clean y, ← Matrix.mulVec_mulVec, cnotFrame,
    ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [Matrix.mulVec_mulVec (M := pw v (ZL c)), pw_z_self, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, pw_x_self, Matrix.one_mulVec]

end Gadget

end LatticeSurgery.Seam.Parallel.Register
