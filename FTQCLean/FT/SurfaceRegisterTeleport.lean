/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRegisterCNOTGadget

/-!
# Lifting the two-patch phase teleportation identities to the register

The work patch is read before it is prepared. Slicing the register at all
other patch values reduces every branch to two patches with an arbitrary
encoded data vector. This allows data entangled with the rest of the register.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}
open SurfaceCNOT SurfaceUniversal

namespace Gadget

variable {a i : Fin n}

theorem superposition {χ : PatchWord m → ℂ} (enc : χ ∈ (surfaceCode m).toStabCode.codeSpace) :
    ∃ α β : ℂ, χ = α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1 := by
  let B := surfaceLogicalBlock m
  refine ⟨χ ((0 : F2) • surfaceXLog m) * nX m, χ ((1 : F2) • surfaceXLog m) * nX m,
    encoded_ext enc (Submodule.add_mem _ (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 0))
      (Submodule.smul_mem _ _ (B.ket_mem_codeSpace 1))) ?_⟩
  intro b
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply_smul, ↓reduceIte,
      one_ne_zero, zero_ne_one, mul_zero, add_zero, zero_add, mul_assoc,
      mul_inv_cancel₀ (SurfaceComputation.nX_ne_zero m), mul_one]

private theorem slice_reset (h : a ≠ i) (φ : PatchWord m → ℂ) (z : PatchWord m)
    (ψ : SurfReg n m → ℂ) (x : SurfReg n m) :
    slice a i x (Readout.ideal a φ z *ᵥ ψ) = tensorSum φ (rslice (slice a i x ψ) z) := by
  rw [Readout.ideal, slice_onPatch_left h]
  funext w
  rw [onL_mulVec, Readout.replace, vecMulVec_single_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_comm]
  rfl

private theorem right_tensor (B : Matrix (PatchWord m) (PatchWord m) ℂ)
    (u v : PatchWord m → ℂ) : onR B *ᵥ tensorSum u v = tensorSum u (B *ᵥ v) := by
  funext w
  rw [onR_mulVec]
  have hs : rslice (tensorSum u v) (w ∘ Sum.inl) = u (w ∘ Sum.inl) • v := by
    funext x
    simp [rslice, tensorSum]
  rw [hs, Matrix.mulVec_smul]
  rfl

noncomputable def phase (i : Fin n) (m : ℕ) := onPatch i (surfaceLogicalBlock m).logT

theorem phase_isometry (i : Fin n) (m : ℕ) : (phase i m)ᴴ * phase i m = 1 := by
  have h : ((surfaceLogicalBlock m).logT)ᴴ * (surfaceLogicalBlock m).logT = 1 :=
    Unitary.star_mul_self_of_mem (surfaceLogicalBlock m).logT_mem_unitaryGroup
  rw [phase, onPatch_adjoint, onPatch_mul, h, onPatch_one]

private theorem pow_z (i : Fin n) (b : F2) :
    onPatch i (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ b.val)) = pw b (ZL i) := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp [pw, onPatch_one]
  · rw [show (1 : F2).val = 1 from rfl, pow_one, pw, ite_eq_right one_ne_zero]
    rfl

/-- Translate the known teleportation identity into a branch statement
after the final Pauli-frame correction. -/
theorem phase_branch (h : a ≠ i) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (clean : Clean a ψ) (z : PatchWord m) (b : F2) (c : ℂ)
    (A : Matrix (Early.Word m) (Early.Word m) ℂ)
    (act : ∀ α β : ℂ, A *ᵥ tensorSum (surfaceLogicalBlock m).ketT
        (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1) =
      c • tensorSum (Target.ket m .zero)
        (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ b.val) *ᵥ
          ((surfaceLogicalBlock m).logT *ᵥ
            (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1)))) :
    (controlled b .z).ideal i m *ᵥ (PatchRegister.lift a i A *ᵥ
      (Readout.ideal a (Target.ket m .t) z *ᵥ ψ)) =
      (c * Target.ket m .zero z) • (phase i m *ᵥ ψ) := by
  have out :
      PatchRegister.lift a i A *ᵥ (Readout.ideal a (Target.ket m .t) z *ᵥ ψ) =
      c • (onPatch i (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ b.val)) *ᵥ
        (phase i m *ᵥ (Readout.ideal a (Target.ket m .zero) z *ᵥ ψ))) := by
    refine ext_slice (i := a) (j := i) fun x => ?_
    rw [slice_lift h, slice_reset h, slice_smul, slice_onPatch_right h,
      phase, slice_onPatch_right h, slice_reset h, right_tensor, right_tensor]
    have hv := (mem_sumBlock_iff.mp (slice_mem h enc x)).2 z
    obtain ⟨α, β, he⟩ := superposition hv
    rw [he]
    exact act α β
  rw [out, pow_z, controlled_z, clean z]
  simp only [Matrix.mulVec_smul, smul_smul]
  rw [Matrix.mulVec_mulVec (M := pw b (ZL i)), pw_z_self, Matrix.one_mulVec]

/-- One teleportation subroutine with a chosen reset target. -/
theorem tele_lift (h : a ≠ i) (φ : PatchWord m → ℂ) (b u : F2) (ψ : SurfReg n m → ℂ) :
    Readout.ideal a φ (u • surfaceXLog m) *ᵥ
      (Memory.Gate.had.ideal a m *ᵥ ((Pair.mk a i h false).ideal m b *ᵥ ψ)) =
    PatchRegister.lift a i (teleOp m φ b u) *ᵥ ψ := by
  have smooth : (Pair.mk a i h false).ideal m b =
      PatchRegister.lift a i (Split.parityProj m b) := rfl
  rw [Readout.ideal, onPatch_left h, Memory.Gate.ideal, Memory.Gate.matrix,
    onPatch_left h, smooth, lift_mulVec_lift h (onL (hadT m)), lift_mulVec_lift h]
  rfl

end Gadget

end LatticeSurgery.Seam.Parallel.Register
