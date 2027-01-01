/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Protocol

/-!
# Logical coordinates of actual encoded children

The rectangular-patch encoder of SurfaceDelivery uses a different
normalization from the unit kets of the register. The factor relating
the two is the same for both basis vectors. Thus one fixed matrix
reads the exact amplitudes on every patch, without a success test
or a choice of phase for imperfect children.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

open SurfaceGrowth

variable {m : ℕ}

noncomputable def scale (m : ℕ) := (rect m m).ket0 0 * nX m

theorem scale_ne (m : ℕ) : scale m ≠ 0 :=
  mul_ne_zero (rect m m).ket0_zero_ne (SurfaceUniversal.nX_ne_zero m)

theorem decoded_mem (m : ℕ) (v : F2 → ℂ) :
    decodedKet m v ∈ (surfaceCode m).toStabCode.codeSpace :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace i)

theorem decoded_smul (m : ℕ) (a : ℂ) (v : F2 → ℂ) :
    decodedKet m (a • v) = a • decodedKet m v := by
  simp only [decodedKet, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem enc_eq (m : ℕ) (v : F2 → ℂ) :
    SurfaceDelivery.enc m v = scale m • decodedKet m v := by
  have xl : xL m m = surfaceXLog m := by
    funext x
    cases x with
    | inl p => simp [xL, surfaceXLog]
    | inr p => rfl
  apply encoded_ext (enc_mem _) (Submodule.smul_mem _ _ (decoded_mem _ _))
  intro t
  have hv : SurfaceDelivery.enc m v (t • surfaceXLog m) = v t * (rect m m).ket0 0 := by
    rcases F2.eq_zero_or_eq_one t with rfl | rfl
    · rw [zero_smul, enc_apply_zero]
    · rw [one_smul, ← xl, enc_apply_xL]
  rw [hv, scale, decodedKet]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ket_apply_smul, mul_ite,
    mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  field_simp [SurfaceUniversal.nX_ne_zero m]

noncomputable def readout (m : ℕ) : Matrix F2 (PatchWord m) ℂ :=
  (exists_readout m).choose

theorem readout_exact (m : ℕ) (v : F2 → ℂ) :
    readout m *ᵥ SurfaceDelivery.enc m v = v := (exists_readout m).choose_spec v

theorem reconstruct {ψ : PatchWord m → ℂ} (h : ψ ∈ (surfaceCode m).toStabCode.codeSpace) :
    SurfaceDelivery.enc m (readout m *ᵥ ψ) = ψ := by
  obtain ⟨a, b, e⟩ := Gadget.superposition h
  let v : F2 → ℂ := fun i => if i = 0 then a else b
  have he : decodedKet m v = ψ := by
    rw [decodedKet, show ∀ f : F2 → PatchWord m → ℂ, ∑ t, f t = f 0 + f 1 from
      fun f => Fin.sum_univ_two f]
    simpa [v] using e.symm
  have hψ : SurfaceDelivery.enc m ((scale m)⁻¹ • v) = ψ := by
    rw [enc_eq, decoded_smul, he, smul_smul, mul_inv_cancel₀ (scale_ne _), one_smul]
  rw [← hψ, readout_exact]

noncomputable def factors (p : Children m) : Factors :=
  fun u t => (readout m *ᵥ (p u).ket) t / magicStateT t

theorem factors_eq (p : Children m) (u : QRM15Point) :
    vector (factors p u) = readout m *ᵥ (p u).ket := by
  funext t
  have h : magicStateT t ≠ 0 := by
    rw [magic_phase t]
    exact mul_ne_zero magic_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [vector, factors, mul_div_cancel₀ _ h]

theorem disturbed_eq (m : ℕ) (f : F2 → ℂ) :
    SurfaceDelivery.enc m (vector f) =
      (scale m * (magicStateT 0 / invRoot)) • disturbed m f := by
  rw [enc_eq, decodedKet, show ∀ f : F2 → PatchWord m → ℂ, ∑ t, f t = f 0 + f 1 from
    fun f => Fin.sum_univ_two f, vector, vector, magic_phase 1, ZMod.val_one, pow_one,
    disturbed, mul_smul (scale m) (magicStateT 0 / invRoot)]
  apply congrArg (scale m • ·)
  rw [smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [invRoot_ne]

theorem factorization (p : Children m) (u : QRM15Point) :
    (p u).ket = (scale m * (magicStateT 0 / invRoot)) • disturbed m (factors p u) := by
  rw [← disturbed_eq, factors_eq, reconstruct (p u).encoded]

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
