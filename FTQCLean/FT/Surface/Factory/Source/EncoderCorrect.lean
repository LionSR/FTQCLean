/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Encoder

/-!
# Correctness of the five-CNOT encoder

Pull a computational word through the physical gates in reverse
order. The two zero ancillas test exactly the two plaquette equations.
The remaining raw bit is the logical Z value. The factor two below
compensates for the growth library's unnormalized projected ket.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

theorem prep_apply (x : Bits5) : prep x =
    magicStateT (x nw) * ketZero (x ne) * (invRoot * invRoot) * ketZero (x mid) := by
  simp [prep, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_two,
    state, nw, ne, sw, se, mid, ketPlus, invRoot]

theorem run_apply (x : Bits5) : run 0 x =
    magicStateT (x nw + x sw) * ketZero (x ne + x se + (x nw + x sw)) *
      (invRoot * invRoot) * ketZero (x mid + x se + x sw) := by
  rw [run, clean_gate _ (by decide), clean_gate _ (by decide), clean_gate _ (by decide),
    clean_gate _ (by decide), clean_gate _ (by decide), clean_start, prep_apply]
  simp [nw, ne, sw, se, mid]

theorem allowed (x : Bits5) : HZ 1 1 *ᵥ x = 0 ↔
    x ne + x se + (x nw + x sw) = 0 ∧ x mid + x se + x sw = 0 := by
  have top : x ne + x se + (x nw + x sw) =
      (x nw + x ne + x mid) + (x sw + x se + x mid) := by
    rw [show ∀ a b c : F2, a + c + (b + c) = a + b from fun a b c => by
      rw [add_add_add_comm, F2.add_self, add_zero]]
    abel
  rw [check, top, show x mid + x se + x sw = x sw + x se + x mid by abel]
  constructor <;> rintro ⟨h, g⟩ <;> simp_all

theorem raw_eq : run 0 = (2 : ℂ) • magicPatch 1 := by
  have hi : invRoot * invRoot = (2 : ℂ)⁻¹ := by
    rw [invRoot, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  funext x
  rw [run_apply, Pi.smul_apply, smul_eq_mul, magicPatch, enc_apply, hi]
  simp only [allowed, ketZero, Pi.single_apply]
  split_ifs <;> simp_all
  ring

theorem run_normalized (F : Pattern) : normalized (run F) = run F := by
  have h : run F ≠ 0 := fun he => zero_ne_one
    (((mass_eq_zero_iff _).mpr he).symm.trans (run_unit F))
  rw [normalized, ite_eq_right h, run_unit, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]

theorem clean : normalized (magicPatch 1) = run 0 := by
  have norm := run_unit 0
  rw [raw_eq, mass_smul, Complex.normSq_ofNat] at norm
  have hv : mass (magicPatch 1) = 1 / 4 := by linarith
  have hr : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [normalized, ite_eq_right (Expansion.magic_ne _), hv, hr, raw_eq]
  norm_num

end Raw

end LatticeSurgery.Seam.Parallel.Register.Factory
