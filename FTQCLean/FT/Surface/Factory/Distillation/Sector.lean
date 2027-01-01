/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Syndrome

/-!
# The discarded QRM15 syndrome sector

The four reported X checks define orthogonal two-dimensional sectors.
On a rejected branch the projection onto its nonzero sector kills the
code space. The adjoint embeds the surviving logical amplitudes back
into that sector and is injective. This gives a faithful representation
of the discarded target, including all nonzero rejection records.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation

private theorem word_eq {t s : F2} {x z : Four}
    (eq : word t x = word s z) : t = s := by
  let v : F2 → ℂ := fun a => if a = t then 1 else 0
  have h := congrArg (QRM15.encoder *ᵥ v) eq
  rw [encoded_word, encoded_word] at h
  by_contra hne
  simp [v, Ne.symm hne] at h

theorem sector_word (y : Four) (t s : F2) (x : Four) :
    sector y t (word s x) = if t = s then signs y x else 0 := by
  rw [sector, Matrix.of_apply]
  by_cases h : t = s
  · subst s
    simp [Function.Injective.eq_iff (word_injective t)]
  · have ne (z : Four) : word t z ≠ word s x := fun e => h (word_eq e)
    simp [h, ne]

private theorem single_sign (b c : F2) :
    ∑ x : F2, star (coeff c x) * coeff b x = if b = c then 1 else 0 := by
  have sq : invRoot * invRoot = (2 : ℂ)⁻¹ := by
    unfold invRoot
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have he : star invRoot = invRoot := by simp [invRoot]
  rw [show ∀ f : F2 → ℂ, ∑ x, f x = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [coeff, ZMod.val_one, he, sq] <;> norm_num

private theorem all_signs (y z : Four) :
    ∑ x : Four, star (signs z x) * signs y x = if y = z then 1 else 0 := by
  simp only [signs, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => star (coeff (z i) v) * coeff (y i) v)]
  simp_rw [single_sign]
  split_ifs with h
  · subst z
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem sector_orthogonal (y z : Four) :
    sector y * (sector z)ᴴ = if y = z then 1 else 0 := by
  ext t s
  change (sector y *ᵥ (fun w => (sector z)ᴴ w s)) t = _
  rw [sector_apply]
  simp only [Matrix.conjTranspose_apply, sector_word]
  by_cases h : s = t
  · subst s
    simp only [↓reduceIte, all_signs]
    split_ifs <;> simp
  · simp only [ite_eq_right h, star_zero, zero_mul, sum_const_zero]
    split_ifs <;> simp [Ne.symm h]

theorem back (y : Four) (v : F2 → ℂ) : sector y *ᵥ ((sector y)ᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, sector_orthogonal, ite_eq_left rfl, Matrix.one_mulVec]

noncomputable def rejection (y : Four) : Matrix Word15 Word15 ℂ :=
  if y = 0 then 0 else (sector y)ᴴ * sector y

theorem kills (y : Four) : rejection y * QRM15.toStabCode.projector = 0 := by
  unfold rejection
  split_ifs with h
  · exact Matrix.zero_mul _
  · rw [Matrix.mul_assoc, sector_clear y h, Matrix.mul_zero]

theorem rejection_projector (y : Four) :
    (rejection y).IsHermitian ∧ rejection y * rejection y = rejection y := by
  unfold rejection
  split_ifs
  · exact ⟨Matrix.isHermitian_zero, Matrix.zero_mul _⟩
  · refine ⟨Matrix.isHermitian_conjTranspose_mul_self _, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (sector y), sector_orthogonal, ite_eq_left rfl,
      Matrix.one_mul]

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
