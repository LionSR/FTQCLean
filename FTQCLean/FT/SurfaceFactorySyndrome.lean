/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceFactoryCandidate

/-!
# Four X reports as the syndrome of the 15-qubit code

The five-bit register addresses the two cosets of the simplex code.
Each observed string of four X measurements selects a signed sum on
each coset. The zero string gives the QRM15 decoder. Every other
string gives an operator that kills the code space. These are the
syndrome branches needed by SurfaceDelivery.Round.Law.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Protocol

open QRM15 SurfaceDelivery DistillationHilbert GateTeleportation MagicTwirl

abbrev Word15 := Label → F2

def simplex (x : Four) : Word15 := fun u => x ⬝ᵥ u.val

def word (t : F2) (x : Four) : Word15 := t • 1 + simplex x

theorem simplex_iff (v : Word15) : v ∈ QRM15.C_X ↔ ∃ x, simplex x = v := by
  rw [QRM15.C_X_eq_dual_binaryHammingCode, binaryHammingCode, LinearCode.dual_ofCheck,
    LinearCode.mem_ofGenerator]
  rfl

theorem simplex_mem (x : Four) : simplex x ∈ QRM15.C_X := (simplex_iff _).2 ⟨x, rfl⟩

theorem simplex_injective : Function.Injective simplex := by
  intro x y h
  funext i
  have ne : (Pi.single i (1 : F2) : Four) ≠ 0 := by
    intro hz
    simpa using congrFun hz i
  simpa [simplex, dotProduct_single] using congrFun h ⟨_, ne⟩

theorem word_injective (t : F2) : Function.Injective (word t) := by
  intro x y h
  exact simplex_injective (add_left_cancel h)

theorem word_mem (z : Word15) (t : F2) :
    z - t • (1 : Word15) ∈ QRM15.C_X ↔ ∃ x, word t x = z := by
  rw [simplex_iff]
  simp only [word, eq_sub_iff_add_eq, add_comm]

private theorem fourth : invRoot ^ 4 = (4 : ℂ)⁻¹ := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [invRoot, inv_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h]
  norm_num

noncomputable def signs (y x : Four) : ℂ := ∏ i, coeff (y i) (x i)

theorem signs_zero (x : Four) : signs 0 x = (4 : ℂ)⁻¹ := by
  simp [signs, coeff, fourth]

theorem signs_sum {y : Four} (hy : y ≠ 0) : ∑ x, signs y x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have ho := (ZMod.two_ne_zero_iff_eq_one _).mp hi
  have h : ∑ a : F2, coeff (y i) a = 0 := by
    rw [ho, show ∀ f : F2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
    simp [coeff, ZMod.val_one]
  exact (Fintype.prod_sum (fun i a => coeff (y i) a)).symm.trans
    (prod_eq_zero (mem_univ i) h)

noncomputable def sector (y : Four) : Matrix F2 Word15 ℂ :=
  Matrix.of fun t z => ∑ x, if word t x = z then signs y x else 0

theorem sector_apply (y : Four) (ψ : Word15 → ℂ) (t : F2) :
    (sector y *ᵥ ψ) t = ∑ x, ψ (word t x) * signs y x := by
  rw [Matrix.mulVec, dotProduct]
  simp only [sector, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp [mul_comm]

theorem sector_zero : sector 0 = QRM15.decoder := by
  classical
  ext t z
  rw [sector, Matrix.of_apply, QRM15.decoder, Matrix.conjTranspose_apply,
    QRM15.encoder, Matrix.of_apply, QRM15.logicalKet, Pi.smul_apply, smul_eq_mul,
    CSSCode.cosetState]
  split_ifs with h
  · obtain ⟨x, rfl⟩ := (word_mem _ _).mp h
    simp [Function.Injective.eq_iff (word_injective t), signs_zero]
  · have ne (x : Four) : word t x ≠ z := fun e => h ((word_mem _ _).mpr ⟨x, e⟩)
    simp [ne]

theorem sector_clear (y : Four) (hy : y ≠ 0) :
    sector y * QRM15.toStabCode.projector = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro z
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, StabCode.projector_eq_projMatrix]
  funext t
  rw [sector_apply]
  simp only [word, CSSCode.apply_add_of_mem_codeSpace _
    (Submodule.projMatrix_mulVec_mem _ _) (simplex_mem _), ← Finset.mul_sum,
    signs_sum hy, mul_zero, Pi.zero_apply]

theorem decoder_projector : QRM15.decoder * QRM15.toStabCode.projector = QRM15.decoder := by
  apply Matrix.conjTranspose_injective
  rw [Matrix.conjTranspose_mul, QRM15.decoder, Matrix.conjTranspose_conjTranspose,
    StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  apply Matrix.ext_of_mulVec_single
  intro z
  rw [← Matrix.mulVec_mulVec]
  exact Submodule.projMatrix_mulVec_of_mem _ (QRM15.encoder_mulVec_mem_codeSpace _)

theorem encoded_word (v : F2 → ℂ) (t : F2) (x : Four) :
    (QRM15.encoder *ᵥ v) (word t x) = v t * (4 : ℂ)⁻¹ := by
  rw [word, CSSCode.apply_add_of_mem_codeSpace _ (QRM15.encoder_mulVec_mem_codeSpace v)
    (simplex_mem x)]
  rw [QRM15.encoder_mulVec, QRM15.logicalKet_zero, QRM15.logicalKet_one]
  have hn : -(1 : Word15) ∉ QRM15.C_X := fun h =>
    QRM15.one_notMem_C_X (by simpa using QRM15.C_X.neg_mem h)
  rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    simp [CSSCode.cosetState, QRM15.one_notMem_C_X, hn]

end Protocol

end LatticeSurgery.Seam.Parallel.Register.Factory
