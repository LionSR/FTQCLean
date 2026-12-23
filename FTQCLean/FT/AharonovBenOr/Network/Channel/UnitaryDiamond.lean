/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.TraceIdeal

/-!
# Operator approximation controls the stabilized channel distance

Global phase is removed before testing arbitrary reference states.
The factor two is independent of the reference and data dimensions.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open scoped Matrix.Norms.L2Operator

variable {X Y : Type} [Fintype X] [DecidableEq X]
local notation "Mat" => Matrix X X ℂ

omit [DecidableEq X] in
theorem amplify_single [Fintype Y] [DecidableEq Y] (A : Mat) :
    tensorMapIdLM (δ := Y) (KrausFamily.single A).map =
      (KrausFamily.single (A ⊗ₖ (1 : Matrix Y Y ℂ))).map := by
  apply product_ext
  intro M N
  rw [tensorMapIdLM_apply, tensorMapId_kronecker, KrausFamily.map_single,
    KrausFamily.map_single, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem Diamond.of_operators {A B : Mat} {q : ℝ}
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hd : ‖A - B‖ ≤ q) :
    Diamond ((KrausFamily.single A).map - (KrausFamily.single B).map) (2 * q) := by
  intro R _ _ M
  have he : tensorMapIdLM (δ := R)
      ((KrausFamily.single A).map - (KrausFamily.single B).map) M =
      tensorMapIdLM (KrausFamily.single A).map M -
        tensorMapIdLM (KrausFamily.single B).map M := by
    ext
    rfl
  rw [he, amplify_single, amplify_single, KrausFamily.map_single, KrausFamily.map_single]
  refine trace_difference _ _ M ((tensor_identity_bound A).trans ha)
    ((tensor_identity_bound B).trans hb) ?_
  have hk : (A - B) ⊗ₖ (1 : Matrix R R ℂ) = A ⊗ₖ 1 - B ⊗ₖ 1 := by
    ext
    exact sub_mul _ _ _
  rw [← hk]
  exact (tensor_identity_bound _).trans hd

omit [DecidableEq X] in
theorem channel_phase (A : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    (KrausFamily.single (z • A)).map = (KrausFamily.single A).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_single, KrausFamily.map_single, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def,
    Complex.mul_conj', hz]
  simp

theorem Diamond.of_phase [Nonempty X] (A B : Matrix.unitaryGroup X ℂ) {z : ℂ} {q : ℝ}
    (hz : ‖z‖ = 1) (hd : ‖z • (A : Mat) - (B : Mat)‖ ≤ q) :
    Diamond ((KrausFamily.single (A : Mat)).map - (KrausFamily.single (B : Mat)).map)
      (2 * q) := by
  rw [← channel_phase _ hz]
  apply Diamond.of_operators _ (CStarRing.norm_coe_unitary B).le hd
  rw [norm_smul, hz, one_mul]
  exact (CStarRing.norm_coe_unitary A).le

end

end FTQCLean.AharonovBenOr.LevelReduction
