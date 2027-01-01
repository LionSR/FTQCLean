/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.IdentityBranch

/-!
# Output and environment support of rectangular Kraus maps

Any matrix fixing a channel's output on the identity fixes its Kraus
operators on the left. For an environment support matrix this becomes
a linear relation between the operators, independent of the Kraus
representation being minimal.
-/

open Finset Matrix
open scoped ComplexOrder

namespace KrausFamily

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k] (K : KrausFamily k m)

/-- Rectangular version of the support relation, including singular
outputs. The fixing operator can be non-Hermitian. -/
theorem support_mul_op {P : Matrix m m ℂ} (h : P * K.map 1 = K.map 1) (i : K.Index) :
    P * K.op i = K.op i := by
  classical
  let A := P - 1
  let L : KrausFamily m k := ⟨K.Index, fun j => (A * K.op j)ᴴ⟩
  have he : L.effect = 0 := by
    have hz : A * K.map 1 = 0 := by rw [show A = P - 1 from rfl, Matrix.sub_mul,
      Matrix.one_mul, h, sub_self]
    rw [← Matrix.zero_mul (Aᴴ), ← hz]
    simp only [effect, L, map_apply, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  have hl : L.op i = 0 := op_eq_zero_of_effect_eq_zero he i
  have hs := congrArg Matrix.conjTranspose hl
  simpa only [L, conjTranspose_conjTranspose, conjTranspose_zero, A, Matrix.sub_mul,
    Matrix.one_mul, sub_eq_zero] using hs

theorem sum_op_of_complementary {Q : Matrix K.Index K.Index ℂ}
    (h : Q * K.complementary 1 = K.complementary 1) (i : K.Index) :
    ∑ j, Q i j • K.op j = K.op i := by
  ext a b
  have hl : Q * K.complementaryFamily.map 1 = K.complementaryFamily.map 1 := by
    rwa [map_complementaryFamily]
  have he := K.complementaryFamily.support_mul_op hl a
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    complementaryFamily_op_apply] using congrFun (congrFun he i) b

/-- A compression of the environment produces an identity Kraus
combination for the transpose recovery. -/
theorem IsTP.sum_adjoint_mul_of_complementary {K : KrausFamily k m}
    (hK : K.IsTP) {Q : Matrix K.Index K.Index ℂ}
    (h : Q * K.complementary 1 = K.complementary 1) :
    ∑ i, ∑ j, Q i j • ((K.op i)ᴴ * K.op j) = (1 : Matrix k k ℂ) := by
  simp only [← Matrix.mul_smul, ← Matrix.mul_sum, K.sum_op_of_complementary h]
  exact isTP_iff_effect_eq_one.mp hK

end KrausFamily
