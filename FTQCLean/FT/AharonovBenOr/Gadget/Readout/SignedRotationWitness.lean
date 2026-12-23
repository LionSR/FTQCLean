/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedRotation

/-!
# Negative control for the signed model

For any positive rotation amplitude the physical one-bit channel
cannot be a mixture with any positive weight on the identity. Test
the output on the zero basis state against a vector perpendicular to
the rotated ket. Every extra Kraus contribution is positive on it.
-/

open Matrix Finset
open scoped ComplexOrder

namespace FTQCLean.AharonovBenOr.SignedClock.Turn

noncomputable section

variable (q : Turn)

def witness (i : Bool) : ℂ := if i then q.cosine else -q.sine

def test (ρ : Matrix Bool Bool ℂ) : ℝ := (star q.witness ⬝ᵥ (ρ *ᵥ q.witness)).re

def ground : Matrix Bool Bool ℂ := Matrix.single false false 1

theorem test_ground : q.test ground = q.sine ^ 2 := by
  simp [test, witness, ground, Matrix.single_apply, Matrix.mulVec, dotProduct,
    Complex.mul_re]
  ring

theorem test_rotated : q.test ((q.channel bitAxis .actual).map ground) = 0 := by
  have he : star q.witness ⬝ᵥ ((q.channel bitAxis .actual).map ground *ᵥ q.witness) = 0 := by
    simp [channel, KrausFamily.map_single, witness, ground, Matrix.single_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, rotation, x, y,
      bitAxis, quarter, Matrix.one_apply]
    ring
  rw [test, he, Complex.zero_re]

theorem test_nonnegative (K : KrausFamily Bool Bool) : 0 ≤ q.test (K.map ground) := by
  have hg : ground.PosSemidef := by
    have h := Matrix.posSemidef_vecMulVec_self_star (Pi.single false (1 : ℂ) : Bool → ℂ)
    have he : ground = Matrix.vecMulVec (Pi.single false (1 : ℂ) : Bool → ℂ)
        (star (Pi.single false (1 : ℂ) : Bool → ℂ)) := by
      ext i j
      cases i <;> cases j <;> simp [ground, Matrix.vecMulVec]
    exact he.symm ▸ h
  exact ((K.map_posSemidef hg).dotProduct_mulVec_nonneg q.witness).1

theorem test_affine (ρ σ : Matrix Bool Bool ℂ) (a b : ℝ) :
    q.test ((a : ℂ) • ρ + (b : ℂ) • σ) = a * q.test ρ + b * q.test σ := by
  simp only [test, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- There is no positive stochastic interpretation with physical
fault rate below one, even allowing an arbitrary CPTP replacement. -/
theorem not_stochastic (hq : 0 < q.sine) {η : ℝ} (hη : 0 ≤ η) (h₁ : η < 1)
    (K : KrausFamily Bool Bool) :
    ¬∀ ρ, (q.channel bitAxis .actual).map ρ =
      ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • K.map ρ := by
  intro h
  have he := q.test_rotated
  rw [h ground, test_affine, test_ground] at he
  have hp := mul_pos (sub_pos.mpr h₁) (pow_pos hq 2)
  exact (ne_of_gt (add_pos_of_pos_of_nonneg hp (mul_nonneg hη (q.test_nonnegative K)))) he

end

end FTQCLean.AharonovBenOr.SignedClock.Turn
