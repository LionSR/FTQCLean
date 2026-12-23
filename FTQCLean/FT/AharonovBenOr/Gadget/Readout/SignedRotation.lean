/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedChannel
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# An exact signed comparison for coherent rotations

For any skew-adjoint unitary J, rotate by aI + bJ with
a² + b² = 1 and 0 ≤ b ≤ 1. The channel difference from the identity
is exactly b times a difference of two other unitary channels.
Both comparison channels are constructed, including the endpoints.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.SignedClock

noncomputable section

structure Turn where
  sine : ℝ
  nonneg : 0 ≤ sine
  le_one : sine ≤ 1

structure Axis (X : Type) [Fintype X] [DecidableEq X] where
  J : Matrix X X ℂ
  skew : Jᴴ = -J
  unitary : Jᴴ * J = 1

def quarter : Matrix Bool Bool ℂ := Matrix.of fun i j =>
  if i = j then 0 else if i then 1 else -1

def bitAxis : Axis Bool where
  J := quarter
  skew := by
    ext x y
    cases x <;> cases y <;> simp [quarter]
  unitary := by
    ext x y
    cases x <;> cases y <;> simp [quarter, Matrix.mul_apply]

def siteAxis {I : Type} [Fintype I] [DecidableEq I] (i : I) : Axis (I → Bool) where
  J := ManyBody.placeAt (X := fun _ : I => Bool) i bitAxis.J
  skew := by
    rw [← ManyBody.placeAt_conjTranspose, bitAxis.skew, ManyBody.placeAt_neg]
  unitary := by
    rw [← ManyBody.placeAt_conjTranspose, ← ManyBody.placeAt_mul, bitAxis.unitary,
      ManyBody.placeAt_one]

namespace Turn

variable (q : Turn)

def c : ℝ := Real.sqrt ((1 - q.sine) / 2)
def d : ℝ := Real.sqrt ((1 + q.sine) / 2)
def cosine : ℝ := 2 * q.c * q.d

theorem sq_c : q.c ^ 2 = (1 - q.sine) / 2 :=
  Real.sq_sqrt (by linarith [q.le_one])

theorem sq_d : q.d ^ 2 = (1 + q.sine) / 2 :=
  Real.sq_sqrt (by linarith [q.nonneg])

theorem circle : q.cosine ^ 2 + q.sine ^ 2 = 1 := by
  rw [cosine, mul_pow, mul_pow, sq_c, sq_d]
  ring

def x : Mode → ℝ
  | .ideal => 1
  | .actual => q.cosine
  | .plus => q.c
  | .minus => q.d

def y : Mode → ℝ
  | .ideal => 0
  | .actual => q.sine
  | .plus => q.d
  | .minus => -q.c

theorem pair (u : Mode) : q.x u ^ 2 + q.y u ^ 2 = 1 := by
  cases u
  · norm_num [x, y]
  · exact q.circle
  · rw [x, y, sq_c, sq_d]; ring
  · rw [x, y, neg_sq, sq_c, sq_d]; ring

variable {X : Type} [Fintype X] [DecidableEq X] (a : Axis X)

def rotation (u : Mode) : Matrix X X ℂ := (q.x u : ℂ) • (1 : Matrix X X ℂ) +
  (q.y u : ℂ) • a.J

@[simp] theorem ideal : q.rotation a .ideal = 1 := by simp [rotation, x, y]

theorem isometry (u : Mode) : (q.rotation a u)ᴴ * q.rotation a u = 1 := by
  have hh : (q.x u : ℂ) ^ 2 + (q.y u : ℂ) ^ 2 = 1 := by exact_mod_cast q.pair u
  unfold rotation
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, a.unitary,
    smul_smul]
  rw [a.skew, smul_neg]
  rw [mul_comm (q.y u : ℂ) (q.x u : ℂ)]
  rw [← sq, ← sq, add_add_add_comm, add_assoc,
    ← add_assoc (((q.x u : ℂ) * q.y u) • a.J), add_neg_cancel, zero_add,
    ← add_smul, hh, one_smul]

def channel (u : Mode) := KrausFamily.single (q.rotation a u)

theorem tp (u : Mode) : (q.channel a u).IsTP := by
  rw [channel, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, isometry]

private theorem bilinear (w z w' z' : ℂ) :
    let b (u : Mode) := ((q.x u : ℂ) * w + q.y u * z) * ((q.x u : ℂ) * w' + q.y u * z')
    b .actual - b .ideal = (q.sine : ℂ) * (b .plus - b .minus) := by
  have ha : (q.cosine : ℂ) ^ 2 + (q.sine : ℂ) ^ 2 = 1 := by exact_mod_cast q.circle
  have hc : (q.c : ℂ) ^ 2 = (1 - q.sine) / 2 := by exact_mod_cast q.sq_c
  have hd : (q.d : ℂ) ^ 2 = (1 + q.sine) / 2 := by exact_mod_cast q.sq_d
  have hx : (q.cosine : ℂ) = 2 * q.c * q.d := by simp [cosine]
  simp only [x, y, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
  linear_combination w * w' * ha -
    (q.sine : ℂ) * (w * w' - z * z') * hc +
    (q.sine : ℂ) * (w * w' - z * z') * hd +
    (q.sine : ℂ) * (w * z' + w' * z) * hx

theorem response : Response True q.sine (q.channel a) := by
  intro i j k l
  refine ⟨?_, fun h => (h trivial).elim⟩
  have hh (t : Mode) : (q.channel a t).map (Matrix.single i j 1) k l =
      q.rotation a t k i * star (q.rotation a t l j) := by
    rw [KrausFamily.map_matrixUnit_apply]
    exact Fintype.sum_unique (ι := Unit) _
  simp only [hh, rotation, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  exact q.bilinear ((1 : Matrix X X ℂ) k i) (a.J k i)
    (star ((1 : Matrix X X ℂ) l j)) (star (a.J l j))

end Turn

end

end FTQCLean.AharonovBenOr.SignedClock
