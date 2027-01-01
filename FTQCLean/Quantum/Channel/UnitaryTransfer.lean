/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.InstrumentTest
import QICLean.Channel.Schwarz.Basic

/-!
# Unitary transfer and motion of Choi lines

A unitary with a unitary pullback intertwines every refined Kraus operator
of a channel. This follows from equality in Kadison–Schwarz.
-/

open Matrix Finset

namespace KrausFamily

variable {ι : Type} [Fintype ι]

local notation "M" => Matrix ι ι ℂ

theorem hsPair_twoSided (P R X Y : M) :
    hsPair (twoSided P R X) Y = hsPair X (twoSided Pᴴ Rᴴ Y) := by
  simp only [hsPair, twoSided_apply, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc]

theorem hsPair_twoSided_both (P Q R S X Y : M) :
    hsPair (twoSided P R X) (twoSided Q S Y) =
      hsPair X (twoSided (Pᴴ * Q) (Rᴴ * S) Y) := by
  rw [hsPair_twoSided, twoSided_mul, AddMonoidHom.comp_apply]

theorem sum_hsPair_twoSided (K : KrausFamily ι ι) (P Q R S : M) :
    (∑ i, hsPair (twoSided P R (K.op i)) (twoSided Q S (K.op i))) =
      K.transfer (Pᴴ * Q) (Rᴴ * S) := by
  simp only [hsPair_twoSided_both, transfer_eq_coefficient, Matrix.IsHSReflection.coefficient]

variable [DecidableEq ι] {K : KrausFamily ι ι} {P R : Matrix ι ι ℂ}

theorem hsPair_twoSided_unitary (hp : P ∈ unitaryGroup ι ℂ) (hr : R ∈ unitaryGroup ι ℂ)
    (X Y : M) : hsPair (twoSided P R X) (twoSided P R Y) = hsPair X Y := by
  have hp' : Pᴴ * P = 1 := mem_unitaryGroup_iff'.mp hp
  have hr' : Rᴴ * R = 1 := mem_unitaryGroup_iff'.mp hr
  rw [hsPair_twoSided_both, hp', hr', twoSided_apply, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one]

theorem IsTP.adjoint_one (h : K.IsTP) : K.adjoint.map 1 = 1 := by
  simp only [map_apply, adjoint, Matrix.mul_one, conjTranspose_conjTranspose]
  exact h

/-- A unitary whose adjoint image is unitary fixes every Choi vector
under the corresponding two-sided action. -/
theorem IsTP.fixed_of_unitary (h : K.IsTP) (hp : P ∈ unitaryGroup ι ℂ)
    (hr : K.adjoint.map P ∈ unitaryGroup ι ℂ) (i : K.Index) :
    twoSided P (K.adjoint.map P) (K.op i) = K.op i := by
  have hu : Kraus.IsUnital K.adjoint.op := by
    simp only [Kraus.IsUnital, adjoint, conjTranspose_conjTranspose]
    exact h
  have he : K.adjoint.map (Pᴴ * P) = (K.adjoint.map P)ᴴ * K.adjoint.map P := by
    rw [show Pᴴ * P = 1 from mem_unitaryGroup_iff'.mp hp, h.adjoint_one]
    exact (mem_unitaryGroup_iff'.mp hr).symm
  have hi := Kraus.kraus_commute_of_ks_equality K.adjoint.op hu P he i
  change P * ((K.op i)ᴴ)ᴴ = ((K.op i)ᴴ)ᴴ * K.adjoint.map P at hi
  rw [conjTranspose_conjTranspose] at hi
  rw [twoSided_apply, hi, Matrix.mul_assoc, show K.adjoint.map P * (K.adjoint.map P)ᴴ = 1 from
    mem_unitaryGroup_iff.mp hr, Matrix.mul_one]

/-- Right multiplicativity at an observable with a unitary pullback. -/
theorem IsTP.adjoint_mul_of_unitary (h : K.IsTP) (hp : P ∈ unitaryGroup ι ℂ)
    (hr : K.adjoint.map P ∈ unitaryGroup ι ℂ) (Q : M) :
    K.adjoint.map (Q * P) = K.adjoint.map Q * K.adjoint.map P := by
  rw [map_apply, map_apply K.adjoint Q, Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrArg (· * K.adjoint.map P) (h.fixed_of_unitary hp hr i)
  rw [twoSided_apply, Matrix.mul_assoc _ (K.adjoint.map P)ᴴ,
    show (K.adjoint.map P)ᴴ * K.adjoint.map P = 1 from mem_unitaryGroup_iff'.mp hr,
    Matrix.mul_one] at hi
  change (K.op i)ᴴ * (Q * P) * ((K.op i)ᴴ)ᴴ = (K.op i)ᴴ * Q * ((K.op i)ᴴ)ᴴ * _
  simp only [conjTranspose_conjTranspose, Matrix.mul_assoc, hi]

end KrausFamily
