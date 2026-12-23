/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators

/-!
# Relative phases from one diagonal gate

A single-coordinate phase may affect many basis states.
Swapping one affected and one unaffected state, then
undoing the gate, isolates a relative phase on just two states.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

def RelativePhases (K : Subgroup Un) : Prop :=
  ∃ z : ℂ, z.im ≠ 0 ∧ ∀ u v : N, u ≠ v → ∃ D ∈ K, ∃ d : N → ℂ,
    (D : Mat) = diagonal d ∧ d u = z ∧ ∀ i, i ≠ u → i ≠ v → d i = 1

theorem move_diag (e : Equiv.Perm N) (D : Un) {d : N → ℂ} (hd : (D : Mat) = diagonal d) :
    ((permutation e * D * (permutation e)⁻¹ : Un) : Mat) = diagonal (d ∘ e.symm) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv']
  ext i j
  rw [permute_entry, hd]
  simp [diagonal_apply]

theorem relative_phases_of_nonreal {z : ℂ} (hz : z.im ≠ 0)
    (hp : AllPerm K) {D : Un} (hm : D ∈ K) {d : N → ℂ}
    (hd : (D : Mat) = diagonal d) {a b : N} (hab : a ≠ b)
    (ha : d a = z) (hb : d b = 1) : RelativePhases K := by
  let s := Equiv.swap a b
  let T := permutation s
  let R := D * (T * D⁻¹ * T⁻¹)
  have hr : R ∈ K := K.mul_mem hm (K.mul_mem (K.mul_mem (hp s) (K.inv_mem hm))
    (K.inv_mem (hp s)))
  let r := fun i => d i * star (d (s.symm i))
  have hd' : ((D⁻¹ : Un) : Mat) = diagonal (star d) := by
    rw [coe_inv', hd, Matrix.diagonal_conjTranspose]
  have he : (R : Mat) = diagonal r := by
    rw [show R = D * (permutation s * D⁻¹ * (permutation s)⁻¹) from rfl, Submonoid.coe_mul,
      hd, move_diag s _ hd', Matrix.diagonal_mul_diagonal]
    rfl
  have hnorm (i : N) : d i * star (d i) = 1 := by
    have eq := mul_conjTranspose_self' D.property
    rw [hd, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at eq
    simpa using congrArg (fun X : Mat => X i i) eq
  refine ⟨z, hz, ?_⟩
  intro u v huv
  obtain ⟨e, rfl, rfl⟩ := ordered_pair hab huv
  refine ⟨permutation e * R * (permutation e)⁻¹,
    K.mul_mem (K.mul_mem (hp e) hr) (K.inv_mem (hp e)), _, move_diag e R he, ?_, ?_⟩
  · simp [r, s, ha, hb]
  intro i hi hj
  have hi' : e.symm i ≠ a := by simpa [Equiv.symm_apply_eq] using hi
  have hj' : e.symm i ≠ b := by simpa [Equiv.symm_apply_eq] using hj
  simpa [r, s, Equiv.swap_apply_of_ne_of_ne hi' hj'] using hnorm (e.symm i)

theorem relative_phases (hp : AllPerm K) {D : Un} (hm : D ∈ K) {d : N → ℂ}
    (hd : (D : Mat) = diagonal d) {a b : N} (hab : a ≠ b)
    (ha : d a = Complex.I) (hb : d b = 1) : RelativePhases K :=
  relative_phases_of_nonreal (z := Complex.I) (by simp) hp hm hd hab ha hb

end

end FTQCLean.AharonovBenOr.PolynomialDensity
