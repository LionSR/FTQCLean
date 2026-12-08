/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Niven
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Dense one-parameter groups of rotations

For a square matrix `A` with `A² = 1`, the matrices `R_A(θ) = cos θ · 1 - i sin θ · A` form a
one-parameter group: `R_A(θ) R_A(φ) = R_A(θ + φ)`. For `A` a Hermitian traceless unitary these
are the rotations about the axis `A` of the Bloch sphere. If a closed set of matrices that is
closed under multiplication contains `R_A(α)` and `R_A(-α)` for an angle `α` with `α / 2π`
irrational, then it contains every `R_A(θ)`: the multiples of `α` are dense modulo `2π`.

The second result is the irrationality used for the `T` gate: an angle `α` with
`cos α = cos (π/8) cos (π/4)` is not a rational multiple of `π`. If it were, `2 cos α` would be
an algebraic integer; but `(2 cos α)² - 1 = cos (π/4) = 1/√2`, whose square `1/2` is not an
integer.

Source: Nielsen and Chuang, Section 4.5.2 (the irrationality of the angle of eq. (4.75) and the
density of its multiples); Gottesman, Section 6.5, for the role of the `π/8` gate.

## Main definitions

* `Qubit.rotAxis A θ`: the matrix `cos θ · 1 - i sin θ · A`.

## Main statements

* `Qubit.rotAxis_add`: `R_A(θ) R_A(φ) = R_A(θ + φ)` when `A² = 1`.
* `Qubit.rotAxis_mem_of_irrational`: density of an irrational rotation.
* `Qubit.irrational_div_two_pi_of_cos_eq`: the irrationality of the angle of `T H T H T`.
-/

open Matrix

namespace Qubit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rotation `R_A(θ) = cos θ · 1 - i sin θ · A` about the axis `A` (Nielsen and Chuang,
eq. (4.8), for `A = n⃗ · σ⃗`). -/
noncomputable def rotAxis (A : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) - ((Real.sin θ : ℂ) * Complex.I) • A

omit [Fintype n] in
@[simp] theorem rotAxis_zero (A : Matrix n n ℂ) : rotAxis A 0 = 1 := by
  simp [rotAxis]

/-- The rotations about an axis `A` with `A² = 1` form a one-parameter group (Nielsen and Chuang,
Exercise 4.15 for the case of a common axis). -/
theorem rotAxis_add {A : Matrix n n ℂ} (hA : A * A = 1) (θ φ : ℝ) :
    rotAxis A θ * rotAxis A φ = rotAxis A (θ + φ) := by
  simp only [rotAxis, sub_mul, mul_sub, smul_mul_smul, Matrix.one_mul, Matrix.mul_one, hA,
    Real.cos_add, Real.sin_add]
  push_cast
  module_nf
  rw [Complex.I_sq]
  module

/-- Conjugating a rotation conjugates its axis. -/
theorem mul_rotAxis_mul {M N A : Matrix n n ℂ} (hMN : M * N = 1) (θ : ℝ) :
    M * rotAxis A θ * N = rotAxis (M * A * N) θ := by
  simp only [rotAxis, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hMN]

omit [Fintype n] in
/-- The rotation `R_A(θ)` is `2π`-periodic in `θ`. -/
theorem rotAxis_add_int_mul_two_pi (A : Matrix n n ℂ) (θ : ℝ) (k : ℤ) :
    rotAxis A (θ + k * (2 * Real.pi)) = rotAxis A θ := by
  simp only [rotAxis, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

omit [Fintype n] in
/-- The rotation `R_A(θ)` depends continuously on `θ`. -/
theorem continuous_rotAxis (A : Matrix n n ℂ) : Continuous (rotAxis A) := by
  unfold rotAxis
  fun_prop

/-- **Density of an irrational rotation.** A closed submonoid of matrices containing the
rotations `R_A(α)` and `R_A(-α)` about an axis `A` with `A² = 1`, with `α / 2π` irrational,
contains every rotation `R_A(θ)` about that axis (Nielsen and Chuang, Section 4.5.2, the
argument following eq. (4.75)). -/
theorem rotAxis_mem_of_irrational (K : Submonoid (Matrix n n ℂ))
    (hK : IsClosed (K : Set (Matrix n n ℂ)))
    {A : Matrix n n ℂ} (hA : A * A = 1) {α : ℝ} (hα : Irrational (α / (2 * Real.pi)))
    (hp : rotAxis A α ∈ K) (hm : rotAxis A (-α) ∈ K) (θ : ℝ) : rotAxis A θ ∈ K := by
  have hint : ∀ m : ℤ, rotAxis A (m * α) ∈ K := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      have := K.mul_mem ih hp
      rw [rotAxis_add hA] at this
      convert this using 2
      push_cast; ring
    | pred m ih =>
      have := K.mul_mem ih hm
      rw [rotAxis_add hA] at this
      convert this using 2
      push_cast; ring
  have hdense : Dense (AddSubgroup.closure {α, 2 * Real.pi} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hα
  have hsub : (AddSubgroup.closure {α, 2 * Real.pi} : Set ℝ) ⊆
      rotAxis A ⁻¹' (K : Set (Matrix n n ℂ)) := by
    intro x hx
    obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
    simp only [Set.mem_preimage, zsmul_eq_mul]
    rw [rotAxis_add_int_mul_two_pi]
    exact hint m
  have hcl : IsClosed (rotAxis A ⁻¹' (K : Set (Matrix n n ℂ))) := hK.preimage (continuous_rotAxis A)
  have := closure_minimal hsub hcl
  rw [hdense.closure_eq] at this
  exact this (Set.mem_univ θ)

/-- **Irrationality of the angle of `T H T H T`.** If `cos α = cos (π/8) cos (π/4)`, then
`α / 2π` is irrational (Nielsen and Chuang, Section 4.5.2, for the angle of eq. (4.75); Boykin,
Mor, Pulver, Roychowdhury and Vatan, 1999). -/
theorem irrational_div_two_pi_of_cos_eq {α : ℝ}
    (hα : Real.cos α = Real.cos (Real.pi / 8) * Real.cos (Real.pi / 4)) :
    Irrational (α / (2 * Real.pi)) := by
  rintro ⟨q, hq⟩
  have hαq : α = ((2 * q : ℚ) : ℝ) * Real.pi := by
    push_cast
    field_simp at hq
    linarith
  have hx : IsIntegral ℤ (2 * Real.cos α) := by
    rw [hαq]; exact Real.isIntegral_two_mul_cos_rat_mul_pi _
  have hr : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc : Real.cos (Real.pi / 8) ^ 2 = (1 + Real.cos (Real.pi / 4)) / 2 := by
    rw [Real.cos_sq, show 2 * (Real.pi / 8) = Real.pi / 4 by ring]; ring
  -- `(2 cos α)² - 1 = cos (π/4)`
  have hsq : (2 * Real.cos α) ^ 2 - 1 = Real.cos (Real.pi / 4) := by
    rw [hα, mul_pow, mul_pow, hc, hr]; ring
  have hr' : IsIntegral ℤ (Real.cos (Real.pi / 4)) := by
    rw [← hsq]; exact (hx.pow 2).sub isIntegral_one
  have hhalf : IsIntegral ℤ ((1 / 2 : ℚ) : ℝ) := by
    have := hr'.pow 2
    rw [hr] at this
    simpa using this
  obtain ⟨k, hk⟩ := (hhalf.mem_range_ratCast_iff).mp ⟨_, rfl⟩
  have hk' : (2 * k : ℝ) = 1 := by rw [hk]; push_cast; ring
  have : (2 * k : ℤ) = 1 := by exact_mod_cast hk'
  omega

end Qubit
