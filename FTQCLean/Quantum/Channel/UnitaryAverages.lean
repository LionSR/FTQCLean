/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Dephasing and depolarizing channels as averages of unitary rotations

Two decompositions of Gottesman's Chapter 1 that write a Pauli channel as "with some probability
nothing happens, otherwise a random unitary is applied".

**Dephasing as a random rotation** (eq. (1.13)). With `R_θ = diag(e^{-iθ}, e^{iθ})`,
`R_p(ρ) = (1 - 2p) ρ + (2p/π) ∫₀^π R_θ ρ R_θ† dθ`: the dephasing channel leaves the state alone
with probability `1 - 2p` and with probability `2p` randomizes the phase between `|0⟩` and
`|1⟩` completely. The integral is computed entrywise: the diagonal entries are invariant, and
the off-diagonal entries pick up `e^{∓2iθ}`, whose integral over `[0, π]` vanishes. Hence the
average `(1/π) ∫₀^π R_θ ρ R_θ† dθ` is the completely dephasing channel `R_{1/2}`.

**Depolarizing as a Haar average** (eq. (1.23)). The special unitary group `SU(n)` is made a
compact topological group, so it carries a Haar probability measure `haarSU`. For any finite
left-invariant measure `μ` on `SU(2)` the second moments are
`∫ U_{ac} conj(U_{bd}) dμ = δ_{ab} δ_{cd} μ(SU(2)) / 2`: invariance under the left translations
by `iZ` and `iX` kills the moments with `a ≠ b` and makes the two rows equal, and unitarity
fixes their sum. Consequently `∫ U ρ U† dμ = μ(SU(2)) tr(ρ) I / 2`, and

  `D_p(ρ) = (1 - 4p/3) ρ + (4p/3) ∫ U ρ U† dU`

for the Haar probability measure. The book writes the prefactor as `2p / (3π²)`, which is the
same statement for the Haar measure normalized to total mass `2π²`, the volume of the unit
three-sphere `SU(2) ≅ S³` (`map_depolarizingChannel_eq_haar_book`). The Haar measure here is
the genuine one on the compact group `SU(2)`; no finite design is substituted for it.

All integrals of matrices are taken entrywise (matrices carry no global norm in Mathlib).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 1.2, eq. (1.13) (dephasing channel) and eq. (1.23) (depolarizing channel).

## Main definitions

* `rotationTwirl ρ`: the uniform average `(1/π) ∫₀^π R_θ ρ R_θ† dθ`, entrywise.
* `Matrix.specialUnitaryGroup.haar`: the Haar probability measure on `SU(n)`; `haarVolume`: the
  Haar measure of `SU(2)` scaled to total mass `2π²`.
* `unitaryAverage μ ρ`: the average `∫ U ρ U† dμ(U)` over `SU(2)`, entrywise.

## Main statements

* `integral_rot_conj_apply`: `∫₀^π (R_θ ρ R_θ†)_{ab} dθ = π δ_{ab} ρ_{ab}`.
* `rotationTwirl_eq_dephasing_half`: the rotation average is the complete dephasing `R_{1/2}`.
* `map_dephasingChannel_eq_integral`, `map_dephasingChannel_eq_rotationTwirl`: eq. (1.13).
* `Matrix.specialUnitaryGroup.isCompact`: `SU(n)` is compact; with the instances
  `IsTopologicalGroup`, `CompactSpace` it is a compact group.
* `integral_entry_mul_star_entry`: the second moments of a left-invariant measure on `SU(2)`.
* `unitaryAverage_eq`: `∫ U ρ U† dμ = μ(SU(2)) tr(ρ) I/2` (unitary averages depolarize).
* `map_depolarizingChannel_eq_haar`: eq. (1.23) for the Haar probability measure.
* `map_depolarizingChannel_eq_haar_book`, `map_depolarizingChannel_eq_haarVolume`: eq. (1.23)
  with the book's constant `2p/(3π²)`.
-/

open Matrix MeasureTheory

/-! ### Dephasing as a uniform average of phase rotations (eq. (1.13)) -/

section Dephasing

theorem Qubit.rot_apply_zero_zero_eq_exp (θ : ℝ) :
    Qubit.rot θ 0 0 = Complex.exp (-(θ * Complex.I)) := by
  rw [Qubit.rot, diagonal_apply_eq, show (0 : F2).val + 1 = 1 from rfl, pow_one]
  ring_nf

theorem Qubit.rot_apply_one_one_eq_exp (θ : ℝ) :
    Qubit.rot θ 1 1 = Complex.exp (θ * Complex.I) := by
  rw [Qubit.rot, diagonal_apply_eq, show (1 : F2).val + 1 = 2 from rfl]
  ring_nf

private theorem star_exp_real_mul_I (x : ℝ) :
    star (Complex.exp (x * Complex.I)) = Complex.exp (-(x * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

private theorem star_exp_neg_real_mul_I (x : ℝ) :
    star (Complex.exp (-(x * Complex.I))) = Complex.exp (x * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  ring_nf

/-- Conjugation by the diagonal rotation `R_θ` multiplies the entry `(a, b)` by
`(R_θ)_{aa} conj((R_θ)_{bb})`. -/
theorem rot_conj_apply (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) a b =
      Qubit.rot θ a a * ρ a b * star (Qubit.rot θ b b) := by
  simp only [Qubit.rot, diagonal_conjTranspose, diagonal_mul, mul_diagonal, diagonal_apply_eq,
    Pi.star_apply]

/-- The entries of `R_θ ρ R_θ†`: the diagonal is unchanged and the off-diagonal entries rotate
with phases `e^{∓2iθ}`. -/
theorem rot_conj_apply_eq (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) 0 0 = ρ 0 0 ∧
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) 0 1 = ρ 0 1 * Complex.exp ((-2 * Complex.I) * θ) ∧
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) 1 0 = ρ 1 0 * Complex.exp ((2 * Complex.I) * θ) ∧
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) 1 1 = ρ 1 1 := by
  simp only [rot_conj_apply, Qubit.rot_apply_zero_zero_eq_exp, Qubit.rot_apply_one_one_eq_exp,
    star_exp_real_mul_I, star_exp_neg_real_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]
    ring_nf
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm]
    ring_nf
  · rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- `∫₀^π e^{c θ} dθ = 0` for `c = ±2i`. -/
private theorem integral_exp_two_I_mul (s : ℂ) (hs : s = 1 ∨ s = -1) :
    ∫ θ in (0 : ℝ)..Real.pi, Complex.exp ((s * 2 * Complex.I) * θ) = 0 := by
  have hc : s * 2 * Complex.I ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [Complex.I_ne_zero]
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have h1 : Complex.exp (s * 2 * Complex.I * Real.pi) = 1 := by
    rcases hs with rfl | rfl
    · rw [show (1 : ℂ) * 2 * Complex.I * Real.pi = 2 * Real.pi * Complex.I by ring,
        Complex.exp_two_pi_mul_I]
    · rw [show (-1 : ℂ) * 2 * Complex.I * Real.pi = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h1, sub_self, zero_div]

/-- **The uniform average of `R_θ ρ R_θ†` over `θ ∈ [0, π]`**, entrywise: the diagonal entries
survive, the off-diagonal entries average to zero. -/
theorem integral_rot_conj_apply (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    ∫ θ in (0 : ℝ)..Real.pi, (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) a b =
      if a = b then (Real.pi : ℂ) * ρ a b else 0 := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp_rw [fun θ => (rot_conj_apply_eq θ ρ).1]
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · simp_rw [fun θ => (rot_conj_apply_eq θ ρ).2.1]
    rw [intervalIntegral.integral_const_mul]
    have := integral_exp_two_I_mul (-1) (Or.inr rfl)
    simp only [neg_mul, one_mul] at this ⊢
    simp [this]
  · simp_rw [fun θ => (rot_conj_apply_eq θ ρ).2.2.1]
    rw [intervalIntegral.integral_const_mul]
    have := integral_exp_two_I_mul 1 (Or.inl rfl)
    simp only [one_mul] at this
    simp [this]
  · simp_rw [fun θ => (rot_conj_apply_eq θ ρ).2.2.2]
    simp [intervalIntegral.integral_const, Complex.real_smul]

/-- The uniform average `(1/π) ∫₀^π R_θ ρ R_θ† dθ` of the phase rotations, entrywise: the
channel that "completely randomizes the phase between `|0⟩` and `|1⟩`" (Gottesman, p. 13). -/
noncomputable def rotationTwirl (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
    (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) a b

theorem rotationTwirl_apply (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    rotationTwirl ρ a b = if a = b then ρ a b else 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [rotationTwirl, of_apply, integral_rot_conj_apply]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  · rw [mul_zero]

/-- The uniform phase randomization is the completely dephasing channel `R_{1/2}`. -/
theorem rotationTwirl_eq_dephasing_half (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    rotationTwirl ρ = (dephasingChannel (1 / 2)).map ρ := by
  ext a b
  rw [rotationTwirl_apply, map_dephasingChannel_half_apply]

/-- **Dephasing as a random phase rotation** (Gottesman, eq. (1.13), p. 12), in components:
`R_p(ρ) = (1 - 2p) ρ + (2p/π) ∫₀^π R_θ ρ R_θ† dθ`. -/
theorem map_dephasingChannel_eq_integral {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    (dephasingChannel p).map ρ a b =
      ((1 - 2 * p : ℝ) : ℂ) * ρ a b + ((2 * p / Real.pi : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, (Qubit.rot θ * ρ * (Qubit.rot θ)ᴴ) a b := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [map_dephasingChannel_apply hp hp1, integral_rot_conj_apply]
  split_ifs
  · push_cast
    field_simp
    ring
  · rw [mul_zero, add_zero]

/-- **Dephasing as a random phase rotation** (Gottesman, eq. (1.13), p. 12): the dephasing
channel does nothing with probability `1 - 2p` and randomizes the phase completely with
probability `2p`, `R_p(ρ) = (1 - 2p) ρ + 2p · (1/π) ∫₀^π R_θ ρ R_θ† dθ`. -/
theorem map_dephasingChannel_eq_rotationTwirl {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel p).map ρ =
      ((1 - 2 * p : ℝ) : ℂ) • ρ + ((2 * p : ℝ) : ℂ) • rotationTwirl ρ := by
  ext a b
  rw [map_dephasingChannel_apply hp hp1, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    rotationTwirl_apply, smul_eq_mul, smul_eq_mul]
  split_ifs
  · push_cast
    ring
  · rw [mul_zero, add_zero]

end Dephasing

/-! ### The special unitary group as a compact group -/

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem coe_inv (A : specialUnitaryGroup n ℂ) :
    ((A⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = star (A : Matrix n n ℂ) := by
  rw [← star_eq_inv]
  rfl

instance : ContinuousInv (specialUnitaryGroup n ℂ) where
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    have h : ((↑) ∘ fun A : specialUnitaryGroup n ℂ => A⁻¹) =
        fun A : specialUnitaryGroup n ℂ => star (A : Matrix n n ℂ) := by
      funext A
      exact coe_inv A
    rw [h]
    exact continuous_subtypeVal.star

instance : IsTopologicalGroup (specialUnitaryGroup n ℂ) where

/-- `SU(n)` is closed in the matrices: it is cut out by `U U† = U† U = 1` and `det U = 1`. -/
theorem isClosed : IsClosed (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have h : (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) =
      (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) ∩ (fun A : Matrix n n ℂ => A.det) ⁻¹' {1} := by
    ext A
    exact mem_specialUnitaryGroup_iff
  rw [h]
  exact isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- **`SU(n)` is compact**: it is closed, and the entries of a unitary matrix are bounded by
`1`. -/
theorem isCompact : IsCompact (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset isClosed fun A hA i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 hA).1 i j

instance : CompactSpace (specialUnitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.1 isCompact

/-- The Haar probability measure on the compact group `SU(n)`. -/
noncomputable def haar : Measure (specialUnitaryGroup n ℂ) :=
  Measure.haarMeasure ⊤

instance : (haar : Measure (specialUnitaryGroup n ℂ)).IsMulLeftInvariant :=
  Measure.isMulLeftInvariant_haarMeasure _

instance : IsProbabilityMeasure (haar : Measure (specialUnitaryGroup n ℂ)) :=
  ⟨by
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      (specialUnitaryGroup n ℂ)))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- The entries of an element of `SU(n)` are continuous functions on `SU(n)`. -/
theorem continuous_entry (a c : n) :
    Continuous fun U : specialUnitaryGroup n ℂ => (U : Matrix n n ℂ) a c :=
  continuous_subtypeVal.matrix_elem a c

end Matrix.specialUnitaryGroup

/-! ### Unitary averages over `SU(2)` and the depolarizing channel (eq. (1.23)) -/

section HaarAverage

open Matrix.specialUnitaryGroup

/-- The element `iZ = diag(i, -i)` of `SU(2)`. -/
noncomputable def suIZ : specialUnitaryGroup (ZMod 2) ℂ :=
  ⟨Complex.I • pauliZ, by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose]
      refine qubit_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, F2.sum_univ_two]
    · refine (det_fin_two _).trans ?_
      change (Complex.I • pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ) 0 0 *
          (Complex.I • pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ) 1 1 -
        (Complex.I • pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 *
          (Complex.I • pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 1
      simp⟩

/-- The element `iX = [[0, i], [i, 0]]` of `SU(2)`. -/
noncomputable def suIX : specialUnitaryGroup (ZMod 2) ℂ :=
  ⟨Complex.I • pauliX, by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose]
      refine qubit_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, F2.sum_univ_two]
    · refine (det_fin_two _).trans ?_
      change (Complex.I • pauliX : Matrix (ZMod 2) (ZMod 2) ℂ) 0 0 *
          (Complex.I • pauliX : Matrix (ZMod 2) (ZMod 2) ℂ) 1 1 -
        (Complex.I • pauliX : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 *
          (Complex.I • pauliX : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 1
      simp⟩

private theorem suIZ_mul_apply (U : specialUnitaryGroup (ZMod 2) ℂ) (c : ZMod 2) :
    ((suIZ * U : specialUnitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c =
      Complex.I * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c ∧
    ((suIZ * U : specialUnitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c =
      -Complex.I * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c := by
  simp [suIZ, Matrix.mul_apply, F2.sum_univ_two]

private theorem suIX_mul_apply (U : specialUnitaryGroup (ZMod 2) ℂ) (c : ZMod 2) :
    ((suIX * U : specialUnitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c =
      Complex.I * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c ∧
    ((suIX * U : specialUnitaryGroup (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c =
      Complex.I * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c := by
  simp [suIX, Matrix.mul_apply, F2.sum_univ_two]

variable (μ : Measure (specialUnitaryGroup (ZMod 2) ℂ)) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant]

/-- The second-moment integrand `U ↦ U_{ac} conj(U_{bd})`. -/
private noncomputable def moment (a b c d : ZMod 2) (U : specialUnitaryGroup (ZMod 2) ℂ) : ℂ :=
  (U : Matrix (ZMod 2) (ZMod 2) ℂ) a c * star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) b d)

omit [μ.IsMulLeftInvariant] in
private theorem integrable_moment (a b c d : ZMod 2) : Integrable (moment a b c d) μ :=
  ((continuous_entry a c).mul (continuous_entry b d).star).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure μ] in
private theorem integral_moment_of_ne (c d : ZMod 2) :
    ∫ U, moment 0 1 c d U ∂μ = 0 ∧ ∫ U, moment 1 0 c d U ∂μ = 0 := by
  have key : ∀ a b : ZMod 2, a ≠ b →
      (fun U => moment a b c d (suIZ * U)) = fun U => -moment a b c d U := by
    intro a b hab
    funext U
    obtain ⟨h0, h1⟩ := suIZ_mul_apply U c
    obtain ⟨h0', h1'⟩ := suIZ_mul_apply U d
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · exact absurd rfl hab
    · simp only [moment, h0, h1']
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp only [moment, h1, h0']
      simp only [star_mul', Complex.star_def, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    · exact absurd rfl hab
  have hz : ∀ a b : ZMod 2, a ≠ b → ∫ U, moment a b c d U ∂μ = 0 := by
    intro a b hab
    have h := integral_mul_left_eq_self (μ := μ) (moment a b c d) suIZ
    rw [key a b hab, integral_neg] at h
    exact CharZero.eq_neg_self_iff.1 h.symm
  exact ⟨hz 0 1 (by decide), hz 1 0 (by decide)⟩

omit [IsFiniteMeasure μ] in
private theorem integral_moment_diag (c d : ZMod 2) :
    ∫ U, moment 0 0 c d U ∂μ = ∫ U, moment 1 1 c d U ∂μ := by
  have h := integral_mul_left_eq_self (μ := μ) (moment 0 0 c d) suIX
  have key : (fun U => moment 0 0 c d (suIX * U)) = fun U => moment 1 1 c d U := by
    funext U
    simp only [moment, (suIX_mul_apply U c).1, (suIX_mul_apply U d).1, star_mul',
      Complex.star_def, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [key] at h
  exact h.symm

omit [μ.IsMulLeftInvariant] in
private theorem integral_moment_add (c d : ZMod 2) :
    ∫ U, moment 0 0 c d U ∂μ + ∫ U, moment 1 1 c d U ∂μ =
      if c = d then (μ.real Set.univ : ℂ) else 0 := by
  rw [← integral_add (integrable_moment μ 0 0 c d) (integrable_moment μ 1 1 c d)]
  have key : (fun U => moment 0 0 c d U + moment 1 1 c d U) =
      fun _ => if c = d then (1 : ℂ) else 0 := by
    funext U
    have hU : star (U : Matrix (ZMod 2) (ZMod 2) ℂ) * (U : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 :=
      mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 U.property).1
    have h := congrFun (congrFun hU d) c
    rw [Matrix.mul_apply, F2.sum_univ_two, Matrix.one_apply] at h
    simp only [star_apply] at h
    simp only [moment]
    rw [show (U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c * star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 d) +
        (U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c * star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 d) =
        star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 d) * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 0 c +
        star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 d) * (U : Matrix (ZMod 2) (ZMod 2) ℂ) 1 c by
      ring, h]
    by_cases hcd : c = d
    · simp [hcd]
    · simp [hcd, Ne.symm hcd]
  rw [key, integral_const, Complex.real_smul]
  split_ifs <;> simp

/-- **The second moments of a left-invariant measure on `SU(2)`**:
`∫ U_{ac} conj(U_{bd}) dμ(U) = δ_{ab} δ_{cd} μ(SU(2)) / 2`. Only the invariance under the left
translations by `iZ` and `iX` and the unitarity of `U` enter. -/
theorem integral_entry_mul_star_entry (a b c d : ZMod 2) :
    ∫ U, (U : Matrix (ZMod 2) (ZMod 2) ℂ) a c * star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) b d) ∂μ =
      if a = b ∧ c = d then (μ.real Set.univ : ℂ) / 2 else 0 := by
  change ∫ U, moment a b c d U ∂μ = _
  have hdiag : ∀ a : ZMod 2, ∫ U, moment a a c d U ∂μ =
      if c = d then (μ.real Set.univ : ℂ) / 2 else 0 := by
    have h1 := integral_moment_diag μ c d
    have h2 := integral_moment_add μ c d
    have h0 : ∫ U, moment 0 0 c d U ∂μ = if c = d then (μ.real Set.univ : ℂ) / 2 else 0 := by
      rw [← h1] at h2
      split_ifs at h2 ⊢ <;> linear_combination h2 / 2
    intro a
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · exact h0
    · rw [← h1, h0]
  obtain ⟨h01, h10⟩ := integral_moment_of_ne μ c d
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [hdiag]; simp
  · rw [h01]; simp
  · rw [h10]; simp
  · rw [hdiag]; simp

/-- The average `∫ U ρ U† dμ(U)` over `SU(2)` of the conjugates of a qubit operator, entrywise. -/
noncomputable def unitaryAverage (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => ∫ U, ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * ρ *
    (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) a b ∂μ

/-- **A unitarily invariant average depolarizes completely**: for every finite left-invariant
measure `μ` on `SU(2)`, `∫ U ρ U† dμ(U) = μ(SU(2)) tr(ρ) I / 2`. -/
theorem unitaryAverage_eq (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    unitaryAverage μ ρ = ((μ.real Set.univ : ℂ) * (ρ.trace / 2)) • (1 : Matrix _ _ ℂ) := by
  have hexp : ∀ (a b : ZMod 2) (U : specialUnitaryGroup (ZMod 2) ℂ),
      ((U : Matrix (ZMod 2) (ZMod 2) ℂ) * ρ * (U : Matrix (ZMod 2) (ZMod 2) ℂ)ᴴ) a b =
        ∑ c, ∑ d, ρ c d * moment a b c d U := by
    intro a b U
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, moment]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  ext a b
  rw [unitaryAverage, of_apply]
  simp_rw [hexp a b]
  have hint : ∫ U, ∑ c, ∑ d, ρ c d * moment a b c d U ∂μ =
      ∑ c, ∑ d, ρ c d * ∫ U, moment a b c d U ∂μ := by
    rw [integral_finsetSum (f := fun c U => ∑ d, ρ c d * moment a b c d U) _
      fun c _ => integrable_finsetSum _ fun d _ => (integrable_moment μ a b c d).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_finsetSum (f := fun d U => ρ c d * moment a b c d U) _
      fun d _ => (integrable_moment μ a b c d).const_mul _]
    exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _
  rw [hint]
  change ∑ c, ∑ d, ρ c d * ∫ U, (U : Matrix (ZMod 2) (ZMod 2) ℂ) a c *
    star ((U : Matrix (ZMod 2) (ZMod 2) ℂ) b d) ∂μ = _
  simp_rw [integral_entry_mul_star_entry]
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, trace, F2.sum_univ_two, F2.sum_univ_two,
      F2.sum_univ_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [F2.sum_univ_two] <;> ring

/-- **The depolarizing channel as a Haar average** (Gottesman, eq. (1.23), p. 15), with the Haar
probability measure on `SU(2)`: `D_p(ρ) = (1 - 4p/3) ρ + (4p/3) ∫ U ρ U† dU`. -/
theorem map_depolarizingChannel_eq_haar {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((4 * p / 3 : ℝ) : ℂ) • unitaryAverage haar ρ := by
  rw [map_depolarizingChannel' hp hp1, unitaryAverage_eq, probReal_univ, Complex.ofReal_one,
    one_mul, smul_smul]

/-- **The depolarizing channel as a Haar average, with the book's constant** (Gottesman,
eq. (1.23), p. 15): for a left-invariant measure on `SU(2)` of total mass `2π²` (the volume of
the unit three-sphere `SU(2) ≅ S³`, which is the normalization the book's prefactor presumes),
`D_p(ρ) = (1 - 4p/3) ρ + (2p / (3π²)) ∫ U ρ U† dU`. -/
theorem map_depolarizingChannel_eq_haar_book {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hμ : μ.real Set.univ = 2 * Real.pi ^ 2) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((2 * p / (3 * Real.pi ^ 2) : ℝ) : ℂ) •
        unitaryAverage μ ρ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [map_depolarizingChannel' hp hp1, unitaryAverage_eq, hμ, smul_smul]
  congr 2
  push_cast
  field_simp
  ring

/-- The Haar measure of `SU(2)` scaled to total mass `2π²`, the measure of the book's
eq. (1.23). -/
noncomputable def haarVolume : Measure (specialUnitaryGroup (ZMod 2) ℂ) :=
  ENNReal.ofReal (2 * Real.pi ^ 2) • haar

instance : IsFiniteMeasure haarVolume :=
  ⟨by simp [haarVolume, ENNReal.mul_lt_top]⟩

instance : haarVolume.IsMulLeftInvariant := by
  unfold haarVolume
  infer_instance

theorem haarVolume_real_univ : haarVolume.real Set.univ = 2 * Real.pi ^ 2 := by
  rw [haarVolume, measureReal_ennreal_smul_apply, probReal_univ, mul_one,
    ENNReal.toReal_ofReal (by positivity)]

/-- Eq. (1.23) verbatim, for the Haar measure of total mass `2π²`. -/
theorem map_depolarizingChannel_eq_haarVolume {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((2 * p / (3 * Real.pi ^ 2) : ℝ) : ℂ) •
        unitaryAverage haarVolume ρ :=
  map_depolarizingChannel_eq_haar_book haarVolume hp hp1 haarVolume_real_univ ρ

end HaarAverage
