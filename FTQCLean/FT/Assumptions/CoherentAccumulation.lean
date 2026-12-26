/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.FT.Assumptions.NonMarkovian
import FTQCLean.Quantum.Channel.Twirling

/-!
# How coherent errors accumulate

The threshold theorem for non-Markovian noise bounds the amplitude of an error, the theorem for
stochastic noise its probability. Gottesman gives reasons why coherent errors nevertheless
accumulate less than the worst case. This file proves the precise statements behind them.

* `T` equal rotations add up to one rotation by `T` times the angle, so that the probability of
  an error grows like `T ^ 2`; with independent random signs it grows only like `T`.
* A Hadamard gate between two equal `Z` rotations makes the total error smaller than for two
  rotations about the same axis.
* If the type of each error is adapted to the circuit, all errors add up coherently.
* Fault paths with different error syndromes do not interfere after the syndrome is measured.
* A random Pauli operator before each Clifford gate, compensated after it, makes the noise of the
  gate a Pauli channel.

## Main statements

* `Coherent.rotation_pow`, `Coherent.four_div_pi_sq_mul_le_sin_sq`: coherent accumulation.
* `Coherent.iterate_randomSignStep`, `Coherent.one_sub_cos_pow_div_two_le`: rotations with random
  signs.
* `Coherent.sum_norm_sq_sum_signs`: vectors with random signs add up in the square of the norm.
* `Coherent.rotationZ_mul_hadamard_mul_rotationZ`, `Coherent.rotation_sub_one_sq`,
  `Coherent.rotation_mul_rotation_sub_one_sq`: rotations about different axes.
* `Coherent.adaptedRun_eq`: errors adapted to the circuit add up coherently.
* `Coherent.sum_projection_conj_eq`, `Coherent.sum_projection_conj_eq_of_injective`: the syndrome
  measurement decoheres fault paths with different syndromes.
* `HermitianErrorBasis.average_compensated_gate_eq`: Pauli twirling of the noise of a gate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.4, pp. 316-317.
-/

open Finset Matrix

namespace Coherent

section Accumulation

variable {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}

/-- **Equal coherent errors add up** (Gottesman, Section 15.8.4, p. 317): `T` rotations about the
same axis by the angle `θ` are one rotation by `T θ`. The amplitude of the error is
`sin (T θ)`, about `T θ` (`four_div_pi_sq_mul_le_sin_sq`). For arbitrary errors `T` times the
amplitude of one error is an upper bound (`norm_list_prod_sub_one_le`). -/
theorem rotation_pow (hP : P * P = 1) (θ : ℝ) (T : ℕ) :
    rotation P θ ^ T = rotation P (T * θ) := by
  induction T with
  | zero => simp [rotation_zero]
  | succ T ih =>
    rw [pow_succ, ih, rotation_mul_rotation hP]
    congr 1
    push_cast
    ring

/-- The probability `sin² (T θ)` of an error after `T` coherent rotations grows like `T ^ 2`, as
long as the total angle is at most `π / 2`. -/
theorem four_div_pi_sq_mul_le_sin_sq {θ : ℝ} {T : ℕ} (h0 : 0 ≤ θ) (h1 : T * θ ≤ Real.pi / 2) :
    4 / Real.pi ^ 2 * (T ^ 2 * θ ^ 2) ≤ Real.sin (T * θ) ^ 2 := by
  have h := Real.mul_le_sin (by positivity : 0 ≤ (T : ℝ) * θ) h1
  calc 4 / Real.pi ^ 2 * (T ^ 2 * θ ^ 2) = (2 / Real.pi * (T * θ)) ^ 2 := by
        field_simp
        ring
    _ ≤ Real.sin (T * θ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2

/-- The average over the sign of one rotation about `P` by the angle `± θ`. -/
noncomputable def randomSignStep (P : Matrix n n ℂ) (θ : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (2⁻¹ : ℂ) • (rotation P θ * ρ * (rotation P θ)ᴴ + rotation P (-θ) * ρ * (rotation P (-θ))ᴴ)

/-- **Rotations with independent random signs** (Gottesman, Section 15.8.4, p. 317): `T`
rotations about `P` by the angles `± θ` with independent random signs apply `P` with the
probability `(1 - cos (2 θ) ^ T) / 2`. -/
theorem iterate_randomSignStep (hP : P * P = 1) (hPh : Pᴴ = P) (θ : ℝ) (T : ℕ)
    (ρ : Matrix n n ℂ) :
    (randomSignStep P θ)^[T] ρ =
      (((1 + Real.cos (2 * θ) ^ T) / 2 : ℝ) : ℂ) • ρ +
        (((1 - Real.cos (2 * θ) ^ T) / 2 : ℝ) : ℂ) • (P * ρ * P) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, randomSignStep, average_rotation hPh]
    have hPP : P * (P * ρ * P) * P = ρ := by
      rw [show P * (P * ρ * P) * P = (P * P) * ρ * (P * P) by noncomm_ring, hP, Matrix.one_mul,
        Matrix.mul_one]
    have hc : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
      rw [Real.cos_two_mul]
      push_cast
      ring
    have hs : (Real.sin θ : ℂ) ^ 2 = 1 - (Real.cos θ : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sin_sq]
      push_cast
      ring
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hPP, hs]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hc]
    match_scalars <;> ring

/-- **Random signs reduce the accumulation to that of stochastic errors** (Gottesman,
Section 15.8.4, p. 317): the probability of an error after `T` rotations with random signs is at
most `T sin² θ ≤ T θ ^ 2`, that is, the amplitude is of order `√T θ`. -/
theorem one_sub_cos_pow_div_two_le (θ : ℝ) (T : ℕ) :
    (1 - Real.cos (2 * θ) ^ T) / 2 ≤ T * Real.sin θ ^ 2 ∧
      (T : ℝ) * Real.sin θ ^ 2 ≤ T * θ ^ 2 := by
  constructor
  · have h := one_add_mul_le_pow (a := Real.cos (2 * θ) - 1)
      (by linarith [Real.neg_one_le_cos (2 * θ)]) T
    rw [add_sub_cancel] at h
    have hc : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have h2 : (T : ℝ) * (Real.cos (2 * θ) - 1) = -(2 * (T * Real.sin θ ^ 2)) := by
      rw [hc]
      ring
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    exact sq_le_sq.2 Real.abs_sin_le_abs

end Accumulation

section Signs

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem sum_mul_eq_zero_of_flip {χ : F2 → ℂ} (hχ : ∀ a, χ (a + 1) = -χ a) {i j : ι}
    (hij : i ≠ j) : ∑ ε : ι → F2, χ (ε i) * χ (ε j) = 0 := by
  have h : ∑ ε : ι → F2, χ (ε i) * χ (ε j) = ∑ ε : ι → F2, -(χ (ε i) * χ (ε j)) := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun ε ↦ ?_
    have h1 : (ε + Pi.single i 1 : ι → F2) i = ε i + 1 := by simp
    have h2 : (ε + Pi.single i 1 : ι → F2) j = ε j := by simp [hij.symm]
    change _ = -(χ ((ε + Pi.single i 1 : ι → F2) i) * χ ((ε + Pi.single i 1 : ι → F2) j))
    rw [h1, h2, hχ, neg_mul, neg_neg]
  rw [sum_neg_distrib] at h
  exact self_eq_neg.1 h

/-- **Amplitudes with random phases add up in the square** (Gottesman, Section 15.8.4, p. 317):
the average over independent signs of `‖∑ ± v j‖ ^ 2` is `∑ ‖v j‖ ^ 2`. For `T` errors of
amplitude `a` the total amplitude is `√T a` in the mean square, instead of `T a`. -/
theorem sum_norm_sq_sum_signs (v : ι → V) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → F2, ‖∑ j, (-1 : ℂ) ^ (ε j).val • v j‖ ^ 2 =
      ∑ j, ‖v j‖ ^ 2 := by
  set χ : F2 → ℂ := fun a ↦ (-1) ^ a.val with hχ
  have hone : (1 : F2).val = 1 := rfl
  have hflip : ∀ a, χ (a + 1) = -χ a := fun a ↦ by
    simp only [hχ, F2.neg_one_pow_val_add, hone, pow_one, mul_neg, mul_one]
  have hstar : ∀ a, star (χ a) = χ a := fun a ↦ by simp [hχ]
  have hself : ∀ a, χ a * χ a = 1 := fun a ↦ by
    simp only [hχ, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  change ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ ε : ι → F2, ‖∑ j, χ (ε j) • v j‖ ^ 2 = _
  clear_value χ
  have hexp : ∀ ε : ι → F2, inner ℂ (∑ j, χ (ε j) • v j) (∑ j, χ (ε j) • v j) =
      ∑ i, ∑ j, (χ (ε i) * χ (ε j)) * inner ℂ (v i) (v j) := by
    intro ε
    rw [sum_inner]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, hstar, mul_assoc]
  have hsum : ∑ ε : ι → F2, inner ℂ (∑ j, χ (ε j) • v j) (∑ j, χ (ε j) • v j) =
      2 ^ Fintype.card ι • ∑ i, inner ℂ (v i) (v i) := by
    rw [sum_congr rfl fun ε _ ↦ hexp ε, sum_comm, smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm, sum_eq_single i]
    · simp only [hself, one_mul, sum_const, card_univ, Fintype.card_fun, ZMod.card]
    · intro j _ hj
      rw [← sum_mul, sum_mul_eq_zero_of_flip hflip hj.symm, zero_mul]
    · exact fun h ↦ absurd (mem_univ i) h
  have key : ∑ ε : ι → F2, ‖∑ j, χ (ε j) • v j‖ ^ 2 =
      2 ^ Fintype.card ι * ∑ j, ‖v j‖ ^ 2 := by
    simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [← map_sum, hsum, map_nsmul, map_sum, nsmul_eq_mul]
    push_cast
    rfl
  rw [key, inv_mul_cancel_left₀ (by positivity)]

end Signs

section Axes

/-- **A Hadamard gate changes the axis of an earlier error** (Gottesman, Section 15.8.4,
p. 317): a `Z` rotation, a perfect Hadamard gate and another `Z` rotation amount to a Hadamard
gate followed by the error `R_Z(θ) R_X(θ)`: an `X` rotation, then a `Z` rotation. -/
theorem rotationZ_mul_hadamard_mul_rotationZ (θ φ : ℝ) :
    rotation pauliZ φ * BiasedNoise.hadamard * rotation pauliZ θ =
      (rotation pauliZ φ * rotation pauliX θ) * BiasedNoise.hadamard := by
  have hh : BiasedNoise.hadamard * BiasedNoise.hadamard = 1 := by
    have h2 : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast
      rfl
    rw [BiasedNoise.hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]
    ext a b
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
        norm_num [Matrix.mul_apply, show (Finset.univ : Finset F2) = {0, 1} by decide,
          Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
  have h : BiasedNoise.hadamard * rotation pauliZ θ =
      rotation pauliX θ * BiasedNoise.hadamard := by
    rw [← BiasedNoise.hadamard_mul_pauliZ_mul_hadamard]
    simp only [rotation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, hh]
  rw [Matrix.mul_assoc, h, Matrix.mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}

/-- The size of a rotation error: `(R - 1)† (R - 1) = 4 sin² (θ / 2)`. In particular two
rotations by `θ` about the same axis have the size `4 sin² θ`. -/
theorem rotation_sub_one_sq (hP : P * P = 1) (hPh : Pᴴ = P) (θ : ℝ) :
    (rotation P (2 * θ) - 1)ᴴ * (rotation P (2 * θ) - 1) =
      ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) • 1 := by
  have h1 := conjTranspose_rotation_mul_self hP hPh (2 * θ)
  have h2 : (rotation P (2 * θ))ᴴ + rotation P (2 * θ) =
      ((2 * Real.cos (2 * θ) : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_rotation hPh]
    simp only [rotation, Real.cos_neg, Real.sin_neg]
    push_cast
    match_scalars <;> ring
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have h3 : (4 * Real.sin θ ^ 2 : ℝ) = 2 - 2 * Real.cos (2 * θ) := by
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  rw [h3, Complex.ofReal_sub, sub_smul, ← h2]
  push_cast
  module

/-- **Rotations about different axes act at cross-purposes** (Gottesman, Section 15.8.4,
p. 317): for anticommuting involutions, such as `X` and `Z`, two rotations by `θ` have the size
`(U - 1)† (U - 1) = 2 sin² θ`, half of the value `4 sin² θ` for two rotations about the same
axis (`rotation_sub_one_sq`). -/
theorem rotation_mul_rotation_sub_one_sq (hP : P * P = 1) (hPh : Pᴴ = P) (hQ : Q * Q = 1)
    (hQh : Qᴴ = Q) (hPQ : P * Q = -(Q * P)) (θ : ℝ) :
    (rotation Q θ * rotation P θ - 1)ᴴ * (rotation Q θ * rotation P θ - 1) =
      ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) • 1 := by
  have h1 : (rotation Q θ * rotation P θ)ᴴ * (rotation Q θ * rotation P θ) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation Q θ)ᴴ,
      conjTranspose_rotation_mul_self hQ hQh, Matrix.one_mul,
      conjTranspose_rotation_mul_self hP hPh]
  have h2 : (rotation Q θ * rotation P θ)ᴴ + rotation Q θ * rotation P θ =
      ((2 * Real.cos θ ^ 2 : ℝ) : ℂ) • 1 := by
    rw [conjTranspose_mul, conjTranspose_rotation hPh, conjTranspose_rotation hQh]
    simp only [rotation, Real.cos_neg, Real.sin_neg, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hPQ]
    push_cast
    match_scalars <;> ring
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have h3 : (2 * Real.sin θ ^ 2 : ℝ) = 2 - 2 * Real.cos θ ^ 2 := by
    rw [Real.sin_sq]
    ring
  rw [h3, Complex.ofReal_sub, sub_smul, ← h2]
  push_cast
  module

end Axes

section Adapted

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The product of the first `T` gates of a circuit, the first gate acting first. -/
def idealRun (U : ℕ → Matrix n n ℂ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | T + 1 => U T * idealRun U T

/-- The circuit in which every gate `U T` is preceded by a rotation by `θ` about the axis
`G P G†`, where `G` is the product of the earlier gates. -/
noncomputable def adaptedRun (U : ℕ → Matrix n n ℂ) (P : Matrix n n ℂ) (θ : ℝ) :
    ℕ → Matrix n n ℂ
  | 0 => 1
  | T + 1 => U T * (rotation (idealRun U T * P * (idealRun U T)ᴴ) θ * adaptedRun U P θ T)

theorem conjTranspose_idealRun_mul_self {U : ℕ → Matrix n n ℂ} (hU : ∀ j, (U j)ᴴ * U j = 1) :
    ∀ T, (idealRun U T)ᴴ * idealRun U T = 1
  | 0 => by simp [idealRun]
  | T + 1 => by
    rw [idealRun, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U T)ᴴ, hU,
      Matrix.one_mul, conjTranspose_idealRun_mul_self hU T]

/-- **An adversary can make coherent errors add up in any circuit** (Gottesman, Section 15.8.4,
p. 317): if the axis of each rotation is adapted to the preceding gates, the noisy circuit is the
ideal circuit applied after one rotation by `T θ`. -/
theorem adaptedRun_eq {U : ℕ → Matrix n n ℂ} (hU : ∀ j, (U j)ᴴ * U j = 1) {P : Matrix n n ℂ}
    (hP : P * P = 1) (θ : ℝ) :
    ∀ T : ℕ, adaptedRun U P θ T = idealRun U T * rotation P (T * θ)
  | 0 => by simp [adaptedRun, idealRun, rotation_zero]
  | T + 1 => by
    have hG := conjTranspose_idealRun_mul_self hU T
    have hG' : idealRun U T * (idealRun U T)ᴴ = 1 := mul_eq_one_comm.1 hG
    have h : rotation (idealRun U T * P * (idealRun U T)ᴴ) θ =
        idealRun U T * rotation P θ * (idealRun U T)ᴴ := by
      simp only [rotation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hG']
    rw [adaptedRun, adaptedRun_eq hU hP θ T, h, idealRun]
    have h2 : idealRun U T * rotation P θ * (idealRun U T)ᴴ *
        (idealRun U T * rotation P (T * θ)) = idealRun U T * rotation P ((T + 1 : ℕ) * θ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (idealRun U T)ᴴ, hG, Matrix.one_mul,
        Matrix.mul_assoc, rotation_mul_rotation hP]
      congr 2
      push_cast
      ring
    rw [h2, Matrix.mul_assoc]

end Adapted

section Syndromes

variable {n S F : Type*} [Fintype n] [Fintype S] [DecidableEq S] [Fintype F]

/-- **Fault paths with different syndromes do not interfere** (Gottesman, Section 15.8.4,
p. 317). Let the state be the sum of the contributions `v φ` of the fault paths `φ`, and let
`v φ` have the error syndrome `s φ`: the projection `Π a` of the syndrome measurement keeps `v φ`
if `s φ = a` and annihilates it otherwise. After the measurement the state is the mixture over
the syndromes `a` of the sums over the fault paths with syndrome `a`. All products of
contributions with different syndromes have disappeared. -/
theorem sum_projection_conj_eq (Pr : S → Matrix n n ℂ) (v : F → n → ℂ) (s : F → S)
    (h : ∀ a φ, Pr a *ᵥ v φ = if s φ = a then v φ else 0) :
    ∑ a, Pr a * vecMulVec (∑ φ, v φ) (star (∑ φ, v φ)) * (Pr a)ᴴ =
      ∑ a, vecMulVec (∑ φ with s φ = a, v φ) (star (∑ φ with s φ = a, v φ)) := by
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, mulVec_sum, sum_filter]
  simp only [h]

/-- If all fault paths have different syndromes, the measurement leaves the incoherent mixture of
their contributions. -/
theorem sum_projection_conj_eq_of_injective (Pr : S → Matrix n n ℂ) (v : F → n → ℂ) {s : F → S}
    (hs : Function.Injective s) (h : ∀ a φ, Pr a *ᵥ v φ = if s φ = a then v φ else 0) :
    ∑ a, Pr a * vecMulVec (∑ φ, v φ) (star (∑ φ, v φ)) * (Pr a)ᴴ =
      ∑ φ, vecMulVec (v φ) (star (v φ)) := by
  classical
  rw [sum_projection_conj_eq Pr v s h]
  have h1 : ∀ a, vecMulVec (∑ φ with s φ = a, v φ) (star (∑ φ with s φ = a, v φ)) =
      ∑ φ with s φ = a, vecMulVec (v φ) (star (v φ)) := by
    intro a
    by_cases ha : ∃ φ, s φ = a
    · obtain ⟨φ, rfl⟩ := ha
      have : (univ.filter fun φ' ↦ s φ' = s φ) = {φ} := by
        ext φ'
        simp [hs.eq_iff]
      rw [this, sum_singleton, sum_singleton]
    · have : (univ.filter fun φ' ↦ s φ' = a) = ∅ :=
        filter_eq_empty_iff.2 fun φ' _ h' ↦ ha ⟨φ', h'⟩
      rw [this, sum_empty, sum_empty, zero_vecMulVec]
  rw [sum_congr rfl fun a _ ↦ h1 a]
  exact sum_fiberwise univ s fun φ ↦ vecMulVec (v φ) (star (v φ))

end Syndromes

end Coherent

namespace HermitianErrorBasis

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  (F : HermitianErrorBasis V n)

/-- **Twirling the noise of a gate** (Gottesman, Section 15.8.4, p. 317). Let `U` be a gate that
permutes the Pauli operators up to phases, `U σ_v U† = c_v σ_{π v}`, and let `K` be the noise
after the gate. If a random Pauli operator `σ_v` is applied before the gate and compensated by
`U σ_v U†` after it, the result is the ideal gate followed by a Pauli channel. -/
theorem average_compensated_gate_eq {U : Matrix n n ℂ} (hUU : Uᴴ * U = 1) (π : V ≃ V)
    (c : V → ℂ) (hc : ∀ v, star (c v) * c v = 1) (hU : ∀ v, U * F.op v * Uᴴ = c v • F.op (π v))
    (K : KrausFamily n n) (ρ : Matrix n n ℂ) :
    (Fintype.card V : ℂ)⁻¹ • ∑ v, (U * F.op v * Uᴴ) *
        K.map (U * (F.op v * ρ * F.op v) * Uᴴ) * (U * F.op v * Uᴴ)ᴴ =
      (F.pauliMixture (F.chiDiag K)).map (U * ρ * Uᴴ) := by
  rw [← F.twirl_map_eq_pauliMixture, F.map_twirl_eq_average]
  refine congrArg (fun M : Matrix n n ℂ ↦ (Fintype.card V : ℂ)⁻¹ • M) ?_
  refine (sum_congr rfl fun v _ ↦ ?_).trans (Equiv.sum_comp π fun u ↦
    F.op u * K.map (F.op u * (U * ρ * Uᴴ) * F.op u) * F.op u)
  have h1 : U * (F.op v * ρ * F.op v) * Uᴴ = F.op (π v) * (U * ρ * Uᴴ) * F.op (π v) := by
    have h2 : U * (F.op v * ρ * F.op v) * Uᴴ =
        (U * F.op v * Uᴴ) * (U * ρ * Uᴴ) * (U * F.op v * Uᴴ)ᴴ := by
      calc U * (F.op v * ρ * F.op v) * Uᴴ
          = U * F.op v * (Uᴴ * U) * ρ * (Uᴴ * U) * F.op v * Uᴴ := by
            rw [hUU]
            simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = (U * F.op v * Uᴴ) * (U * ρ * Uᴴ) * (U * F.op v * Uᴴ)ᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, F.conjTranspose_op,
              Matrix.mul_assoc]
    rw [h2, hU, conjTranspose_smul, F.conjTranspose_op, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm, hc, one_smul]
  rw [h1, hU, conjTranspose_smul, F.conjTranspose_op, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_comm (c v), hc, one_smul]

end HermitianErrorBasis
