/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.DiamondNorm

/-!
# Dephasing between two orthogonal sectors

Multiply the coherence from the second sector to the first by `z` in the closed
unit disk. This includes a relative phase on the boundary and stochastic reflection
noise on the real diameter. We give a uniform Kraus decomposition, an exact value
`‖1 - z‖/2` for the half-diamond distance when both sectors occur, and
a simultaneous scalar approximation with
squared error `(1 - z.re)/2`. Neither estimate depends on the sector ranks.
-/

open Finset Matrix IndependentNoise
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ReflectionPhase

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {E : Matrix I I ℂ} {z : ℂ}

/-- An orthogonal decomposition with projections `E` and `1 - E`. -/
structure Sectors (E : Matrix I I ℂ) : Prop where
  self : Eᴴ = E
  proj : E * E = E

/-- Apply different scalars to the two sectors. -/
def split (E : Matrix I I ℂ) (a b : ℂ) : Matrix I I ℂ :=
  a • E + b • (1 - E)

omit [Fintype I] in
theorem split_add (E : Matrix I I ℂ) (a b c d : ℂ) :
    split E a b + split E c d = split E (a + c) (b + d) := by
  simp only [split, add_smul]
  abel

omit [Fintype I] in
theorem split_sub (E : Matrix I I ℂ) (a b c d : ℂ) :
    split E a b - split E c d = split E (a - c) (b - d) := by
  simp only [split, sub_smul]
  abel

omit [Fintype I] in
theorem split_same (E : Matrix I I ℂ) (a : ℂ) : split E a a = a • (1 : Matrix I I ℂ) := by
  rw [split, ← smul_add, add_sub_cancel]

theorem Sectors.adj (h : Sectors E) (a b : ℂ) :
    (split E a b)ᴴ = split E (star a) (star b) := by
  simp only [split, conjTranspose_add, conjTranspose_smul, h.self, conjTranspose_sub,
    conjTranspose_one]

theorem Sectors.mul (h : Sectors E) (a b c d : ℂ) :
    split E a b * split E c d = split E (a * c) (b * d) := by
  have hl : E * (1 - E) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.proj, sub_self]
  have hr : (1 - E) * E = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, h.proj, sub_self]
  have hf : (1 - E) * (1 - E) = 1 - E := by rw [Matrix.mul_sub, Matrix.mul_one, hr, sub_zero]
  simp only [split, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    h.proj, hl, hr, hf, smul_zero, zero_add, add_zero, smul_smul]
  rw [mul_comm c, mul_comm d]

theorem Sectors.square (h : Sectors E) (a b : ℂ) :
    (split E a b)ᴴ * split E a b = split E (↑(‖a‖ ^ 2)) (↑(‖b‖ ^ 2)) := by
  rw [h.adj, h.mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm, Complex.sq_norm]

theorem Sectors.norm_split_le (h : Sectors E) (a b : ℂ) (he : ‖a‖ = ‖b‖) :
    ‖split E a b‖ ≤ ‖a‖ := by
  have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  have hsq : ‖split E a b‖ * ‖split E a b‖ ≤ ‖a‖ ^ 2 := by
    rw [← l2_opNorm_conjTranspose_mul_self, h.square, ← he, split_same, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) h1
  nlinarith [norm_nonneg a]

/-- The first branch retains the second sector and the `z` component of the first.
The other branch acts only on the first. -/
def op (E : Matrix I I ℂ) (z : ℂ) : Bool → Matrix I I ℂ
  | true => split E z 1
  | false => split E (Real.sqrt (1 - ‖z‖ ^ 2)) 0

theorem remaining (hz : ‖z‖ ≤ 1) :
    (Real.sqrt (1 - ‖z‖ ^ 2)) ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z])

theorem Sectors.complete (h : Sectors E) (hz : ‖z‖ ≤ 1) :
    ∑ j, (op E z j)ᴴ * op E z j = 1 := by
  rw [Fintype.sum_bool, op, op, h.square, h.square, split_add, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), remaining hz]
  have he : (↑(‖z‖ ^ 2) : ℂ) + Complex.ofReal (1 - ‖z‖ ^ 2) = 1 := by push_cast; ring
  simp only [he, norm_one, one_pow, Complex.ofReal_one, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Complex.ofReal_zero, add_zero, split_same, one_smul]

theorem split_sandwich (E X : Matrix I I ℂ) (a b c d : ℂ) :
    split E a b * X * split E c d =
      (a * c) • (E * X * E) + (a * d) • (E * X * (1 - E)) +
      ((b * c) • ((1 - E) * X * E) + (b * d) • ((1 - E) * X * (1 - E))) := by
  unfold split
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- The diagonal blocks are fixed and the two off-diagonal blocks acquire conjugate
multipliers. -/
theorem Sectors.difference (h : Sectors E) (hz : ‖z‖ ≤ 1) (X : Matrix I I ℂ) :
    (KrausFamily.mk Bool (op E z)).map X - X =
      (z - 1) • (E * X * (1 - E)) + (star z - 1) • ((1 - E) * X * E) := by
  have hd : split E 1 1 * X * split E 1 1 = X := by
    rw [split_same, one_smul, Matrix.one_mul, Matrix.mul_one]
  rw [KrausFamily.map_apply]
  change (∑ j, op E z j * X * (op E z j)ᴴ) - X = _
  rw [Fintype.sum_bool, op, op, h.adj, h.adj]
  refine Eq.trans (congrArg (_ - ·) hd.symm) ?_
  have h1 : z * star z = ↑(‖z‖ ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have h2 : (↑(Real.sqrt (1 - ‖z‖ ^ 2)) : ℂ) * star ↑(Real.sqrt (1 - ‖z‖ ^ 2)) =
      1 - ↑(‖z‖ ^ 2) := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), remaining hz, Complex.ofReal_sub,
      Complex.ofReal_one]
  simp only [split_sandwich, h1, h2, star_one, star_zero]
  module

/-- A factorization as a difference of two contractions times half the chord length. -/
theorem Sectors.factor (h : Sectors E) (hz : ‖z‖ ≤ 1) :
    let A := split E ((z - 1) / 2) ((star z - 1) / 2)
    let R := split E 1 (-1)
    (KrausFamily.mk Bool (op E z)).map - LinearMap.id =
      sandwich A 1 - sandwich (A * R) R := by
  intro A R
  apply LinearMap.ext
  intro X
  rw [LinearMap.sub_apply, LinearMap.id_apply, h.difference hz, LinearMap.sub_apply,
    sandwich_apply, sandwich_apply]
  have hi : (1 : Matrix I I ℂ)ᴴ = split E 1 1 := by rw [conjTranspose_one, split_same, one_smul]
  unfold A R
  rw [hi, h.mul, h.adj, split_sandwich, split_sandwich, star_neg, star_one]
  module

theorem Sectors.diamond_le (h : Sectors E) (hz : ‖z‖ ≤ 1) :
    diamondNorm ((KrausFamily.mk Bool (op E z)).map - LinearMap.id) ≤ ‖z - 1‖ := by
  let A := split E ((z - 1) / 2) ((star z - 1) / 2)
  let R := split E 1 (-1)
  have ha : ‖A‖ ≤ ‖z - 1‖ / 2 := by
    have he : ‖(z - 1) / 2‖ = ‖(star z - 1) / 2‖ := by
      simpa using (norm_star ((z - 1) / 2)).symm
    simpa [A] using h.norm_split_le _ _ he
  have hr : ‖R‖ ≤ 1 := by simpa using h.norm_split_le 1 (-1) (by simp)
  have h1 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  rw [h.factor hz]
  refine (diamondNorm_sub_le _ _).trans ?_
  have h₂ := (diamondNorm_sandwich_le A 1).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
  have h₃ := (diamondNorm_sandwich_le (A * R) R).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hr).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hr)))
  exact (add_le_add h₂ h₃).trans (by linarith)

/-- The mean of the two amplitudes in a Kraus operator. -/
def scalar (z : ℂ) : Bool → ℂ
  | true => (z + 1) / 2
  | false => Real.sqrt (1 - ‖z‖ ^ 2) / 2

theorem scalar_mass (hz : ‖z‖ ≤ 1) : ∑ j, ‖scalar z j‖ ^ 2 = (1 + z.re) / 2 := by
  rw [Fintype.sum_bool, scalar, scalar, norm_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow, remaining hz,
    Complex.sq_norm (z + 1), Complex.normSq_add, Complex.sq_norm z]
  simp
  ring

theorem Sectors.centered_square (h : Sectors E) (a b : ℂ) :
    let R := split E a b - ((a + b) / 2) • (1 : Matrix I I ℂ)
    Rᴴ * R = ‖(a - b) / 2‖ ^ 2 • (1 : Matrix I I ℂ) := by
  dsimp only
  rw [← split_same, split_sub, h.square, show a - (a + b) / 2 = (a - b) / 2 by ring,
    show b - (a + b) / 2 = -((a - b) / 2) by ring, norm_neg, split_same]
  ext i j
  simp [Complex.real_smul]

theorem Sectors.residual (h : Sectors E) (hz : ‖z‖ ≤ 1) :
    (∑ j, (op E z j - scalar z j • 1)ᴴ * (op E z j - scalar z j • 1)) =
      ((1 - z.re) / 2) • (1 : Matrix I I ℂ) := by
  have hf := h.centered_square ↑(Real.sqrt (1 - ‖z‖ ^ 2)) 0
  simp only [add_zero, sub_zero] at hf
  rw [Fintype.sum_bool, op, op, scalar, scalar, hf, h.centered_square, ← add_smul]
  congr 1
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, div_pow, remaining hz, Complex.sq_norm (z - 1), Complex.normSq_sub,
    Complex.sq_norm z]
  simp
  ring

/-- An off-diagonal rank-one input witnesses equality when both sectors occur. -/
theorem Sectors.diamond_eq (h : Sectors E) (hz : ‖z‖ ≤ 1) {u v : I → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (heu : E *ᵥ u = u) (hev : E *ᵥ v = 0) :
    diamondNorm ((KrausFamily.mk Bool (op E z)).map - LinearMap.id) = ‖z - 1‖ := by
  refine le_antisymm (h.diamond_le hz) ?_
  let X := vecMulVec u (star v)
  have hx : 0 < rectangularTraceNorm X :=
    lt_of_le_of_ne (rectangularTraceNorm_nonneg _) (Ne.symm
      (mt (rectangularTraceNorm_eq_zero_iff X).mp (vecMulVec_ne_zero hu (by simpa using hv))))
  have hl : E * X = X := by rw [mul_vecMulVec, heu]
  have hr : X * E = 0 := by
    have he := star_mulVec E v
    rw [h.self, hev, star_zero] at he
    rw [vecMulVec_mul, ← he, vecMulVec_zero]
  have hm := rectangularTraceNorm_map_le
    ((KrausFamily.mk Bool (op E z)).map - LinearMap.id) X
  rw [LinearMap.sub_apply, LinearMap.id_apply, h.difference hz, hl, Matrix.mul_sub,
    Matrix.mul_one, hr, sub_zero, Matrix.sub_mul, Matrix.one_mul, hl, sub_self, Matrix.zero_mul,
    smul_zero, add_zero, rectangularTraceNorm_smul] at hm
  exact le_of_mul_le_mul_right hm hx

/-- Projection on the positive eigenspace of a reflection. -/
def positive (P : Matrix I I ℂ) := (2⁻¹ : ℂ) • (1 + P)

theorem sectors_positive {P : Matrix I I ℂ} (hp : Pᴴ = P) (hs : P * P = 1) :
    Sectors (positive P) := by
  constructor
  · simp [positive, hp]
  · rw [positive, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_add, hs, Matrix.mul_one]
    module

/-- On the positive eigenspace the two Kraus amplitudes form a unit vector. -/
def amplitude (z : ℂ) : Bool → ℂ
  | true => z
  | false => Real.sqrt (1 - ‖z‖ ^ 2)

theorem sum_norm_amplitude (hz : ‖z‖ ≤ 1) : ∑ j, ‖amplitude z j‖ ^ 2 = 1 := by
  rw [Fintype.sum_bool, amplitude, amplitude, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), remaining hz, add_sub_cancel]

theorem op_mulVec_left {x : I → ℂ} (he : E *ᵥ x = x) (z : ℂ) (j : Bool) :
    op E z j *ᵥ x = amplitude z j • x := by
  cases j <;> simp [op, amplitude, split, add_mulVec, sub_mulVec, smul_mulVec, he]

theorem op_mulVec_right {x : I → ℂ} (he : E *ᵥ x = 0) (z : ℂ) (j : Bool) :
    op E z j *ᵥ x = (if j then (1 : ℂ) else 0) • x := by
  cases j <;> simp [op, split, add_mulVec, sub_mulVec, smul_mulVec, he]

/-- Relative rotation by `2θ` and a random sign with probability `p`. -/
def multiplier (p θ : ℝ) : ℂ :=
  (↑(1 - 2 * p : ℝ) : ℂ) * Complex.exp (↑(2 * θ : ℝ) * Complex.I)

variable {p θ : ℝ}

theorem norm_multiplier (hp' : p ≤ 1 / 2) (θ : ℝ) :
    ‖multiplier p θ‖ = 1 - 2 * p := by
  rw [multiplier, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (by linarith)]

theorem multiplier_le (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (θ : ℝ) :
    ‖multiplier p θ‖ ≤ 1 := by
  rw [norm_multiplier hp']
  linarith

/-- The two terms in the transition probability arise from parity flips and
coherent addition of the rotation angles. -/
theorem re_multiplier_pow (p θ : ℝ) (n : ℕ) :
    (1 - (multiplier p θ ^ n).re) / 2 =
      (1 - (1 - 2 * p) ^ n) / 2 + (1 - 2 * p) ^ n * Real.sin (n * θ) ^ 2 := by
  have he : (n : ℂ) * (↑(2 * θ : ℝ) * Complex.I) =
      ↑(2 * ((n : ℝ) * θ) : ℝ) * Complex.I := by push_cast; ring
  rw [multiplier, mul_pow, ← Complex.exp_natCast_mul, he, Complex.exp_mul_I,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_I_re, Complex.sin_ofReal_im, neg_zero, add_zero, Real.sin_sq_eq_half_sub]
  ring

theorem re_multiplier (p θ : ℝ) :
    (1 - (multiplier p θ).re) / 2 = p + (1 - 2 * p) * Real.sin θ ^ 2 := by
  have h := re_multiplier_pow p θ 1
  rw [pow_one, pow_one, Nat.cast_one, one_mul] at h
  linarith

theorem chord_multiplier (hp' : p ≤ 1 / 2) (θ : ℝ) :
    (‖multiplier p θ - 1‖ / 2) ^ 2 = p ^ 2 + (1 - 2 * p) * Real.sin θ ^ 2 := by
  rw [div_pow, Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm (multiplier _ _),
    norm_multiplier hp', Complex.normSq_one, map_one, mul_one]
  linarith [re_multiplier p θ]

theorem chord_multiplier_le (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (θ : ℝ) :
    ‖multiplier p θ - 1‖ / 2 ≤ p + |θ| := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ)) 2
  rw [sq_abs, sq_abs] at hsq
  have hb : (1 - 2 * p) * Real.sin θ ^ 2 ≤ θ ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans hsq
  have h1 := chord_multiplier hp' θ
  nlinarith [abs_nonneg θ, sq_abs θ, mul_nonneg hp (abs_nonneg θ)]

/-- A finite lower estimate in the unsaturated regime. Independent random
flips add in probability and the coherent rotations add in angle. -/
theorem accumulation {n : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hn : n * p ≤ 1 / 4) (hθ : 0 ≤ θ) (hθ' : n * θ ≤ Real.pi / 2) :
    (n * p + (2 / Real.pi * (n * θ)) ^ 2) / 2 ≤
      (1 - (multiplier p θ ^ n).re) / 2 := by
  have hx : 0 ≤ 1 - 2 * p := by linarith
  have hv : 1 / 2 ≤ (1 - 2 * p) ^ n := by
    have h := one_add_mul_le_pow (show -2 ≤ -(2 * p) by linarith) n
    rw [← sub_eq_add_neg] at h
    linarith
  have hu : (1 - 2 * p) ^ n ≤ 1 :=
    pow_le_one₀ hx (by linarith)
  have hg : (1 - 2 * p) ^ n * (1 + n * (2 * p)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow
      (show -2 ≤ 2 * p by linarith) n) (pow_nonneg hx _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg p])
  have hl : n * p ≤ 1 - (1 - 2 * p) ^ n := by nlinarith
  have ha : 0 ≤ 2 / Real.pi * (n * θ) := by positivity
  have hs := mul_le_mul hv (pow_le_pow_left₀ ha (Real.mul_le_sin (by positivity) hθ') 2)
    (sq_nonneg _) (pow_nonneg hx n)
  rw [re_multiplier_pow]
  linarith

end

end ReflectionPhase
