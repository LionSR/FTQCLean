/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.BosonicBath.GaussianCharFun
import FTQCLean.FT.Hamiltonian.BosonicBath.TraceDistanceIntegral

/-!
# Pure dephasing by a Gaussian bosonic bath: one period is a classical field and an Ising unitary

Qubits `l` couple to a bosonic bath through `Z_l ⊗ B_l`, with field operators `B_l`. In one noise
period the joint evolution on the qubit basis state `|z⟩` is `e^{-i θ(z)} W(f_z)`, where
`W(f) = exp(-i Φ(f))` are the Weyl operators of the bath, `f_z = ∑_l z_l f_l` with the signs
`z_l = ±1`, and `θ(z) = ∑_{l,m} J_{lm} z_l z_m` is the phase from the time ordering (the second
term of the Magnus expansion terminates the series, since the commutators of the field operators
are numbers). This is the exact solution of the pure-dephasing spin–boson model; see
J. H. Reina, L. Quiroga and N. F. Johnson, Phys. Rev. A 65, 032326 (2002), and E. Novais and
H. U. Baranger, Phys. Rev. Lett. 97, 040501 (2006). The form of the evolution is taken here as
given; it is not derived from a Hamiltonian.

The bath is an abstract Weyl system (`WeylSystem`) in a quasi-free state (`QuasiFree`), for example
a thermal state: `ω(W(f)) = exp(-⟨f, T f⟩ / 4)`. No representation on a Hilbert space is needed.

* `reducedPeriod`: the effect of the period on the qubits: the entry `(z, z')` of the state is
  multiplied by `ω(U(z')^* U(z))`.
* `reducedPeriod_eq_mean`: **if the vectors `f_l` have real mutual inner products, the effect of
  the period is the mean over a classical Gaussian field `φ` of the kicks `exp(-i ∑ φ_l Z_l)` after
  the Ising unitary `exp(-i ∑ J_{lm} Z_l Z_m)`**, where `φ` has the covariance
  `Cov(φ_l, φ_m) = Re ⟨f_l, T f_m⟩ / 2`. The reduction is classical (it is the content of the exact
  solutions cited above); it is proved here from the Weyl relations.

If the inner products `⟨f_l, f_m⟩` are not real, the effect of the period has an additional factor
that is neither a classical average nor a unitary; it is excluded by the hypothesis.

## Limits

* This file treats one period. For a circuit, each period is meant to couple to its own modes of
  the bath (orthogonal vectors, block-diagonal `T`). That excludes temporal correlations of the
  field and the commutators of the field operators of different periods. Those cross-period terms
  are the core of the question of E. Novais, E. Mucciolo and H. Baranger (arXiv:0710.1624); they
  are not treated.
* The form `e^{-i θ(z)} W(f_z)` of the evolution of a period is taken from the exact solutions
  cited above, not derived from a time-dependent Hamiltonian; the Ising couplings `J` are data.
* The reduction itself is classical and is not new; what this file adds is its proof from the
  Weyl relations, as an input for the memory theorems (`KickMemory.lean`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace

namespace WeylDephasing

/-- The sign of a qubit basis state: `+1` for `0`, `-1` for `1`. -/
def spin (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A Weyl system** over the complex Hilbert space `H`: the canonical commutation relations in the
form `W(f) W(g) = e^{-i Im⟨f, g⟩ / 2} W(f + g)` and `W(f)^* = W(-f)`. -/
structure WeylSystem (𝒜 H : Type*) [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  /-- the Weyl operators -/
  W : H → 𝒜
  mul_W : ∀ f g, W f * W g = cexp (-(((⟪f, g⟫_ℂ).im : ℝ) : ℂ) * I / 2) • W (f + g)
  star_W : ∀ f, star (W f) = W (-f)
  W_zero : W 0 = 1

/-- **A quasi-free functional**: a linear functional with `ω(W(f)) = exp(-Re⟨f, T f⟩ / 4)`.
Positivity of `ω` is not assumed and no theorem here uses it; a quasi-free state is a positive one.
No Weyl system with `H ≠ 0` is constructed in the library: such a system needs an algebra that is
neither commutative (for `Im⟨f, g⟩ ≠ 0`) nor finite-dimensional. -/
structure QuasiFree (S : WeylSystem 𝒜 H) where
  /-- the functional, linear and not assumed positive -/
  ω : 𝒜 →ₗ[ℂ] ℂ
  /-- the covariance operator, `coth(β ω / 2)` for a thermal state -/
  T : H →ₗ[ℂ] H
  apply_W : ∀ f, ω (S.W f) = cexp (-(((⟪f, T f⟫_ℂ).re : ℝ) : ℂ) / 4)

variable {ι : Type*} [Fintype ι]

/-- The vector of the bath for the qubit basis state `z`: `∑_l z_l f_l`. -/
def fz (f : ι → H) (z : ι → ZMod 2) : H := ∑ l, ((spin (z l) : ℝ) : ℂ) • f l

/-- The Ising phase `∑_{l,m} J_{lm} z_l z_m`. -/
def isingPhase (J : ι → ι → ℝ) (z : ι → ZMod 2) : ℝ :=
  ∑ l, ∑ m, J l m * spin (z l) * spin (z m)

/-- The joint evolution of the period on the qubit basis state `z`. -/
noncomputable def periodOp (S : WeylSystem 𝒜 H) (f : ι → H) (J : ι → ι → ℝ) (z : ι → ZMod 2) :
    𝒜 :=
  cexp (-((isingPhase J z : ℝ) : ℂ) * I) • S.W (fz f z)

/-- **The effect of the period on the qubits**: the entry `(z, z')` of the state is multiplied by
`ω(U(z')^* U(z))`. -/
noncomputable def reducedPeriod {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : ι → H)
    (J : ι → ι → ℝ) (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun z z' => ρ z z' * Q.ω (star (periodOp S f J z') * periodOp S f J z)

/-- The bath factor of the period. -/
theorem omega_periodOp {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : ι → H) (J : ι → ι → ℝ)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) (z z' : ι → ZMod 2) :
    Q.ω (star (periodOp S f J z') * periodOp S f J z) =
      cexp (-((isingPhase J z - isingPhase J z' : ℝ) : ℂ) * I) *
        cexp (-(((⟪fz f z - fz f z', Q.T (fz f z - fz f z')⟫_ℂ).re : ℝ) : ℂ) / 4) := by
  have him : (⟪-fz f z', fz f z⟫_ℂ).im = 0 := by
    simp only [fz, inner_neg_left, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.neg_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hf, mul_zero, zero_mul, add_zero, sum_const_zero, neg_zero]
  unfold periodOp
  rw [star_smul, smul_mul_smul_comm, S.star_W, S.mul_W, him, map_smul, map_smul, Q.apply_W,
    neg_add_eq_sub, smul_eq_mul, smul_eq_mul]
  have hc : star (cexp (-((isingPhase J z' : ℝ) : ℂ) * I)) =
      cexp (((isingPhase J z' : ℝ) : ℂ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [hc]
  simp only [Complex.ofReal_zero, neg_zero, zero_mul, zero_div, Complex.exp_zero, one_mul]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-! ### The classical side -/

variable {κ : Type*} [Fintype κ]

/-- The classical field `φ_l(x) = ∑_c w_{lc} x_c` of independent variables `x_c`. -/
def kickField (w : ι → κ → ℝ) (x : κ → ℝ) (l : ι) : ℝ := ∑ c, w l c * x c

variable [DecidableEq ι]

/-- **The kicks and the Ising unitary**, diagonal in the qubit basis:
`exp(-i (∑_l φ_l Z_l + ∑_{l,m} J_{lm} Z_l Z_m))`. -/
noncomputable def kickOp (w : ι → κ → ℝ) (J : ι → ι → ℝ) (x : κ → ℝ) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  diagonal fun z => cexp (-((∑ l, kickField w x l * spin (z l) + isingPhase J z : ℝ) : ℂ) * I)

omit [StarModule ℂ 𝒜] [DecidableEq ι] in
theorem re_inner_fz_sub {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : ι → H)
    (z z' : ι → ZMod 2) :
    (⟪fz f z - fz f z', Q.T (fz f z - fz f z')⟫_ℂ).re =
      ∑ l, ∑ m, (spin (z l) - spin (z' l)) * (spin (z m) - spin (z' m)) *
        (⟪f l, Q.T (f m)⟫_ℂ).re := by
  have h : fz f z - fz f z' = ∑ l, (((spin (z l) - spin (z' l) : ℝ)) : ℂ) • f l := by
    simp only [fz, ← sum_sub_distrib, ← sub_smul, Complex.ofReal_sub]
  rw [h, map_sum]
  simp only [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] in
theorem sum_sq_kick (w : ι → κ → ℝ) (d : ι → ℝ) :
    ∑ c, (∑ l, d l * w l c) ^ 2 = ∑ l, ∑ m, d l * d m * ∑ c, w l c * w m c := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun c _ => by ring

omit [DecidableEq ι] in
/-- The product of the kicks of the entry `(z, z')`. -/
theorem kick_mul_star (w : ι → κ → ℝ) (J : ι → ι → ℝ) (x : κ → ℝ) (z z' : ι → ZMod 2) (a : ℂ) :
    cexp (-((∑ l, kickField w x l * spin (z l) + isingPhase J z : ℝ) : ℂ) * I) * a *
        star (cexp (-((∑ l, kickField w x l * spin (z' l) + isingPhase J z' : ℝ) : ℂ) * I)) =
      a * cexp (-((isingPhase J z - isingPhase J z' : ℝ) : ℂ) * I) *
        cexp (((∑ c, (-∑ l, (spin (z l) - spin (z' l)) * w l c) * x c : ℝ) : ℂ) * I) := by
  set d : ι → ℝ := fun l => spin (z l) - spin (z' l)
  have e : ∑ l, kickField w x l * spin (z l) - ∑ l, kickField w x l * spin (z' l) =
      ∑ c, (∑ l, d l * w l c) * x c := by
    simp only [kickField, d, ← sum_sub_distrib, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
  have hreal : (∑ l, kickField w x l * spin (z l) + isingPhase J z) -
      (∑ l, kickField w x l * spin (z' l) + isingPhase J z') =
      (isingPhase J z - isingPhase J z') - ∑ c, (-∑ l, d l * w l c) * x c := by
    simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add]
    linarith
  generalize ∑ l, kickField w x l * spin (z l) + isingPhase J z = A at hreal
  generalize ∑ l, kickField w x l * spin (z' l) + isingPhase J z' = B at hreal
  generalize isingPhase J z - isingPhase J z' = C at hreal
  generalize ∑ c, (-∑ l, d l * w l c) * x c = D at hreal
  have hAB : A = B + C - D := by linarith
  subst hAB
  rw [Complex.star_def, ← Complex.exp_conj, mul_comm _ a, mul_assoc, mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- **One period of pure dephasing by a Gaussian bosonic bath is a classical Gaussian field and an
Ising unitary.** If the vectors `f_l` of the qubits have real mutual inner products, and the field
`φ_l = ∑_c w_{lc} x_c` of independent standard Gaussian variables has the covariance
`∑_c w_{lc} w_{mc} = Re⟨f_l, T f_m⟩ / 2`, then the effect of the period on every state `ρ` of the
qubits is the mean over the field of `K ρ K^*`, with `K` the kicks after the Ising unitary
(`kickOp`). -/
theorem reducedPeriod_eq_mean {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : ι → H)
    (J : ι → ι → ℝ) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) (w : ι → κ → ℝ)
    (hw : ∀ l m, ∑ c, w l c * w m c = (⟪f l, Q.T (f m)⟫_ℂ).re / 2)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    reducedPeriod Q f J ρ = Matrix.meanMatrix (Measure.pi fun _ : κ => gaussianReal 0 1)
      fun x => kickOp w J x * ρ * (kickOp w J x)ᴴ := by
  ext z z'
  have hent : ∀ x : κ → ℝ, (kickOp w J x * ρ * (kickOp w J x)ᴴ) z z' =
      ρ z z' * cexp (-((isingPhase J z - isingPhase J z' : ℝ) : ℂ) * I) *
        cexp (((∑ c, (-∑ l, (spin (z l) - spin (z' l)) * w l c) * x c : ℝ) : ℂ) * I) := fun x => by
    simp only [kickOp, diagonal_conjTranspose, diagonal_mul, mul_diagonal, Pi.star_apply]
    exact kick_mul_star w J x z z' (ρ z z')
  have hreal : -(∑ c, (-∑ l, (spin (z l) - spin (z' l)) * w l c) ^ 2) / 2 =
      -(⟪fz f z - fz f z', Q.T (fz f z - fz f z')⟫_ℂ).re / 4 := by
    rw [re_inner_fz_sub]
    simp only [neg_sq, sum_sq_kick, hw]
    rw [neg_div, neg_div, sum_div, sum_div]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [sum_div, sum_div]
    exact sum_congr rfl fun m _ => by ring
  simp only [reducedPeriod, Matrix.meanMatrix, of_apply]
  rw [omega_periodOp Q f J hf]
  simp only [hent]
  rw [integral_const_mul, GaussianCharFun.integral_cexp_sum_mul_I _ fun _ _ => rfl, mul_assoc]
  congr 2
  congr 1
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) hreal
  push_cast at h3 ⊢
  linear_combination -h3

end WeylDephasing
