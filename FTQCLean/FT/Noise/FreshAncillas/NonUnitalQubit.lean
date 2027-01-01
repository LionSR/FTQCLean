/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.Noise.FreshAncillas.NonUnitalCooling
import FTQCLean.FT.Limits.NoiseThreshold.UpperBounds

/-!
# Non-unital qubit channels contract; algorithmic cooling as a circuit

# Non-unital qubit channels contract; algorithmic cooling as a circuit

Gottesman's Section 15.4.3 makes two claims about non-unital noise without fresh ancillas that
`FTQCLean.FT.Noise.FreshAncillas.NonUnitalCooling` formalizes only for particular channels or only
as a recursion of numbers. This file proves them in general and as circuits.

**Every non-unital qubit channel contracts.** Let `Φ` be a positive, trace-preserving,
Hermiticity-preserving map on a qubit (every quantum channel is one: `isPosTP_map`). Then `Φ`
contracts the traceless matrices in one step, in the squared Hilbert-Schmidt norm, by the factor
`μ = 1 - 2 ‖Φ (I / 2) - I / 2‖²` (`IsPosTP.isContraction`); in Bloch coordinates, if
`Φ (I / 2) = (I + t · σ) / 2`, then `μ = 1 - |t| ^ 2`. The proof: a Hermitian traceless `X` is
`λ (P₊ - P₋)` with spectral projections `P± = (I ± X / λ) / 2` (`mul_self_eq`), the images
`Φ P±` are states with `Φ P₊ + Φ P₋ = 2 Φ (I / 2)`, and the parallelogram law with the purity
bound `‖ρ‖² ≤ 1` gives `‖Φ P₊ - Φ P₋‖² ≤ 4 (1 - ‖Φ (I / 2)‖²)`; a complex traceless matrix
splits as `A + i B` with both norms adding (`hsNormSq_add_I_smul`). Hence `μ < 1` exactly when
`Φ` is non-unital (`factor_lt_one_iff`), and then `Φ` has a unique fixed point of trace one,
which is a state and is not maximally mixed, and every state approaches it at the rate `μ ^ k`
(`IsPosTP.relax`, `nonUnital_relax`). No iteration is needed: the strict contraction holds
already for one application of the channel.

**Algorithmic cooling on `3 ^ L` qubits.** The qubits of the level `L` are the leaves of a
ternary tree (`CIdx`, `card_cIdx : 3 ^ L`). The circuit (`gates`) runs the level-`L` circuit on
each of three blocks and then applies the three-qubit compression (`NonUnital.compPerm`,
`011 ↔ 100`, writing the majority into the first qubit) to the three roots; it has
`(3 ^ L - 1) / 2` gates (`length_gates`) on three distinct qubits each (`gates_distinct`). With
every gate followed by a flip of its output with probability `ε` (a fault per gate, `Coins`),
the circuit is the mixture of the permutation unitaries `circU L e`
(`circU_conjTranspose_mul`). Starting from `3 ^ L` qubits, `q` of bias `δ q`, the reduced state of
the root (`margRoot`, the partial trace over all other qubits) is exactly the diagonal state of the
bias `treeBias ε δ` (`margRoot_outState`; without faults `margRoot_cool`), where three qubits of the
biases `a`, `b`, `c` are compressed to one of bias `(1 - 2 ε) (a + b + c - a b c) / 2`. For qubits
of the same bias `δ` this is `f^[L] δ`, `f δ = (1 - 2 ε) (3 δ - δ ^ 3) / 2` (`treeBias_const`), and
`coolBias^[L] δ → 1` without faults. The proof is the probability computation
`rootProb_eq`: the root is the noisy majority of three independent roots (`runC_succ_root`).

**Noisy cooling.** For `0 ≤ ε < 1 / 6` and every `0 < δ ≤ 1` the bias tends to
`δ* = √(3 - 2 / (1 - 2 ε))` (`tendsto_noisyBias`), the residual error `(1 - δ*) / 2` is at most
`3 ε` (`fixedBias_error_le`), and the root of the noisy circuit converges accordingly
(`tendsto_margRoot_outState`). For `1 / 6 ≤ ε ≤ 1 / 2` a compression never increases a bias
(`noisyBias_le`): the three-bit scheme has the noise threshold `ε = 1 / 6`. This is the analysis
the book omits ("new errors during the algorithmic cooling procedure will ruin it. Precisely how
much lower the threshold must be is at present unknown", p. 295), for this scheme and
stochastic gate faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294–295.

## Main definitions

* `NonUnitalQubit.IsPosTP`, `NonUnitalQubit.factor`, `NonUnitalQubit.half`,
  `NonUnitalQubit.center`.
* `NonUnitalQubit.CIdx`, `NonUnitalQubit.Node`, `NonUnitalQubit.gates`, `NonUnitalQubit.gateFun`,
  `NonUnitalQubit.runC`, `NonUnitalQubit.circU`, `NonUnitalQubit.margRoot`,
  `NonUnitalQubit.inState`, `NonUnitalQubit.outState`, `NonUnitalQubit.noisyBias`,
  `NonUnitalQubit.treeBias`, `NonUnitalQubit.fixedBias`.

## Main statements

* `NonUnitalQubit.IsPosTP.isContraction`, `NonUnitalQubit.factor_lt_one_iff`,
  `NonUnitalQubit.IsPosTP.relax`, `NonUnitalQubit.nonUnital_relax`.
* `NonUnitalQubit.length_gates`, `NonUnitalQubit.runC_succ_root`, `NonUnitalQubit.rootProb_eq`,
  `NonUnitalQubit.margRoot_outState`, `NonUnitalQubit.margRoot_cool`,
  `NonUnitalQubit.treeBias_const`, `NonUnitalQubit.coolBias_iterate_le_treeBias`.
* `NonUnitalQubit.tendsto_noisyBias`, `NonUnitalQubit.fixedBias_error_le`,
  `NonUnitalQubit.noisyBias_le`, `NonUnitalQubit.tendsto_margRoot_outState`.

## Not formalized

The contraction is stated in the Hilbert-Schmidt norm, which on a qubit is equivalent to the
trace norm; the trace-distance form is not stated. The cooling circuit is analysed for diagonal
inputs (the fixed point of a non-unital qubit channel in its eigenbasis) and for faults that
flip the output of a gate. The noise on every qubit after every gate and the waiting before the
cooling are in `FTQCLean.FT.Noise.FreshAncillas.NonUnitalPreparation`, and the threshold theorem for
non-unital noise is in `FTQCLean.FT.Generic.NoiseThresholds.NonUnital`.
-/

open Matrix Finset FreshAncilla NonUnital
open scoped ComplexOrder

namespace NonUnitalQubit

/-! ### The Hilbert-Schmidt norm: two identities -/

section HS

variable {α : Type} [Fintype α]

/-- **The parallelogram law** for the squared Hilbert-Schmidt norm. -/
theorem hsNormSq_add_add_hsNormSq_sub (A B : Matrix α α ℂ) :
    hsNormSq (A + B) + hsNormSq (A - B) = 2 * hsNormSq A + 2 * hsNormSq B := by
  simp only [hsNormSq, Matrix.add_apply, Matrix.sub_apply, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Complex.normSq_add, Complex.normSq_sub]
  ring

/-- For Hermitian `H` and `K`, `‖H + i K‖² = ‖H‖² + ‖K‖²`: the cross term is the imaginary part
of `tr (H K)`, which is real. -/
theorem hsNormSq_add_I_smul {H K : Matrix α α ℂ} (hH : Hᴴ = H) (hK : Kᴴ = K) :
    hsNormSq (H + Complex.I • K) = hsNormSq H + hsNormSq K := by
  have hH' : ∀ x y, H y x = star (H x y) := fun x y => by
    conv_lhs => rw [← hH]
    rfl
  have hK' : ∀ x y, K y x = star (K x y) := fun x y => by
    conv_lhs => rw [← hK]
    rfl
  set g : α → α → ℝ := fun x y => (H x y * star (Complex.I * K x y)).re with hg
  have hanti : ∀ x y, g y x = - g x y := by
    intro x y
    simp only [hg]
    rw [hH' x y, hK' x y]
    generalize H x y = a
    generalize K x y = b
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im]
    ring
  have hsum : ∑ x, ∑ y, g x y = 0 := by
    have h1 : ∑ x, ∑ y, g x y = ∑ x, ∑ y, g y x := Finset.sum_comm
    have h2 : ∑ x, ∑ y, g y x = ∑ x, ∑ y, -g x y :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => hanti x y
    simp only [sum_neg_distrib] at h2
    linarith
  have : hsNormSq (H + Complex.I • K) = hsNormSq H + hsNormSq K + 2 * ∑ x, ∑ y, g x y := by
    simp only [hsNormSq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Complex.normSq_add, Complex.normSq_mul, Complex.normSq_I, one_mul, hg]
    rfl
  rw [this, hsum, mul_zero, add_zero]

end HS

/-! ### Positive trace-preserving qubit maps -/

/-- A positive, trace-preserving, Hermiticity-preserving linear map on a qubit (every quantum
channel is one, `isPosTP_map`). -/
structure IsPosTP (Φ : QubitMat →ₗ[ℂ] QubitMat) : Prop where
  trace_map : ∀ X, (Φ X).trace = X.trace
  posSemidef_map : ∀ ρ : QubitMat, ρ.PosSemidef → (Φ ρ).PosSemidef
  conjTranspose_map : ∀ X : QubitMat, (Φ X)ᴴ = Φ Xᴴ

/-- Every quantum channel on a qubit (a trace-preserving Kraus family) is a positive
trace-preserving map. -/
theorem isPosTP_map {K : KrausFamily (ZMod 2) (ZMod 2)} (hK : K.IsTP) : IsPosTP K.map where
  trace_map := KrausFamily.isTP_iff_forall_trace_map.mp hK
  posSemidef_map ρ hρ := by
    rw [KrausFamily.map_apply]
    exact Matrix.posSemidef_sum _ fun i _ => hρ.mul_mul_conjTranspose_same (K.op i)
  conjTranspose_map X := by
    simp only [KrausFamily.map_apply, conjTranspose_sum, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The maximally mixed state `I / 2`. -/
noncomputable def half : QubitMat := (1 / 2 : ℂ) • 1

/-- The image `Φ (I / 2)` of the maximally mixed state; `Φ` is unital when it is `I / 2`. -/
noncomputable def center (Φ : QubitMat →ₗ[ℂ] QubitMat) : QubitMat := Φ half

/-- **The contraction factor** of a qubit map: `1 - 2 ‖Φ (I / 2) - I / 2‖²`. In Bloch
coordinates, `Φ (I / 2) = (I + t · σ) / 2` and the factor is `1 - |t| ^ 2`. -/
noncomputable def factor (Φ : QubitMat →ₗ[ℂ] QubitMat) : ℝ := 1 - 2 * hsNormSq (center Φ - half)

theorem trace_half : half.trace = 1 := by
  simp [half]

theorem half_conjTranspose : halfᴴ = half := by
  simp [half, conjTranspose_smul]

/-- For a matrix of trace one, `‖τ‖² = ‖τ - I / 2‖² + 1 / 2`. -/
theorem hsNormSq_eq_of_trace_eq_one {τ : QubitMat} (hτ : τ.trace = 1) (hτh : τᴴ = τ) :
    hsNormSq τ = hsNormSq (τ - half) + 1 / 2 := by
  rw [trace_qubit] at hτ
  have h0 : (τ 0 0).im = 0 := by
    have := congrFun (congrFun hτh 0) 0
    simp only [conjTranspose_apply, RCLike.star_def] at this
    exact Complex.conj_eq_iff_im.mp this
  have hre := congrArg Complex.re hτ
  simp only [Complex.add_re, Complex.one_re] at hre
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [hsNormSq_qubit, half, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    one_apply_ne h01, one_apply_ne h01.symm, smul_eq_mul, mul_zero, sub_zero, mul_one]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  norm_num
  nlinarith

/-! ### The square of a Hermitian traceless qubit operator -/

theorem herm_entries {X : QubitMat} (hX : Xᴴ = X) :
    X 1 0 = star (X 0 1) ∧ star (X 0 0) = X 0 0 ∧ star (X 1 1) = X 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun (congrFun hX 1) 0
    simpa [conjTranspose_apply] using this.symm
  · have := congrFun (congrFun hX 0) 0
    simpa [conjTranspose_apply] using this
  · have := congrFun (congrFun hX 1) 1
    simpa [conjTranspose_apply] using this

/-- A Hermitian traceless qubit operator squares to a multiple of the identity:
`X ^ 2 = (‖X‖² / 2) I`. -/
theorem mul_self_eq {X : QubitMat} (hX : Xᴴ = X) (htr : X.trace = 0) :
    X * X = ((hsNormSq X / 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨h10, h00, h11⟩ := herm_entries hX
  rw [trace_qubit] at htr
  have e11 : X 1 1 = -X 0 0 := by linear_combination htr
  have hn0 : (Complex.normSq (X 0 0) : ℂ) = X 0 0 * X 0 0 := by
    rw [← Complex.mul_conj]; congr 1
  have hn1 : (Complex.normSq (X 0 1) : ℂ) = X 0 1 * star (X 0 1) := by
    rw [← Complex.mul_conj]; rfl
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  have hn : hsNormSq X / 2 = Complex.normSq (X 0 0) + Complex.normSq (X 0 1) := by
    rw [hsNormSq_qubit, h10, e11, Complex.normSq_neg]
    simp only [RCLike.star_def, Complex.normSq_conj]
    ring
  rw [hn]
  simp only [RCLike.star_def] at hn1 h10
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [Matrix.mul_apply, F2.sum_eq, h10, e11, Matrix.smul_apply, one_apply_eq,
      one_apply_ne h01, one_apply_ne h01.symm, smul_eq_mul, mul_one, mul_zero] <;>
    push_cast
  · linear_combination (-1 : ℂ) * hn0 - hn1
  · ring
  · ring
  · linear_combination (-1 : ℂ) * hn0 - hn1

/-- A Hermitian idempotent is positive semidefinite. -/
theorem posSemidef_of_idem {P : QubitMat} (hP : Pᴴ = P) (hPP : P * P = P) : P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hP, hPP] at this

/-- `(1 + s Y) / 2` is a projection when `Y ^ 2 = 1` and `s ^ 2 = 1`. -/
theorem idem_of_sq {Y : QubitMat} (hYY : Y * Y = 1) {s : ℂ} (hs : s * s = 1) :
    ((1 / 2 : ℂ) • (1 + s • Y)) * ((1 / 2 : ℂ) • (1 + s • Y)) = (1 / 2 : ℂ) • (1 + s • Y) := by
  have h : (1 + s • Y) * (1 + s • Y) = (2 : ℂ) • (1 + s • Y) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, smul_mul_smul_comm, hs, hYY, one_smul, two_smul]
    abel
  rw [smul_mul_smul_comm, h, smul_smul]
  norm_num

theorem conjTranspose_proj {Y : QubitMat} (hY : Yᴴ = Y) (s : ℝ) :
    ((1 / 2 : ℂ) • (1 + (s : ℂ) • Y))ᴴ = (1 / 2 : ℂ) • (1 + (s : ℂ) • Y) := by
  simp [conjTranspose_smul, conjTranspose_add, hY]

theorem trace_proj {Y : QubitMat} (hY : Y.trace = 0) (s : ℂ) :
    ((1 / 2 : ℂ) • (1 + s • Y)).trace = 1 := by
  rw [trace_smul, trace_add, trace_smul, hY, trace_one]
  simp

variable {Φ : QubitMat →ₗ[ℂ] QubitMat}

theorem IsPosTP.trace_center (h : IsPosTP Φ) : (center Φ).trace = 1 := by
  rw [center, h.trace_map, trace_half]

theorem IsPosTP.center_conjTranspose (h : IsPosTP Φ) : (center Φ)ᴴ = center Φ := by
  rw [center, h.conjTranspose_map, half_conjTranspose]

theorem half_posSemidef : half.PosSemidef := by
  have : (0 : ℂ) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  exact Matrix.PosSemidef.one.smul this

theorem IsPosTP.posSemidef_center (h : IsPosTP Φ) : (center Φ).PosSemidef :=
  h.posSemidef_map _ half_posSemidef

/-- The contraction factor is nonnegative: `Φ (I / 2)` is a state, of purity at most one. -/
theorem IsPosTP.factor_nonneg (h : IsPosTP Φ) : 0 ≤ factor Φ := by
  have h1 := UpperBounds.hsNormSq_le_one h.posSemidef_center h.trace_center
  rw [hsNormSq_eq_of_trace_eq_one h.trace_center h.center_conjTranspose] at h1
  unfold factor
  linarith

/-- **A non-unital map contracts strictly**: the factor is below one exactly when `Φ` moves the
maximally mixed state. -/
theorem factor_lt_one_iff : factor Φ < 1 ↔ center Φ ≠ half := by
  unfold factor
  constructor
  · intro h he
    rw [he, sub_self, hsNormSq_zero] at h
    linarith
  · intro h
    have h0 := hsNormSq_nonneg (center Φ - half)
    have hne : hsNormSq (center Φ - half) ≠ 0 := fun he =>
      h (sub_eq_zero.mp (eq_zero_of_hsNormSq_eq_zero he))
    have := lt_of_le_of_ne h0 (Ne.symm hne)
    linarith

/-- The contraction estimate for a Hermitian traceless operator: writing `X = λ (P₊ - P₋)` with
the spectral projections `P± = (I ± X / λ) / 2`, the images `Φ P±` are states with
`Φ P₊ + Φ P₋ = 2 Φ (I / 2)`, and the parallelogram law bounds `‖Φ P₊ - Φ P₋‖²` by
`4 (1 - ‖Φ (I / 2)‖²)`. -/
theorem IsPosTP.hsNormSq_map_le_of_herm (h : IsPosTP Φ) {X : QubitMat} (hX : Xᴴ = X)
    (htr : X.trace = 0) : hsNormSq (Φ X) ≤ factor Φ * hsNormSq X := by
  by_cases h0 : hsNormSq X = 0
  · rw [eq_zero_of_hsNormSq_eq_zero h0, map_zero, hsNormSq_zero, mul_zero]
  have hpos : 0 < hsNormSq X / 2 := by
    have := hsNormSq_nonneg X
    have : 0 < hsNormSq X := lt_of_le_of_ne this (Ne.symm h0)
    linarith
  set lam := √(hsNormSq X / 2) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr hpos
  have hlam2 : lam ^ 2 = hsNormSq X / 2 := Real.sq_sqrt hpos.le
  set Y : QubitMat := ((1 / lam : ℝ) : ℂ) • X with hYdef
  have hXY : X = ((lam : ℝ) : ℂ) • Y := by
    rw [hYdef, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hlam0.ne', Complex.ofReal_one,
      one_smul]
  have hYh : Yᴴ = Y := by
    rw [hYdef, conjTranspose_smul, hX]
    simp [Complex.conj_ofReal]
  have hYtr : Y.trace = 0 := by rw [hYdef, trace_smul, htr, smul_zero]
  have hYY : Y * Y = 1 := by
    have hc : ((1 / lam : ℝ) : ℂ) * ((1 / lam : ℝ) : ℂ) * ((lam ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
        show 1 / lam * (1 / lam) * lam ^ 2 = 1 by field_simp, Complex.ofReal_one]
    rw [hYdef, smul_mul_smul_comm, mul_self_eq hX htr, smul_smul, ← hlam2, hc, one_smul]
  set Pp : QubitMat := (1 / 2 : ℂ) • (1 + ((1 : ℝ) : ℂ) • Y)
  set Pm : QubitMat := (1 / 2 : ℂ) • (1 + ((-1 : ℝ) : ℂ) • Y)
  have hPp : Pp.PosSemidef := posSemidef_of_idem (conjTranspose_proj hYh 1)
    (idem_of_sq hYY (by norm_num))
  have hPm : Pm.PosSemidef := posSemidef_of_idem (conjTranspose_proj hYh (-1))
    (idem_of_sq hYY (by norm_num))
  have hsum : Pp + Pm = (2 : ℂ) • half := by
    simp only [Pp, Pm, half, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul]
    module
  have hdiff : Pp - Pm = Y := by
    simp only [Pp, Pm, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul]
    module
  have ha := UpperBounds.hsNormSq_le_one (h.posSemidef_map _ hPp)
    (by rw [h.trace_map]; exact trace_proj hYtr _)
  have hb := UpperBounds.hsNormSq_le_one (h.posSemidef_map _ hPm)
    (by rw [h.trace_map]; exact trace_proj hYtr _)
  have hpar := hsNormSq_add_add_hsNormSq_sub (Φ Pp) (Φ Pm)
  rw [← map_add, ← map_sub, hsum, hdiff, map_smul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    hsNormSq_smul] at hpar
  have hc := hsNormSq_eq_of_trace_eq_one h.trace_center h.center_conjTranspose
  rw [center] at hc
  have hΦX : hsNormSq (Φ X) = lam ^ 2 * hsNormSq (Φ Y) := by
    conv_lhs => rw [hXY]
    rw [map_smul, hsNormSq_smul]
  have hY : hsNormSq (Φ Y) ≤ 2 * factor Φ := by
    unfold factor center
    linarith
  rw [hΦX, hlam2]
  calc hsNormSq X / 2 * hsNormSq (Φ Y) ≤ hsNormSq X / 2 * (2 * factor Φ) :=
        mul_le_mul_of_nonneg_left hY hpos.le
    _ = factor Φ * hsNormSq X := by ring

/-- **Every positive trace-preserving qubit map is a contraction** of the traceless matrices,
with factor `1 - 2 ‖Φ (I / 2) - I / 2‖²` in the squared Hilbert-Schmidt norm. A complex traceless
`X` is `A + i B` with `A`, `B` Hermitian traceless, and both norms split. -/
theorem IsPosTP.isContraction (h : IsPosTP Φ) : IsContraction Φ (factor Φ) where
  trace_map := h.trace_map
  contract X hX := by
    set A : QubitMat := (1 / 2 : ℂ) • (X + Xᴴ)
    set B : QubitMat := (-Complex.I / 2) • (X - Xᴴ)
    have htrH : Xᴴ.trace = 0 := by rw [trace_conjTranspose, hX, star_zero]
    have hA : Aᴴ = A := by
      simp only [A, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      rw [show star (1 / 2 : ℂ) = 1 / 2 by simp]
      abel_nf
    have hB : Bᴴ = B := by
      simp only [B, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      rw [show star (-Complex.I / 2) = Complex.I / 2 by
        simp [star_div₀, Complex.conj_I]]
      rw [show Xᴴ - X = -(X - Xᴴ) by abel, smul_neg, ← neg_smul]
      congr 1
      ring
    have hAtr : A.trace = 0 := by simp [A, trace_add, hX, htrH]
    have hBtr : B.trace = 0 := by simp [B, trace_sub, hX, htrH]
    have hXAB : X = A + Complex.I • B := by
      simp only [A, B, smul_smul]
      have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; ring
      rw [this]
      module
    have hΦ : Φ X = Φ A + Complex.I • Φ B := by
      conv_lhs => rw [hXAB]
      rw [map_add, Φ.map_smul Complex.I B]
    have hΦA : (Φ A)ᴴ = Φ A := by rw [h.conjTranspose_map, hA]
    have hΦB : (Φ B)ᴴ = Φ B := by rw [h.conjTranspose_map, hB]
    rw [hΦ, hsNormSq_add_I_smul hΦA hΦB, hXAB, hsNormSq_add_I_smul hA hB, mul_add]
    exact add_le_add (h.hsNormSq_map_le_of_herm hA hAtr) (h.hsNormSq_map_le_of_herm hB hBtr)

/-- The iterates of a positive map from the maximally mixed state are states. -/
theorem IsPosTP.posSemidef_iterate_half (h : IsPosTP Φ) (k : ℕ) : (Φ^[k] half).PosSemidef := by
  induction k with
  | zero => exact half_posSemidef
  | succ k ih => rw [Function.iterate_succ_apply']; exact h.posSemidef_map _ ih

/-- The entries converge when the Hilbert-Schmidt distance does. -/
theorem tendsto_of_hsNormSq {σ : ℕ → QubitMat} {ρ : QubitMat}
    (h : Filter.Tendsto (fun k => hsNormSq (σ k - ρ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto σ Filter.atTop (nhds ρ) := by
  have hs : Filter.Tendsto (fun k => √(hsNormSq (σ k - ρ))) Filter.atTop (nhds 0) := by
    simpa using h.sqrt
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hs
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt (by simpa using entry_normSq_le_hsNormSq (σ k - ρ) x y)

/-- **The fixed point is a state**: it is the limit of the states `Φ^k (I / 2)`, and positive
semidefinite matrices form a closed set. -/
theorem IsPosTP.posSemidef_of_fixed (h : IsPosTP Φ) (hμ : factor Φ < 1) {ρ : QubitMat}
    (hρ : ρ.trace = 1) (hρf : Φ ρ = ρ) : ρ.PosSemidef := by
  have hT := tendsto_of_hsNormSq (h.isContraction.tendsto_hsNormSq_iterate_sub h.factor_nonneg
    hμ hρ hρf trace_half)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hT
    (Filter.Eventually.of_forall h.posSemidef_iterate_half)

/-- **Every non-unital qubit channel relaxes to a unique non-maximally-mixed state** (Gottesman,
Section 15.4.3, p. 294: "One property of non-unital channels (at least when acting on qubits) is
that it can be arranged that if the channel is repeatedly applied to the qubit ..., the state of
the qubit will approach exponentially close to some fixed point. For the amplitude damping
channel, the fixed point is the state `|0⟩`, but for other non-unital channels, it can be any
non-maximally mixed state"). Let `Φ` be a positive trace-preserving qubit map (for instance a
quantum channel, `nonUnital_relax`) with `Φ (I / 2) ≠ I / 2`. Then `Φ` contracts the traceless
matrices by the factor `μ = 1 - 2 ‖Φ (I / 2) - I / 2‖² < 1` in the squared Hilbert-Schmidt norm,
already in one step; it has a unique fixed point of trace one, which is a state and is not
maximally mixed; and every matrix of trace one approaches it at the rate `μ ^ k`. -/
theorem IsPosTP.relax (h : IsPosTP Φ) (hnon : Φ half ≠ half) :
    factor Φ < 1 ∧ ∃ ρ : QubitMat, ρ.PosSemidef ∧ ρ.trace = 1 ∧ Φ ρ = ρ ∧ ρ ≠ half ∧
      (∀ σ : QubitMat, σ.trace = 1 → Φ σ = σ → σ = ρ) ∧
      ∀ σ : QubitMat, σ.trace = 1 → ∀ k,
        hsNormSq (Φ^[k] σ - ρ) ≤ factor Φ ^ k * hsNormSq (σ - ρ) := by
  have hμ : factor Φ < 1 := factor_lt_one_iff.mpr hnon
  obtain ⟨ρ, hρ, hρf, hne, huniq, hconv⟩ :=
    h.isContraction.exists_unique_attracting_fixedPoint h.factor_nonneg hμ trace_half hnon
  exact ⟨hμ, ρ, h.posSemidef_of_fixed hμ hρ hρf, hρ, hρf, hne, huniq, hconv⟩

/-- **Non-unital qubit channels**, in Kraus form: `nonUnital_relax` for every trace-preserving
Kraus family on a qubit that does not fix `I / 2`. -/
theorem nonUnital_relax {K : KrausFamily (ZMod 2) (ZMod 2)} (hK : K.IsTP)
    (hnon : K.map half ≠ half) :
    factor K.map < 1 ∧ ∃ ρ : QubitMat, ρ.PosSemidef ∧ ρ.trace = 1 ∧ K.map ρ = ρ ∧ ρ ≠ half ∧
      (∀ σ : QubitMat, σ.trace = 1 → K.map σ = σ → σ = ρ) ∧
      ∀ σ : QubitMat, σ.trace = 1 → ∀ k,
        hsNormSq (K.map^[k] σ - ρ) ≤ factor K.map ^ k * hsNormSq (σ - ρ) :=
  (isPosTP_map hK).relax hnon

/-- Unital maps do not contract: the factor of a map fixing `I / 2` is `1`. -/
theorem factor_eq_one_of_unital (hu : Φ half = half) : factor Φ = 1 := by
  simp [factor, center, hu, hsNormSq_zero]

/-- Amplitude damping with `p > 0` is non-unital, so `nonUnital_relax` applies to it (its fixed
point is `|0⟩`, `NonUnital.map_amplitudeDamping_ground`). -/
theorem amplitudeDamping_nonUnital {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).map half ≠ half := by
  intro he
  have h0 := (map_amplitudeDampingChannel_apply hp.le hp1 half).1
  rw [he] at h0
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [half, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h0
  have : (p : ℂ) = 0 := by linear_combination -2 * h0
  exact hp.ne' (by exact_mod_cast this)

/-! ### Algorithmic cooling as one circuit on `3 ^ L` qubits -/

section Circuit

/-- The qubits of the `L`-level cooling circuit: one qubit for `L = 0`, and three blocks of the
`L`-level qubits for `L + 1`. There are `3 ^ L` of them (`card_cIdx`). -/
def CIdx : ℕ → Type
  | 0 => Unit
  | L + 1 => Fin 3 × CIdx L

instance instFintypeCIdx : ∀ L, Fintype (CIdx L)
  | 0 => inferInstanceAs (Fintype Unit)
  | L + 1 => letI := instFintypeCIdx L; inferInstanceAs (Fintype (Fin 3 × CIdx L))

instance instDecEqCIdx : ∀ L, DecidableEq (CIdx L)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | L + 1 => letI := instDecEqCIdx L; inferInstanceAs (DecidableEq (Fin 3 × CIdx L))

theorem card_cIdx : ∀ L, Fintype.card (CIdx L) = 3 ^ L
  | 0 => rfl
  | L + 1 => by
    change Fintype.card (Fin 3 × CIdx L) = _
    rw [Fintype.card_prod, Fintype.card_fin, card_cIdx L, pow_succ]
    ring

/-- The qubit `i` of the block `j` of the level `L + 1`. -/
def pair {L : ℕ} (j : Fin 3) (i : CIdx L) : CIdx (L + 1) := ((j, i) : Fin 3 × CIdx L)

@[simp]
theorem pair_inj {L : ℕ} {j j' : Fin 3} {i i' : CIdx L} : pair j i = pair j' i' ↔ j = j' ∧ i = i' :=
  Iff.of_eq (Prod.mk.injEq _ _ _ _)

theorem prod_cIdx_succ {L : ℕ} {M : Type} [CommMonoid M] (f : CIdx (L + 1) → M) :
    ∏ q, f q = ∏ j : Fin 3, ∏ i : CIdx L, f (pair j i) :=
  Fintype.prod_prod_type (f := fun q : Fin 3 × CIdx L => f q)

/-- The output qubit of the cooling circuit: the root of the ternary tree. -/
def root : ∀ L, CIdx L
  | 0 => ()
  | L + 1 => pair 0 (root L)

/-- The compression gates of the `L`-level circuit, one per internal node of the ternary tree:
none for `L = 0`, and for `L + 1` the gates of the three blocks and the top gate. -/
def Node : ℕ → Type
  | 0 => Empty
  | L + 1 => Option (Fin 3 × Node L)

instance instFintypeNode : ∀ L, Fintype (Node L)
  | 0 => inferInstanceAs (Fintype Empty)
  | L + 1 => letI := instFintypeNode L; inferInstanceAs (Fintype (Option (Fin 3 × Node L)))

instance instDecEqNode : ∀ L, DecidableEq (Node L)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | L + 1 => letI := instDecEqNode L; inferInstanceAs (DecidableEq (Option (Fin 3 × Node L)))

/-- The gate `n` of the block `j`, as a gate of the level `L + 1`. -/
def nsome {L : ℕ} (j : Fin 3) (n : Node L) : Node (L + 1) := (some (j, n) : Option (Fin 3 × Node L))

/-- The top gate of the level `L + 1`. -/
def ntop {L : ℕ} : Node (L + 1) := (none : Option (Fin 3 × Node L))

theorem prod_node_succ {L : ℕ} {M : Type} [CommMonoid M] (f : Node (L + 1) → M) :
    ∏ n, f n = f ntop * ∏ j : Fin 3, ∏ n : Node L, f (nsome j n) := by
  have h1 := Fintype.prod_option (f := fun o : Option (Fin 3 × Node L) => f o)
  have h2 := Fintype.prod_prod_type (f := fun q : Fin 3 × Node L => f (some q))
  exact h1.trans (congrArg _ h2)

/-- A gate of the circuit: the three-qubit compression on the qubits `a`, `b`, `c` (the majority
is written into `a`), labelled by its node (which indexes its fault). -/
abbrev Gate (L : ℕ) := CIdx L × CIdx L × CIdx L × Node L

/-- A gate of a block, placed in the block `j` of the next level. -/
def embed {L : ℕ} (j : Fin 3) (g : Gate L) : Gate (L + 1) :=
  (pair j g.1, pair j g.2.1, pair j g.2.2.1, nsome j g.2.2.2)

/-- The top gate of the level `L + 1`: the compression of the roots of the three blocks. -/
def topGate (L : ℕ) : Gate (L + 1) :=
  (pair 0 (root L), pair 1 (root L), pair 2 (root L), ntop)

/-- **The recursive cooling circuit** (Gottesman, Section 15.4.3, p. 295): the circuit of the
level `L + 1` runs the level-`L` circuit on each of three blocks and then compresses the three
cooled roots. -/
def gates : ∀ L, List (Gate L)
  | 0 => []
  | L + 1 => (gates L).map (embed 0) ++ (gates L).map (embed 1) ++ (gates L).map (embed 2) ++
      [topGate L]

/-- The circuit has `(3 ^ L - 1) / 2` gates: `2 N_L + 1 = 3 ^ L`. -/
theorem length_gates : ∀ L, 2 * (gates L).length + 1 = 3 ^ L
  | 0 => rfl
  | L + 1 => by
    have := length_gates L
    simp only [gates, List.length_append, List.length_map, List.length_cons, List.length_nil]
    rw [pow_succ]
    omega

/-- Bit strings on the qubits (computational basis states). -/
abbrev Bits (L : ℕ) := CIdx L → ZMod 2

/-- The faults of the circuit: a bit flip of the output `a` of every gate. -/
abbrev Coins (L : ℕ) := Node L → ZMod 2

/-- **A compression gate on basis states**: the bits `(x a, x b, x c)` are permuted by the
three-bit compression (`NonUnital.compPerm`, exchanging `011` and `100`, so that `a` receives
the majority), and the output `a` is then flipped by the fault bit of the gate. -/
def gateFun {L : ℕ} (g : Gate L) (e : Coins L) (x : Bits L) : Bits L :=
  Function.update (Function.update (Function.update x g.2.2.1
    (compPerm (x g.1, x g.2.1, x g.2.2.1)).2.2) g.2.1 (compPerm (x g.1, x g.2.1, x g.2.2.1)).2.1)
    g.1 ((compPerm (x g.1, x g.2.1, x g.2.2.1)).1 + e g.2.2.2)

/-- The run of a list of gates (the first gate acts first). -/
def runC {L : ℕ} (G : List (Gate L)) (e : Coins L) (x : Bits L) : Bits L :=
  G.foldl (fun x g => gateFun g e x) x

theorem runC_append {L : ℕ} (A B : List (Gate L)) (e : Coins L) (x : Bits L) :
    runC (A ++ B) e x = runC B e (runC A e x) := by
  simp [runC, List.foldl_append]

/-- The block `j` of a bit string of the level `L + 1`. -/
def block {L : ℕ} (j : Fin 3) (x : Bits (L + 1)) : Bits L := fun i => x (pair j i)

/-- The faults of the gates of the block `j`. -/
def cblock {L : ℕ} (j : Fin 3) (e : Coins (L + 1)) : Coins L := fun n => e (nsome j n)

theorem block_gateFun_embed {L : ℕ} (j j' : Fin 3) (g : Gate L) (e : Coins (L + 1))
    (x : Bits (L + 1)) :
    block j' (gateFun (embed j g) e x) =
      if j' = j then gateFun g (cblock j e) (block j x) else block j' x := by
  funext i
  by_cases h : j' = j
  · subst h
    simp [block, gateFun, embed, cblock, Function.update_apply]
  · simp [block, gateFun, embed, h]

theorem block_runC_embed {L : ℕ} (j j' : Fin 3) (G : List (Gate L)) (e : Coins (L + 1))
    (x : Bits (L + 1)) :
    block j' (runC (G.map (embed j)) e x) =
      if j' = j then runC G (cblock j e) (block j x) else block j' x := by
  induction G generalizing x with
  | nil => by_cases h : j' = j <;> simp [runC, h]
  | cons g G ih =>
    simp only [List.map_cons, runC, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases h : j' = j
    · subst h
      simp [block_gateFun_embed]
    · simp [h, block_gateFun_embed]

/-- The blocks after the gates of the blocks: each block has run the level-`L` circuit. -/
theorem block_runC_blocks {L : ℕ} (j : Fin 3) (e : Coins (L + 1)) (x : Bits (L + 1)) :
    block j (runC ((gates L).map (embed 0) ++ (gates L).map (embed 1) ++
      (gates L).map (embed 2)) e x) = runC (gates L) (cblock j e) (block j x) := by
  rw [runC_append, runC_append]
  fin_cases j <;> simp [block_runC_embed]

theorem gateFun_topGate_root {L : ℕ} (e : Coins (L + 1)) (y : Bits (L + 1)) :
    gateFun (topGate L) e y (root (L + 1)) =
      (compPerm (y (pair 0 (root L)), y (pair 1 (root L)), y (pair 2 (root L)))).1 + e ntop := by
  simp [gateFun, topGate, root]

/-- **The output of the circuit is the noisy majority tree**: the root of the level `L + 1` is the
majority of the three roots of the blocks, flipped by the fault of the top gate. -/
theorem runC_succ_root {L : ℕ} (e : Coins (L + 1)) (x : Bits (L + 1)) :
    runC (gates (L + 1)) e x (root (L + 1)) =
      (compPerm (runC (gates L) (cblock 0 e) (block 0 x) (root L),
        runC (gates L) (cblock 1 e) (block 1 x) (root L),
        runC (gates L) (cblock 2 e) (block 2 x) (root L))).1 + e ntop := by
  have hb := fun j => congrFun (block_runC_blocks j e x) (root L)
  simp only [block] at hb
  rw [gates, runC_append]
  simp only [runC, List.foldl_cons, List.foldl_nil] at hb ⊢
  rw [gateFun_topGate_root, hb 0, hb 1, hb 2]

end Circuit

/-! ### The marginal of the output qubit -/

section Prob

/-- The probability of the basis state `a` of a qubit of bias `δ`, as a real number. -/
noncomputable def prR (δ : ℝ) (a : ZMod 2) : ℝ := if a = 0 then (1 + δ) / 2 else (1 - δ) / 2

theorem pr_eq_prR (δ : ℝ) (a : ZMod 2) : pr δ a = (prR δ a : ℂ) := by
  unfold pr prR
  split_ifs <;> rfl

/-- The probability of the fault bit `b` of a gate faulty with probability `ε`. -/
noncomputable def flipW (ε : ℝ) (b : ZMod 2) : ℝ := if b = 0 then 1 - ε else ε

/-- The probability of the input `x`: independent qubits, `q` of bias `δ q`. -/
noncomputable def wIn {L : ℕ} (δ : CIdx L → ℝ) (x : Bits L) : ℝ := ∏ q, prR (δ q) (x q)

/-- The probability of the faults `e`: every gate independently faulty with probability `ε`. -/
noncomputable def wFault {L : ℕ} (ε : ℝ) (e : Coins L) : ℝ := ∏ n, flipW ε (e n)

/-- The bias after one noisy compression: the compression gives `(3 δ - δ ^ 3) / 2`, and a flip
with probability `ε` multiplies the bias by `1 - 2 ε`. -/
noncomputable def noisyBias (ε δ : ℝ) : ℝ := (1 - 2 * ε) * coolBias δ

/-- The bias after one noisy compression of three qubits of the biases `a`, `b`, `c`. -/
noncomputable def mergeBias (ε a b c : ℝ) : ℝ := (1 - 2 * ε) * ((a + b + c - a * b * c) / 2)

theorem mergeBias_self (ε δ : ℝ) : mergeBias ε δ δ δ = noisyBias ε δ := by
  unfold mergeBias noisyBias coolBias
  ring

/-- **The bias of the output qubit of the `L`-level circuit**, for inputs `q` of the biases `δ q`
and gates faulty with probability `ε`. -/
noncomputable def treeBias (ε : ℝ) : ∀ {L : ℕ}, (CIdx L → ℝ) → ℝ
  | 0, δ => δ (root 0)
  | _ + 1, δ => mergeBias ε (treeBias ε fun i => δ (pair 0 i)) (treeBias ε fun i => δ (pair 1 i))
      (treeBias ε fun i => δ (pair 2 i))

/-- For inputs of the same bias the output has the bias of the `L`-fold recursion. -/
theorem treeBias_const (ε δ : ℝ) : ∀ L : ℕ,
    treeBias ε (fun _ : CIdx L => δ) = (noisyBias ε)^[L] δ
  | 0 => rfl
  | L + 1 => by rw [treeBias, treeBias_const ε δ L, mergeBias_self, Function.iterate_succ_apply']

/-- **Purer inputs give a purer output**: for inputs of biases between `r` and `1` the output of the
circuit without faults has at least the bias that it has for inputs of bias `r`. -/
theorem coolBias_iterate_le_treeBias {r : ℝ} (hr : 0 ≤ r) : ∀ {L : ℕ} {δ : CIdx L → ℝ},
    (∀ i, r ≤ δ i) → (∀ i, δ i ≤ 1) →
      0 ≤ coolBias^[L] r ∧ coolBias^[L] r ≤ treeBias 0 δ ∧ treeBias 0 δ ≤ 1
  | 0, _, h, h' => ⟨hr, h _, h' _⟩
  | L + 1, δ, h, h' => by
    obtain ⟨h0, a1, a2⟩ := coolBias_iterate_le_treeBias hr (δ := fun i => δ (pair 0 i))
      (fun i => h _) fun i => h' _
    obtain ⟨-, b1, b2⟩ := coolBias_iterate_le_treeBias hr (δ := fun i => δ (pair 1 i))
      (fun i => h _) fun i => h' _
    obtain ⟨-, c1, c2⟩ := coolBias_iterate_le_treeBias hr (δ := fun i => δ (pair 2 i))
      (fun i => h _) fun i => h' _
    rw [Function.iterate_succ_apply', treeBias]
    generalize treeBias 0 (fun i => δ (pair 0 i)) = a at a1 a2
    generalize treeBias 0 (fun i => δ (pair 1 i)) = b at b1 b2
    generalize treeBias 0 (fun i => δ (pair 2 i)) = c at c1 c2
    generalize coolBias^[L] r = x at h0 a1 b1 c1
    unfold coolBias mergeBias
    have hx : x ≤ 1 := a1.trans a2
    have hbc : b * c ≤ 1 := (mul_le_of_le_one_left (h0.trans c1) b2).trans c2
    have hxc : x * c ≤ 1 := (mul_le_of_le_one_left (h0.trans c1) hx).trans c2
    have hxx : x * x ≤ 1 := (mul_le_of_le_one_left h0 hx).trans hx
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_nonneg h0 (sub_nonneg.2 hxx), show x ^ 3 = x * (x * x) by ring]
    · linarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 hbc),
        mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hxc),
        mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 hxx),
        show (a - x) * (1 - b * c) + (b - x) * (1 - x * c) + (c - x) * (1 - x * x) =
          a + b + c - a * b * c - (3 * x - x ^ 3) by ring]
    · linarith [mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 hbc),
        mul_nonneg (sub_nonneg.2 b2) (sub_nonneg.2 c2),
        show (1 - a) * (1 - b * c) + (1 - b) * (1 - c) = 2 - (a + b + c - a * b * c) by ring]

/-- The probability that the output qubit of the `L`-level circuit is `a`, for inputs `q` of the
biases `δ q` and gates faulty with probability `ε`. -/
noncomputable def rootProb {L : ℕ} (δ : CIdx L → ℝ) (ε : ℝ) (a : ZMod 2) : ℝ :=
  ∑ x : Bits L, ∑ e : Coins L, wIn δ x * wFault ε e *
    if runC (gates L) e x (root L) = a then 1 else 0

theorem sum_push {Y : Type} [Fintype Y] (w : Y → ℝ) (r : Y → ZMod 2) (G : ZMod 2 → ℝ) :
    ∑ y, w y * G (r y) = ∑ b, (∑ y, w y * if r y = b then 1 else 0) * G b := by
  simp only [sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [mul_ite, ite_mul]

/-- The one-step identity: three independent qubits of the biases `δ₀`, `δ₁`, `δ₂`, compressed, and
the output flipped with probability `ε`, give a qubit of bias
`(1 - 2 ε) (δ₀ + δ₁ + δ₂ - δ₀ δ₁ δ₂) / 2`. -/
theorem sum_compress (ε δ₀ δ₁ δ₂ : ℝ) (a : ZMod 2) :
    ∑ t, flipW ε t * ∑ b₀, prR δ₀ b₀ * ∑ b₁, prR δ₁ b₁ * ∑ b₂, prR δ₂ b₂ *
      (if (compPerm (b₀, b₁, b₂)).1 + t = a then 1 else 0) = prR (mergeBias ε δ₀ δ₁ δ₂) a := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [F2.sum_eq, flipW, prR, compPerm, Equiv.swap_apply_def, mergeBias, h01,
      h01.symm, h11] <;> ring

theorem wIn_succ {L : ℕ} (δ : CIdx (L + 1) → ℝ) (x : Bits (L + 1)) :
    wIn δ x = wIn (fun i => δ (pair 0 i)) (block 0 x) * wIn (fun i => δ (pair 1 i)) (block 1 x) *
      wIn (fun i => δ (pair 2 i)) (block 2 x) := by
  rw [wIn, prod_cIdx_succ, Fin.prod_univ_three]
  rfl

theorem wFault_succ {L : ℕ} (ε : ℝ) (e : Coins (L + 1)) :
    wFault ε e = flipW ε (e ntop) *
      (wFault ε (cblock 0 e) * wFault ε (cblock 1 e) * wFault ε (cblock 2 e)) := by
  rw [wFault, prod_node_succ, Fin.prod_univ_three]
  rfl

/-- Rebuild a bit string of the level `L + 1` from its three blocks. -/
def unblock {L : ℕ} (y : Fin 3 → Bits L) : Bits (L + 1) :=
  fun q => y (q : Fin 3 × CIdx L).1 (q : Fin 3 × CIdx L).2

/-- Rebuild the faults of the level `L + 1` from the top fault and those of the blocks. -/
def uncblock {L : ℕ} (t : ZMod 2) (y : Fin 3 → Coins L) : Coins (L + 1) :=
  fun o => match (o : Option (Fin 3 × Node L)) with
    | none => t
    | some q => y q.1 q.2

theorem cIdx_succ_cases {L : ℕ} (q : CIdx (L + 1)) : ∃ j i, q = pair j i :=
  ⟨(q : Fin 3 × CIdx L).1, (q : Fin 3 × CIdx L).2, rfl⟩

theorem node_succ_cases {L : ℕ} (n : Node (L + 1)) : n = ntop ∨ ∃ j m, n = nsome j m := by
  rcases (n : Option (Fin 3 × Node L)) with _ | ⟨j, m⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, m, rfl⟩

/-- The map from the input and the faults of the level `L + 1` to the top fault and the inputs
and faults of the three blocks is a bijection. -/
theorem split_bijective (L : ℕ) :
    Function.Bijective fun p : Bits (L + 1) × Coins (L + 1) =>
      (p.2 ntop, ((block 0 p.1, cblock 0 p.2), (block 1 p.1, cblock 1 p.2),
        (block 2 p.1, cblock 2 p.2))) := by
  constructor
  · rintro ⟨x, e⟩ ⟨x', e'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨ht, ⟨h0, c0⟩, ⟨h1, c1⟩, ⟨h2, c2⟩⟩ := h
    have hb : ∀ j, block j x = block j x' := by
      intro j; fin_cases j
      · exact h0
      · exact h1
      · exact h2
    have hc : ∀ j, cblock j e = cblock j e' := by
      intro j; fin_cases j
      · exact c0
      · exact c1
      · exact c2
    refine Prod.ext (funext fun q => ?_) (funext fun n => ?_)
    · obtain ⟨j, i, rfl⟩ := cIdx_succ_cases q
      exact congrFun (hb j) i
    · rcases node_succ_cases n with rfl | ⟨j, m, rfl⟩
      · exact ht
      · exact congrFun (hc j) m
  · rintro ⟨t, ⟨x0, e0⟩, ⟨x1, e1⟩, ⟨x2, e2⟩⟩
    refine ⟨(unblock ![x0, x1, x2], uncblock t ![e0, e1, e2]), ?_⟩
    rfl

/-- **The noisy cooling circuit computes the noisy bias recursion** (Gottesman, Section 15.4.3,
p. 295). For inputs of `3 ^ L` independent qubits, `q` of bias `δ q`, and each compression gate
followed by a flip of its output with probability `ε`, the output qubit of the `L`-level circuit has
the bias `treeBias ε δ`. For qubits of the same bias `δ` this is `f^[L] δ`,
`f δ = (1 - 2 ε) (3 δ - δ ^ 3) / 2` (`treeBias_const`). -/
theorem rootProb_eq (ε : ℝ) : ∀ {L : ℕ} (δ : CIdx L → ℝ) (a : ZMod 2),
    rootProb δ ε a = prR (treeBias ε δ) a
  | 0, δ, a => by
    have : IsEmpty (Node 0) := inferInstanceAs (IsEmpty Empty)
    have : Unique (CIdx 0) := inferInstanceAs (Unique Unit)
    have hr : ∀ (e : Coins 0) (x : Bits 0), runC (gates 0) e x = x := fun _ _ => rfl
    have hw : ∀ e : Coins 0, wFault ε e = 1 := fun e => by simp [wFault]
    have hx : ∀ x : Bits 0, wIn δ x = prR (δ (root 0)) (x (root 0)) := fun x => by
      rw [wIn, Fintype.prod_unique]
      rfl
    simp only [rootProb, hw, mul_one, Fintype.sum_unique, hr, hx, treeBias]
    refine (Fintype.sum_bijective (fun x : Bits 0 => x (root 0))
      ⟨fun x x' h => funext fun q => by rwa [Subsingleton.elim q (root 0)],
        fun b => ⟨fun _ => b, rfl⟩⟩ _ (fun b => prR (δ (root 0)) b * if b = a then 1 else 0)
      fun x => rfl).trans ?_
    simp [mul_ite]
  | L + 1, δ, a => by
    set w : Fin 3 → Bits L × Coins L → ℝ := fun j y =>
      wIn (fun i => δ (pair j i)) y.1 * wFault ε y.2 with hw
    set r : Bits L × Coins L → ZMod 2 := fun y => runC (gates L) y.2 y.1 (root L)
    set P : Fin 3 → ZMod 2 → ℝ := fun j => prR (treeBias ε fun i => δ (pair j i)) with hPdef
    have hP : ∀ j b, (∑ y, w j y * if r y = b then 1 else 0) = P j b := by
      intro j b
      rw [hPdef]
      beta_reduce
      rw [← rootProb_eq ε (fun i => δ (pair j i)) b, rootProb, ← Fintype.sum_prod_type']
    have hsplit : rootProb δ ε a = ∑ t, ∑ y₀, ∑ y₁, ∑ y₂, w 0 y₀ * (w 1 y₁ * (w 2 y₂ *
        (flipW ε t * if (compPerm (r y₀, r y₁, r y₂)).1 + t = a then 1 else 0))) := by
      rw [rootProb, ← Fintype.sum_prod_type']
      rw [Fintype.sum_bijective _ (split_bijective L) _
        (fun z : ZMod 2 × (Bits L × Coins L) × (Bits L × Coins L) × (Bits L × Coins L) =>
          w 0 z.2.1 * (w 1 z.2.2.1 * (w 2 z.2.2.2 * (flipW ε z.1 *
            if (compPerm (r z.2.1, r z.2.2.1, r z.2.2.2)).1 + z.1 = a then 1 else 0))))
        fun p => ?_]
      · simp only [Fintype.sum_prod_type]
      · simp only [w, r, runC_succ_root, wIn_succ, wFault_succ]
        ring
    rw [hsplit, treeBias, ← sum_compress]
    refine sum_congr rfl fun t _ => ?_
    change _ = flipW ε t * ∑ b₀, P 0 b₀ * ∑ b₁, P 1 b₁ * ∑ b₂, P 2 b₂ * _
    calc ∑ y₀, ∑ y₁, ∑ y₂, w 0 y₀ * (w 1 y₁ * (w 2 y₂ *
          (flipW ε t * if (compPerm (r y₀, r y₁, r y₂)).1 + t = a then 1 else 0)))
        = ∑ y₀, ∑ y₁, w 0 y₀ * (w 1 y₁ * ∑ b₂, P 2 b₂ *
          (flipW ε t * if (compPerm (r y₀, r y₁, b₂)).1 + t = a then 1 else 0)) := by
          refine sum_congr rfl fun y₀ _ => sum_congr rfl fun y₁ _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          refine (sum_push (w 2) r (fun c =>
            flipW ε t * if (compPerm (r y₀, r y₁, c)).1 + t = a then 1 else 0)).trans ?_
          simp only [hP]
      _ = ∑ y₀, w 0 y₀ * ∑ b₁, P 1 b₁ * ∑ b₂, P 2 b₂ *
          (flipW ε t * if (compPerm (r y₀, b₁, b₂)).1 + t = a then 1 else 0) := by
          refine sum_congr rfl fun y₀ _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          refine (sum_push (w 1) r (fun c => ∑ b₂, P 2 b₂ *
            (flipW ε t * if (compPerm (r y₀, c, b₂)).1 + t = a then 1 else 0))).trans ?_
          simp only [hP]
      _ = ∑ b₀, P 0 b₀ * ∑ b₁, P 1 b₁ * ∑ b₂, P 2 b₂ *
          (flipW ε t * if (compPerm (b₀, b₁, b₂)).1 + t = a then 1 else 0) := by
          refine (sum_push (w 0) r (fun c => ∑ b₁, P 1 b₁ * ∑ b₂, P 2 b₂ *
            (flipW ε t * if (compPerm (c, b₁, b₂)).1 + t = a then 1 else 0))).trans ?_
          simp only [hP]
      _ = _ := by
          simp only [F2.sum_eq]
          ring

end Prob

/-! ### The circuit in Hilbert space -/

section Hilbert

/-- The gates of the circuit act on three distinct qubits. -/
theorem gates_distinct : ∀ (L : ℕ) (g : Gate L), g ∈ gates L →
    g.1 ≠ g.2.1 ∧ g.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.1
  | 0, g, hg => by simp [gates] at hg
  | L + 1, g, hg => by
    simp only [gates, List.mem_append, List.mem_map, List.mem_singleton] at hg
    have hemb : ∀ j, ∀ g' ∈ gates L, (embed j g').1 ≠ (embed j g').2.1 ∧
        (embed j g').1 ≠ (embed j g').2.2.1 ∧ (embed j g').2.1 ≠ (embed j g').2.2.1 := by
      intro j g' hg'
      obtain ⟨h1, h2, h3⟩ := gates_distinct L g' hg'
      simp [embed, h1, h2, h3]
    rcases hg with ((⟨g', hg', rfl⟩ | ⟨g', hg', rfl⟩) | ⟨g', hg', rfl⟩) | rfl
    · exact hemb 0 g' hg'
    · exact hemb 1 g' hg'
    · exact hemb 2 g' hg'
    · simp [topGate]

/-- A compression gate on three distinct qubits is a bijection of the basis states. -/
theorem gateFun_injective {L : ℕ} {g : Gate L} (hg : g.1 ≠ g.2.1 ∧ g.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.1)
    (e : Coins L) : Function.Injective (gateFun g e) := by
  obtain ⟨h1, h2, h3⟩ := hg
  intro x x' h
  have ha := congrFun h g.1
  have hb := congrFun h g.2.1
  have hc := congrFun h g.2.2.1
  simp only [gateFun, Function.update_self, Function.update_of_ne h1.symm,
    Function.update_of_ne h2.symm, Function.update_of_ne h3.symm, add_left_inj] at ha hb hc
  have hp : compPerm (x g.1, x g.2.1, x g.2.2.1) = compPerm (x' g.1, x' g.2.1, x' g.2.2.1) :=
    Prod.ext ha (Prod.ext hb hc)
  have ht := compPerm.injective hp
  simp only [Prod.mk.injEq] at ht
  funext q
  by_cases qa : q = g.1
  · subst qa; exact ht.1
  by_cases qb : q = g.2.1
  · subst qb; exact ht.2.1
  by_cases qc : q = g.2.2.1
  · subst qc; exact ht.2.2
  have := congrFun h q
  simpa [gateFun, Function.update_of_ne qa, Function.update_of_ne qb,
    Function.update_of_ne qc] using this

theorem runC_injective {L : ℕ} (e : Coins L) : ∀ G : List (Gate L),
    (∀ g ∈ G, g.1 ≠ g.2.1 ∧ g.1 ≠ g.2.2.1 ∧ g.2.1 ≠ g.2.2.1) →
      Function.Injective (runC G e)
  | [], _ => fun _ _ h => h
  | g :: G, hG => by
    have ih := runC_injective e G fun g' hg' => hG g' (List.mem_cons_of_mem _ hg')
    intro x x' h
    exact gateFun_injective (hG g List.mem_cons_self) e (ih h)

/-- **The unitary of the cooling circuit** with the faults `e`: `|x⟩ ↦ |C_e x⟩`, `C_e` the
permutation of the basis states computed by the gates (`runC`). -/
def circU (L : ℕ) (e : Coins L) : Matrix (Bits L) (Bits L) ℂ :=
  Matrix.of fun y x => if runC (gates L) e x = y then 1 else 0

/-- The circuit is unitary. -/
theorem circU_conjTranspose_mul (L : ℕ) (e : Coins L) : (circU L e)ᴴ * circU L e = 1 := by
  ext x x'
  simp only [circU, Matrix.mul_apply, conjTranspose_apply, of_apply, KrausFamily.star_ite_one_zero,
      ite_mul,
    one_mul, zero_mul, Matrix.one_apply]
  rw [Finset.sum_ite_eq]
  simp only [mem_univ, ite_true]
  by_cases h : x = x'
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun he => absurd he h,
      ite_eq_right_iff.mpr fun he =>
        absurd (runC_injective e (gates L) (gates_distinct L) he.symm) h]

theorem circU_conj_diagonal_apply (L : ℕ) (e : Coins L) (d : Bits L → ℂ) (z z' : Bits L) :
    (circU L e * diagonal d * (circU L e)ᴴ) z z' =
      ∑ x, if runC (gates L) e x = z ∧ runC (gates L) e x = z' then d x else 0 := by
  simp only [circU, Matrix.mul_apply, diagonal_apply, conjTranspose_apply, of_apply,
    KrausFamily.star_ite_one_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
        Finset.sum_ite_eq',
    mem_univ, ite_true]
  refine sum_congr rfl fun x _ => ?_
  by_cases h1 : runC (gates L) e x = z <;> by_cases h2 : runC (gates L) e x = z' <;>
    simp [h1, h2]

/-- The reduced state of the output qubit (the partial trace over all other qubits):
`(Tr_rest M) a a' = ∑_z [z_root = a] M z z[root ↦ a']`. -/
def margRoot {L : ℕ} (M : Matrix (Bits L) (Bits L) ℂ) : QubitMat :=
  fun a a' => ∑ z : Bits L, if z (root L) = a then M z (Function.update z (root L) a') else 0

/-- The input: `3 ^ L` independent qubits, `q` of bias `δ q`. -/
noncomputable def inState {L : ℕ} (δ : CIdx L → ℝ) : Matrix (Bits L) (Bits L) ℂ :=
  diagonal fun x => ∏ q, pr (δ q) (x q)

/-- The output of the noisy circuit: the mixture, over the faults, of the faulty circuits. -/
noncomputable def outState {L : ℕ} (δ : CIdx L → ℝ) (ε : ℝ) : Matrix (Bits L) (Bits L) ℂ :=
  ∑ e : Coins L, (wFault ε e : ℂ) • (circU L e * inState δ * (circU L e)ᴴ)

/-- **Algorithmic cooling on `3 ^ L` qubits, in Hilbert space** (Gottesman, Section 15.4.3,
p. 295: "There is a technique known as algorithmic cooling which uses unitary operators to
rearrange the entropy in a system, shuffling most of it into a smaller number of qubits and
producing a few nearly pure qubits in the process"). Start from `3 ^ L` independent qubits, `q` of
bias `δ q` (the fixed point of the non-unital channel of the qubit, populations `(1 ± δ q) / 2`),
apply the `(3 ^ L - 1) / 2` compression gates of the recursive circuit, each followed by a flip of
its output with probability `ε`. The output qubit is exactly in the diagonal state of bias
`treeBias ε δ`; for qubits of the same bias `δ` this is `f^[L] δ`,
`f δ = (1 - 2 ε) (3 δ - δ ^ 3) / 2`. -/
theorem margRoot_outState {L : ℕ} (δ : CIdx L → ℝ) (ε : ℝ) :
    margRoot (outState δ ε) = biasState (treeBias ε δ) := by
  have hin : inState δ = diagonal fun x => ((wIn δ x : ℝ) : ℂ) := by
    simp [inState, wIn, pr_eq_prR]
  set g := fun (e : Coins L) (x : Bits L) => runC (gates L) e x
  have key : ∀ (a a' : ZMod 2) (e : Coins L) (x z : Bits L), z (root L) = a →
      ((g e x = z ∧ g e x = Function.update z (root L) a') ↔ (g e x = z ∧ a = a')) := by
    intro a a' e x z hz
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := congrFun (h1.symm.trans h2) (root L)
      rwa [Function.update_self, hz] at this
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, by rw [← hz, Function.update_eq_self, h1]⟩
  ext a a'
  simp only [margRoot, outState, hin, Matrix.sum_apply, Matrix.smul_apply,
    circU_conj_diagonal_apply, smul_eq_mul]
  have step : ∀ z : Bits L, (if z (root L) = a then ∑ e, (wFault ε e : ℂ) * ∑ x,
      (if g e x = z ∧ g e x = Function.update z (root L) a' then (wIn δ x : ℂ) else 0) else 0) =
      if a = a' then ∑ e, ∑ x, (if g e x = z ∧ z (root L) = a then
        ((wFault ε e * wIn δ x : ℝ) : ℂ) else 0) else 0 := by
    intro z
    by_cases hz : z (root L) = a
    · simp only [hz, ite_true, key a a' _ _ z hz, and_true, mul_sum]
      by_cases haa : a = a'
      · simp only [haa, and_true, ite_true]
        refine sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
        split_ifs <;> push_cast <;> ring
      · simp [haa]
    · simp [hz]
  rw [sum_congr rfl fun z _ => step z]
  rw [biasState, diagonal_apply]
  by_cases haa : a = a'
  · subst haa
    simp only [ite_true]
    rw [pr_eq_prR, ← rootProb_eq, rootProb]
    push_cast
    calc (∑ z : Bits L, ∑ e : Coins L, ∑ x : Bits L, if g e x = z ∧ z (root L) = a then
          ((wFault ε e : ℝ) : ℂ) * (wIn δ x : ℂ) else 0)
        = ∑ e : Coins L, ∑ z : Bits L, ∑ x : Bits L, if g e x = z ∧ z (root L) = a then
          ((wFault ε e : ℝ) : ℂ) * (wIn δ x : ℂ) else 0 := Finset.sum_comm
      _ = ∑ e : Coins L, ∑ x : Bits L, ∑ z : Bits L, if g e x = z ∧ z (root L) = a then
          ((wFault ε e : ℝ) : ℂ) * (wIn δ x : ℂ) else 0 :=
          sum_congr rfl fun e _ => Finset.sum_comm
      _ = ∑ e : Coins L, ∑ x : Bits L, if g e x (root L) = a then
          ((wFault ε e : ℝ) : ℂ) * (wIn δ x : ℂ) else 0 := by
          refine sum_congr rfl fun e _ => sum_congr rfl fun x _ => ?_
          have : ∀ z : Bits L, (g e x = z ∧ z (root L) = a) ↔
              (g e x = z ∧ g e x (root L) = a) :=
            fun z => ⟨fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h1 ▸ h2⟩⟩
          simp only [this, ite_and, Finset.sum_ite_eq, mem_univ, ite_true]
      _ = _ := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun x _ => sum_congr rfl fun e _ => ?_
          split_ifs <;> simp [*, mul_comm]
  · simp [haa]

theorem wFault_zero {L : ℕ} (e : Coins L) : wFault 0 e = if e = 0 then 1 else 0 := by
  have : ∀ b : ZMod 2, flipW 0 b = if b = 0 then 1 else 0 := fun b => by simp [flipW]
  rw [wFault]
  simp only [this, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h => funext h, fun h n => congrFun h n⟩

/-- Without faults the mixture is the single circuit `C_0`. -/
theorem outState_zero {L : ℕ} (δ : CIdx L → ℝ) :
    outState δ 0 = circU L 0 * inState δ * (circU L 0)ᴴ := by
  rw [outState, Fintype.sum_eq_single 0 fun e he => by simp [wFault_zero, he]]
  simp [wFault_zero]

/-- **The noiseless cooling circuit on `3 ^ L` qubits**: its output qubit has the bias
`treeBias 0 δ`. If all qubits have the same bias `δ > 0`, this is `coolBias^[L] δ`, which tends to
`1` (`NonUnital.tendsto_iterate_coolBias`); if the biases are at least `r`, it is at least
`coolBias^[L] r` (`coolBias_iterate_le_treeBias`). -/
theorem margRoot_cool {L : ℕ} (δ : CIdx L → ℝ) :
    margRoot (circU L 0 * inState δ * (circU L 0)ᴴ) = biasState (treeBias 0 δ) := by
  rw [← outState_zero, margRoot_outState]

end Hilbert

/-! ### Noisy cooling: a threshold for the compression -/

section Noisy

/-- The bias of the cooled qubit in the limit of many levels, for gates faulty with probability
`ε < 1 / 6`: the positive fixed point `δ* = √(3 - 2 / (1 - 2 ε))` of the noisy recursion. -/
noncomputable def fixedBias (ε : ℝ) : ℝ := √(3 - 2 / (1 - 2 * ε))

variable {ε : ℝ}

theorem fixedBias_sq_pos (hε : ε < 1 / 6) : 0 < 3 - 2 / (1 - 2 * ε) := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  rw [sub_pos, div_lt_iff₀ h1]
  linarith

theorem fixedBias_sq_le_one (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) : 3 - 2 / (1 - 2 * ε) ≤ 1 := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1]
  nlinarith

theorem fixedBias_sq (hε : ε < 1 / 6) :
    fixedBias ε ^ 2 = 3 - 2 / (1 - 2 * ε) :=
  Real.sq_sqrt (fixedBias_sq_pos hε).le

theorem fixedBias_pos (hε : ε < 1 / 6) : 0 < fixedBias ε :=
  Real.sqrt_pos.mpr (fixedBias_sq_pos hε)

theorem fixedBias_le_one (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) : fixedBias ε ≤ 1 :=
  Real.sqrt_le_one.mpr (fixedBias_sq_le_one hε0 hε)

/-- The noisy recursion moves `x` by `x (1 - 2 ε) (δ*² - x²) / 2`. -/
theorem noisyBias_sub (hε : ε < 1 / 6) (x : ℝ) :
    noisyBias ε x - x = x * (1 - 2 * ε) / 2 * (fixedBias ε ^ 2 - x ^ 2) := by
  have h1 : 1 - 2 * ε ≠ 0 := by linarith
  rw [fixedBias_sq hε, noisyBias, coolBias]
  field_simp
  ring

theorem noisyBias_fixedBias (hε : ε < 1 / 6) :
    noisyBias ε (fixedBias ε) = fixedBias ε := by
  have := noisyBias_sub hε (fixedBias ε)
  rw [sub_self, mul_zero] at this
  linarith

theorem noisyBias_mono (hε : ε ≤ 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    noisyBias ε x ≤ noisyBias ε y := by
  unfold noisyBias coolBias
  have h1 : 0 ≤ 1 - 2 * ε := by linarith
  have h2 : 0 ≤ (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have : (3 * y - y ^ 3) / 2 - (3 * x - x ^ 3) / 2 =
      (y - x) * (3 - (x ^ 2 + x * y + y ^ 2)) / 2 := by ring
  nlinarith

theorem continuous_noisyBias : Continuous (noisyBias ε) := by
  unfold noisyBias coolBias
  fun_prop

/-- A positive fixed point of the noisy recursion is `δ*`. -/
theorem eq_fixedBias (hε : ε < 1 / 6) {l : ℝ} (hl : 0 < l)
    (hfix : noisyBias ε l = l) : l = fixedBias ε := by
  have h := noisyBias_sub hε l
  rw [hfix, sub_self] at h
  have h1 : 0 < l * (1 - 2 * ε) / 2 := by
    have : 0 < 1 - 2 * ε := by linarith
    positivity
  have h2 : fixedBias ε ^ 2 - l ^ 2 = 0 := by
    rcases mul_eq_zero.mp h.symm with h3 | h3
    · linarith
    · exact h3
  have hf := (fixedBias_pos hε).le
  nlinarith [sq_nonneg (l - fixedBias ε), sq_nonneg (l + fixedBias ε)]

/-- **Noisy algorithmic cooling still cools, below `ε = 1 / 6`** (the analysis that Gottesman's
Section 15.4.3 omits, p. 295: "new errors during the algorithmic cooling procedure will ruin it.
Precisely how much lower the threshold must be is at present unknown", for the three-bit
recursive scheme). If every compression gate flips its output with probability `ε < 1 / 6`, the
bias of the output of the `L`-level circuit tends, for every input bias `0 < δ ≤ 1` (every
non-maximally-mixed fixed point), to `δ* = √(3 - 2 / (1 - 2 ε))`, whose error probability
`(1 - δ*) / 2` is at most `3 ε` (`fixedBias_error_le`). -/
theorem tendsto_noisyBias (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Filter.Tendsto (fun L => (noisyBias ε)^[L] δ) Filter.atTop (nhds (fixedBias ε)) := by
  set s := fun L => (noisyBias ε)^[L] δ with hs
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hf1 := fixedBias_le_one hε0 hε
  have hfp := fixedBias_pos hε
  have hfix := noisyBias_fixedBias hε
  have hsucc : ∀ n, s (n + 1) = noisyBias ε (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hlim : ∀ l, Filter.Tendsto s Filter.atTop (nhds l) → 0 < l → l = fixedBias ε := by
    intro l hT hl
    have h1 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds l) :=
      hT.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun n => s (n + 1)) Filter.atTop (nhds (noisyBias ε l)) := by
      simp only [hsucc]
      exact (continuous_noisyBias.tendsto l).comp hT
    exact eq_fixedBias hε hl (tendsto_nhds_unique h2 h1)
  rcases le_total δ (fixedBias ε) with hle | hle
  · -- the bias increases to `δ*`
    have hb : ∀ n, δ ≤ s n ∧ s n ≤ fixedBias ε := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hle⟩
      | succ n ih =>
        rw [hsucc]
        refine ⟨?_, ?_⟩
        · have := noisyBias_sub hε (s n)
          have h3 : 0 ≤ s n * (1 - 2 * ε) / 2 * (fixedBias ε ^ 2 - s n ^ 2) := by
            have : 0 ≤ 1 - 2 * ε := by linarith
            have : 0 ≤ s n := by linarith
            have : 0 ≤ fixedBias ε ^ 2 - s n ^ 2 := by nlinarith
            positivity
          linarith
        · rw [← hfix]
          exact noisyBias_mono hε2 (by linarith) ih.2 hf1
    have hmono : Monotone s := by
      refine monotone_nat_of_le_succ fun n => ?_
      rw [hsucc]
      have := noisyBias_sub hε (s n)
      have h3 : 0 ≤ s n * (1 - 2 * ε) / 2 * (fixedBias ε ^ 2 - s n ^ 2) := by
        have : 0 ≤ 1 - 2 * ε := by linarith
        have : 0 ≤ s n := by linarith [(hb n).1]
        have : 0 ≤ fixedBias ε ^ 2 - s n ^ 2 := by nlinarith [(hb n).2]
        positivity
      linarith
    have hbdd : BddAbove (Set.range s) := ⟨fixedBias ε, by rintro _ ⟨n, rfl⟩; exact (hb n).2⟩
    have hT := tendsto_atTop_ciSup hmono hbdd
    have hl : δ ≤ ⨆ n, s n := (hb 0).1.trans (le_ciSup hbdd 0)
    rwa [← hlim _ hT (by linarith)]
  · -- the bias decreases to `δ*`
    have hb : ∀ n, fixedBias ε ≤ s n ∧ s n ≤ δ := by
      intro n
      induction n with
      | zero => exact ⟨hle, le_rfl⟩
      | succ n ih =>
        rw [hsucc]
        refine ⟨?_, ?_⟩
        · rw [← hfix]
          exact noisyBias_mono hε2 hfp.le ih.1 (ih.2.trans hδ1)
        · have := noisyBias_sub hε (s n)
          have h3 : s n * (1 - 2 * ε) / 2 * (fixedBias ε ^ 2 - s n ^ 2) ≤ 0 := by
            have : 0 ≤ s n * (1 - 2 * ε) / 2 := by
              have : 0 ≤ 1 - 2 * ε := by linarith
              have : 0 ≤ s n := by linarith
              positivity
            exact mul_nonpos_of_nonneg_of_nonpos this (by nlinarith)
          linarith
    have hanti : Antitone s := by
      refine antitone_nat_of_succ_le fun n => ?_
      rw [hsucc]
      have := noisyBias_sub hε (s n)
      have h3 : s n * (1 - 2 * ε) / 2 * (fixedBias ε ^ 2 - s n ^ 2) ≤ 0 := by
        have : 0 ≤ s n * (1 - 2 * ε) / 2 := by
          have : 0 ≤ 1 - 2 * ε := by linarith
          have : 0 ≤ s n := by linarith [(hb n).1]
          positivity
        exact mul_nonpos_of_nonneg_of_nonpos this (by nlinarith [(hb n).1])
      linarith
    have hbdd : BddBelow (Set.range s) := ⟨fixedBias ε, by rintro _ ⟨n, rfl⟩; exact (hb n).1⟩
    have hT := tendsto_atTop_ciInf hanti hbdd
    have hl : fixedBias ε ≤ ⨅ n, s n := le_ciInf fun n => (hb n).1
    rwa [← hlim _ hT (by linarith)]

/-- The residual error of noisy cooling is at most `3 ε`: `(1 - δ*) / 2 ≤ 3 ε` for `ε < 1 / 6`. -/
theorem fixedBias_error_le (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) : (1 - fixedBias ε) / 2 ≤ 3 * ε := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  have hsq := fixedBias_sq hε
  have hf1 := fixedBias_le_one hε0 hε
  have hfp := fixedBias_pos hε
  have h4 : 1 - fixedBias ε ^ 2 = 4 * ε / (1 - 2 * ε) := by
    rw [hsq]; field_simp; ring
  have h5 : 4 * ε / (1 - 2 * ε) ≤ 6 * ε := by
    rw [div_le_iff₀ h1]; nlinarith
  nlinarith

/-- **No cooling above `ε = 1 / 6`**: if every compression gate fails with probability
`1 / 6 ≤ ε ≤ 1 / 2`, a compression never increases a bias in `[0, 1]`, so the recursive scheme
cannot cool at all — "new errors during the algorithmic cooling procedure will ruin it"
(Gottesman, p. 295). -/
theorem noisyBias_le (hε : 1 / 6 ≤ ε) (hε2 : ε ≤ 1 / 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    noisyBias ε δ ≤ δ := by
  unfold noisyBias coolBias
  have h1 : 0 ≤ 1 - 2 * ε := by linarith
  have h2 : 0 ≤ 3 * δ - δ ^ 3 := by
    have := pow_le_one₀ (n := 2) hδ0 hδ1
    nlinarith
  have h3 : (1 - 2 * ε) * ((3 * δ - δ ^ 3) / 2) ≤ 2 / 3 * ((3 * δ - δ ^ 3) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith [pow_two_nonneg δ, mul_nonneg hδ0 (pow_two_nonneg δ)]

/-- **Noisy cooling in Hilbert space**: for `ε < 1 / 6` and `0 < δ ≤ 1`, the probability that the
output qubit of the noisy `L`-level circuit is `|1⟩` tends to `(1 - δ*) / 2 ≤ 3 ε`. -/
theorem tendsto_margRoot_outState (hε0 : 0 ≤ ε) (hε : ε < 1 / 6) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    Filter.Tendsto (fun L => margRoot (outState (fun _ : CIdx L => δ) ε) 1 1) Filter.atTop
      (nhds (((1 - fixedBias ε) / 2 : ℝ) : ℂ)) := by
  have h01 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [margRoot_outState, treeBias_const, biasState, diagonal_apply_eq, pr, h01, ite_false]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  exact ((tendsto_noisyBias hε0 hε hδ0 hδ1).const_sub 1).div_const 2

end Noisy

end NonUnitalQubit
