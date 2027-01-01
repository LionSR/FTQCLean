/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.FreshAncillas.EntropyFresh
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# Pinsker's inequality and the no-fresh-qubit bound in logarithmic depth

Gottesman's Theorem 15.4: in a closed system of `n` qubits in which every time step is an
arbitrary unitary followed by depolarizing noise on every qubit, the state becomes exponentially
close to the maximally mixed state; "as a consequence of this theorem, any computation in such a
system that runs for a time longer than `O(log n)` will give an [output] which is very close to
completely random" (Section 15.4.2, p. 293). This is the theorem of Aharonov, Ben-Or,
Impagliazzo and Nisan, one of the upper bounds on fault tolerance of Section 16.4.

The library has the entropy form of Theorem 15.4 (`FTQCLean.FT.Noise.FreshAncillas.EntropyFresh`:
`D(ρ_t ‖ I / d ^ n) ≤ (1 - q) ^ t D(ρ₀ ‖ I / d ^ n)`, eqs. (15.5)-(15.11), with strong
subadditivity) and a Hilbert-Schmidt form (`FTQCLean.FT.Limits.NoiseThreshold.UpperBounds`), which
only gives linear depth for the whole output: the Hilbert-Schmidt distance must beat a factor
`2 ^ (n / 2)`. The step from relative entropy to trace distance is Pinsker's inequality, which
QICLean does not have. This file proves it against the maximally mixed state and derives the
logarithmic-depth statement for the whole output.

* **Pinsker's inequality for probability vectors** (`sq_sum_abs_sub_le`):
  `(∑ |p i - q i|) ^ 2 ≤ 2 ∑ p i log (p i / q i)`. The proof is the pointwise inequality
  `3 (a - b) ^ 2 ≤ 2 (a + 2 b) (a log (a / b) - a + b)` (`three_mul_sq_sub_le`, by two
  monotonicity arguments on the derivative) followed by the Cauchy-Schwarz inequality in
  Sedrakyan's form.
* **Quantum Pinsker against `I / D`** (`traceDistance_maxMixed_sq_le`):
  `T(ρ, I / D) ^ 2 ≤ D(ρ ‖ I / D) / 2`, with `T = ½ ‖ρ - I / D‖₁`. Since `I / D` commutes with
  `ρ`, the trace norm is `∑ |λ_i - 1 / D|` over the eigenvalues of `ρ`
  (`re_trace_abs_sub_algebraMap`) and the relative entropy is the classical relative entropy of
  the spectrum to the uniform distribution (`relEntropy_maxMixed_eq_sum`). Every effect
  `0 ≤ M ≤ 1` sees at most the trace distance (`abs_re_trace_mul_sub_le`), and so does the
  distribution of a measurement in the computational basis, in `ℓ¹` up to a factor `2`
  (`sum_abs_diag_sub_le`).
* **Theorem 15.4 in trace distance** (`traceDistance_evolve_sq_le`): for `n` sites of dimension
  `d` and depolarizing rate `q`, `T(ρ_t, I / d ^ n) ^ 2 ≤ (1 - q) ^ t n log d / 2` for every
  sequence of unitaries and every initial state.
* **Logarithmic depth** (`traceDistance_evolve_le`, `abs_prob_evolve_sub_le`,
  `sum_abs_diag_evolve_sub_le`): once `q t ≥ log (n log d / (2 ε ^ 2))`, the state is within
  trace distance `ε` of the maximally mixed state, every measurement outcome has its uniform
  probability up to `ε`, and the measured output distribution is within `ℓ¹` distance `2 ε` of
  uniform. For qubits with the channel (1.20), `q = 4 p / 3` and
  `t ≥ 3 log (n log 2 / (2 ε ^ 2)) / (4 p)` suffices (`qubit_traceDistance_evolve_le`).

Erratum: the sentence after Theorem 15.4 says the computation "will give an input which is very
close to completely random"; it is the output.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.4.2 (Theorem 15.4 and the paragraph after it, eqs. (15.5)-(15.11)) and Section 16.4
(titled only); D. Aharonov, M. Ben-Or, R. Impagliazzo and N. Nisan, *Limitations of noisy
reversible computation*, arXiv:quant-ph/9611028; M. S. Pinsker (1964), and the pointwise bound
`x log x - x + 1 ≥ 3 (x - 1) ^ 2 / (2 (x + 2))`.

## Main statements

* `PinskerLogDepth.three_mul_sq_sub_le`, `PinskerLogDepth.sq_sum_abs_sub_le`: Pinsker's
  inequality.
* `PinskerLogDepth.re_trace_abs_sub_algebraMap`, `PinskerLogDepth.relEntropy_maxMixed_eq_sum`,
  `PinskerLogDepth.traceDistance_maxMixed_sq_le`: quantum Pinsker against `I / D`.
* `PinskerLogDepth.abs_re_trace_mul_sub_le`, `PinskerLogDepth.sum_abs_diag_sub_le`: measurements.
* `PinskerLogDepth.traceDistance_evolve_sq_le`, `PinskerLogDepth.traceDistance_evolve_le`,
  `PinskerLogDepth.abs_prob_evolve_sub_le`, `PinskerLogDepth.sum_abs_diag_evolve_sub_le`,
  `PinskerLogDepth.qubit_traceDistance_evolve_le`: no fresh qubits, logarithmic depth.

## Not formalized

The identification of the register `Fin (d ^ n)` of `EntropyFresh` with the qubit register
`ι → ZMod 2` of `FTQCLean.FT.Limits.NoiseThreshold.UpperBounds` (the statements here are on
`Fin (d ^ n)`; a test on a subset of sites is an effect `M` on the whole register). Pinsker's
inequality against a general reference state `σ` with `ker σ ⊆ ker ρ` (not needed here, where
`σ = I / D`) is proved in `FTQCLean.FT.Noise.DephasingStorage.GeneralExtra`
(`DephasingStorageGeneral.quantumPinsker`).
-/

open Real Finset
open scoped ComplexOrder MatrixOrder

namespace PinskerLogDepth

/-! ### The pointwise inequality behind Pinsker's inequality -/

/-- The auxiliary function `k x = (x + 1) log x - 2 (x - 1)`, whose sign is that of `x - 1`. -/
noncomputable def kAux (x : ℝ) : ℝ := (x + 1) * log x - 2 * (x - 1)

theorem hasDerivAt_kAux {x : ℝ} (hx : 0 < x) :
    HasDerivAt kAux (log x + 1 / x - 1) x := by
  have h1 : HasDerivAt (fun y => (y + 1) * log y) (1 * log x + (x + 1) * x⁻¹) x :=
    ((hasDerivAt_id x).add_const 1).mul (hasDerivAt_log hx.ne')
  have h2 : HasDerivAt (fun y => 2 * (y - 1)) (2 * 1) x :=
    ((hasDerivAt_id x).sub_const 1).const_mul 2
  refine (h1.sub h2).congr_deriv ?_
  field_simp
  ring

theorem kAux_monotoneOn : MonotoneOn kAux (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hasDerivAt_kAux hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hasDerivAt_kAux hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hasDerivAt_kAux hx).deriv]
    have := one_sub_inv_le_log_of_pos hx
    rw [one_div]
    linarith

theorem kAux_one : kAux 1 = 0 := by simp [kAux]

/-- `F x = 2 (x + 2) (x log x - x + 1) - 3 (x - 1) ^ 2`; Pinsker's inequality is `F ≥ 0`. -/
noncomputable def fAux (x : ℝ) : ℝ := 2 * (x + 2) * (x * log x - x + 1) - 3 * (x - 1) ^ 2

theorem hasDerivAt_fAux {x : ℝ} (hx : 0 < x) : HasDerivAt fAux (4 * kAux x) x := by
  have hxl : HasDerivAt (fun y => y * log y) (log x + 1) x := by
    refine ((hasDerivAt_id x).mul (hasDerivAt_log hx.ne')).congr_deriv ?_
    simp only [id, one_mul]
    field_simp
  have h1 : HasDerivAt (fun y => 2 * (y + 2) * (y * log y - y + 1))
      (2 * 1 * (x * log x - x + 1) + 2 * (x + 2) * (log x + 1 - 1)) x :=
    (((hasDerivAt_id x).add_const 2).const_mul 2).mul ((hxl.sub (hasDerivAt_id x)).add_const 1)
  have h2 : HasDerivAt (fun y => 3 * (y - 1) ^ 2) (3 * (2 * (x - 1) ^ 1 * 1)) x :=
    (((hasDerivAt_id x).sub_const 1).pow 2).const_mul 3
  refine (h1.sub h2).congr_deriv ?_
  simp only [kAux]
  ring

theorem continuous_fAux : Continuous fAux := by
  unfold fAux
  have := Real.continuous_mul_log
  fun_prop

theorem fAux_one : fAux 1 = 0 := by norm_num [fAux]

theorem fAux_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fAux x := by
  rcases le_total x 1 with h1 | h1
  · have hanti : AntitoneOn fAux (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) continuous_fAux.continuousOn ?_ ?_
      · rw [interior_Icc]
        exact fun y hy => (hasDerivAt_fAux hy.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro y hy
        rw [(hasDerivAt_fAux hy.1).deriv]
        have := kAux_monotoneOn hy.1 (Set.mem_Ioi.mpr one_pos) hy.2.le
        rw [kAux_one] at this
        linarith
    have := hanti ⟨hx, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
    rwa [fAux_one] at this
  · have hmono : MonotoneOn fAux (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_fAux.continuousOn ?_ ?_
      · rw [interior_Ici]
        exact fun y hy =>
          (hasDerivAt_fAux (one_pos.trans hy)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro y hy
        rw [(hasDerivAt_fAux (one_pos.trans hy)).deriv]
        have := kAux_monotoneOn (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (one_pos.trans hy))
          (le_of_lt hy)
        rw [kAux_one] at this
        linarith
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h1) h1
    rwa [fAux_one] at this

/-- **The pointwise Pinsker inequality**: for `a ≥ 0` and `b > 0`,
`3 (a - b) ^ 2 ≤ 2 (a + 2 b) (a log (a / b) - a + b)`. -/
theorem three_mul_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    3 * (a - b) ^ 2 ≤ 2 * (a + 2 * b) * (a * log (a / b) - a + b) := by
  have h := fAux_nonneg (div_nonneg ha hb.le)
  have hb2 : 0 < b ^ 2 := by positivity
  have key : b ^ 2 * fAux (a / b) =
      2 * (a + 2 * b) * (a * log (a / b) - a + b) - 3 * (a - b) ^ 2 := by
    simp only [fAux]
    field_simp
  nlinarith [mul_nonneg hb2.le h]

/-! ### Pinsker's inequality for probability vectors -/

section Classical

variable {ι : Type*} [Fintype ι]

/-- **Pinsker's inequality** for probability vectors: if `p` and `q` are probability vectors with
`q > 0`, then `(∑ i, |p i - q i|) ^ 2 ≤ 2 ∑ i, p i log (p i / q i)`, the relative entropy in
nats. -/
theorem sq_sum_abs_sub_le {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, |p i - q i|) ^ 2 ≤ 2 * ∑ i, p i * log (p i / q i) := by
  have hg : ∀ i ∈ (univ : Finset ι), 0 < p i + 2 * q i := fun i _ => by
    linarith [hp i, hq i]
  have hsed := sq_sum_div_le_sum_sq_div univ (fun i => |p i - q i|) hg
  have hsum : ∑ i, (p i + 2 * q i) = 3 := by
    rw [sum_add_distrib, ← mul_sum, hp1, hq1]
    norm_num
  rw [hsum] at hsed
  have hterm : ∀ i ∈ (univ : Finset ι), |p i - q i| ^ 2 / (p i + 2 * q i) ≤
      2 / 3 * (p i * log (p i / q i) - p i + q i) := fun i hi => by
    rw [div_le_iff₀ (hg i hi), sq_abs]
    nlinarith [three_mul_sq_sub_le (hp i) (hq i)]
  have hle := hsed.trans (sum_le_sum hterm)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hp1, hq1] at hle
  linarith

end Classical

/-! ### Quantum Pinsker against the maximally mixed state -/

section Quantum

open Matrix EntropyFresh

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The trace norm of `ρ - c I` is the sum of `|λ_i - c|` over the eigenvalues of `ρ`. -/
theorem re_trace_abs_sub_algebraMap {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian) (c : ℝ) :
    (CFC.abs (ρ - algebraMap ℝ (Matrix α α ℂ) c)).trace.re = ∑ i, |hρ.eigenvalues i - c| := by
  have hsa : IsSelfAdjoint ρ := hρ
  have h1 : ρ - algebraMap ℝ (Matrix α α ℂ) c = cfc (fun x : ℝ => x - c) ρ := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => c) ρ, cfc_id' ℝ ρ, cfc_const c ρ]
  have h2 : CFC.abs (ρ - algebraMap ℝ (Matrix α α ℂ) c) = cfc (fun x : ℝ => |x - c|) ρ := by
    rw [h1, CFC.abs_eq_cfc_norm _ (cfc_predicate _ ρ), ← cfc_comp' (‖·‖) (fun x : ℝ => x - c) ρ]
    rfl
  rw [h2, hρ.re_trace_cfc]

/-- The relative entropy to the maximally mixed state is the classical relative entropy of the
spectrum to the uniform distribution: `D(ρ ‖ I / D) = ∑ i, λ_i log (λ_i / (1 / D))`. -/
theorem relEntropy_maxMixed_eq_sum [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    quantumRelativeEntropy ρ (maxMixed α) =
      ∑ i, hρ.isHermitian.eigenvalues i *
        log (hρ.isHermitian.eigenvalues i / (Fintype.card α : ℝ)⁻¹) := by
  have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ1] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    exact h'.symm
  rw [relEntropy_maxMixed hρ.isHermitian hρ1, stateEntropy_eq hρ.isHermitian, vonNeumannEntropy]
  have hterm : ∀ i, hρ.isHermitian.eigenvalues i *
      log (hρ.isHermitian.eigenvalues i / (Fintype.card α : ℝ)⁻¹) =
      hρ.isHermitian.eigenvalues i * log (Fintype.card α) - negMulLog (hρ.isHermitian.eigenvalues i)
      := fun i => by
    rcases (hρ.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [div_inv_eq_mul, log_mul hpos.ne' hD.ne', negMulLog]
      ring
  simp_rw [hterm]
  rw [sum_sub_distrib, ← sum_mul, hsum, one_mul]

/-- **Quantum Pinsker inequality against the maximally mixed state**: for a state `ρ` of a
`D`-dimensional system, `‖ρ - I / D‖₁ ^ 2 ≤ 2 D(ρ ‖ I / D)`; in terms of the trace distance
`T = ½ ‖ρ - I / D‖₁`, `T ^ 2 ≤ D(ρ ‖ I / D) / 2`. -/
theorem traceDistance_maxMixed_sq_le [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) :
    traceDistance ρ (maxMixed α) ^ 2 ≤ quantumRelativeEntropy ρ (maxMixed α) / 2 := by
  have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ i, hρ.isHermitian.eigenvalues i = 1 := by
    have h := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ1] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum] at h'
    exact h'.symm
  have hP := sq_sum_abs_sub_le (p := hρ.isHermitian.eigenvalues)
    (q := fun _ => (Fintype.card α : ℝ)⁻¹) hρ.eigenvalues_nonneg (fun _ => inv_pos.mpr hD) hsum
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hD.ne'])
  rw [traceDistance, maxMixed_eq_algebraMap, re_trace_abs_sub_algebraMap hρ.isHermitian,
    ← maxMixed_eq_algebraMap, relEntropy_maxMixed_eq_sum hρ hρ1]
  nlinarith [hP]

/-- **Every measurement sees at most the trace distance**: for an effect `0 ≤ M ≤ 1`, the
probability `Re tr (M ρ)` differs from its value `Re tr M / D` on the maximally mixed state by at
most the trace distance of `ρ` to `I / D`. -/
theorem abs_re_trace_mul_sub_le [Nonempty α] {ρ M : Matrix α α ℂ} (hρ : ρ.IsHermitian)
    (hρ1 : ρ.trace = 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |(M * ρ).trace.re - (M * maxMixed α).trace.re| ≤ traceDistance ρ (maxMixed α) := by
  have hσ : (maxMixed α).IsHermitian := posSemidef_maxMixed.isHermitian
  have ht : ρ.trace = (maxMixed α).trace := by rw [hρ1, trace_maxMixed]
  rw [abs_le]
  constructor
  · have := re_trace_mul_sub_le_traceDistance hσ hρ ht.symm hM0 hM1
    rw [traceDistance_comm] at this
    linarith
  · exact re_trace_mul_sub_le_traceDistance hρ hσ ht hM0 hM1

/-- The `ℓ¹` distance of the distribution of a measurement in the computational basis from the
uniform distribution is at most twice the trace distance to `I / D`. -/
theorem sum_abs_diag_sub_le [Nonempty α] {ρ : Matrix α α ℂ} (hρ : ρ.IsHermitian)
    (hρ1 : ρ.trace = 1) :
    ∑ x, |(ρ x x).re - (Fintype.card α : ℝ)⁻¹| ≤ 2 * traceDistance ρ (maxMixed α) := by
  classical
  set a : α → ℝ := fun x => (ρ x x).re - (Fintype.card α : ℝ)⁻¹ with ha
  have hD : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ x, a x = 0 := by
    have h := congrArg Complex.re hρ1
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Complex.one_re] at h
    rw [ha, sum_sub_distrib, h, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hD.ne',
      sub_self]
  -- the effect projecting onto the outcomes with `a x ≥ 0`
  set M : Matrix α α ℂ := diagonal fun x => if 0 ≤ a x then 1 else 0 with hMdef
  have hM0 : 0 ≤ M := by
    rw [nonneg_iff_posSemidef]
    refine PosSemidef.diagonal fun x => ?_
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  have hM1 : M ≤ 1 := by
    rw [← sub_nonneg, nonneg_iff_posSemidef, hMdef, ← diagonal_one, diagonal_sub]
    refine PosSemidef.diagonal fun x => ?_
    simp only [Pi.zero_apply]
    split_ifs <;> simp
  have hMρ : (M * ρ).trace.re = ∑ x, if 0 ≤ a x then (ρ x x).re else 0 := by
    simp only [hMdef, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hMσ : (M * maxMixed α).trace.re =
      ∑ x, if 0 ≤ a x then (Fintype.card α : ℝ)⁻¹ else 0 := by
    simp only [hMdef, maxMixed, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum,
      Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have hbound := (le_abs_self _).trans (abs_re_trace_mul_sub_le hρ hρ1 hM0 hM1)
  rw [hMρ, hMσ, ← sum_sub_distrib] at hbound
  have hpos : ∑ x, |a x| = 2 * ∑ x, if 0 ≤ a x then a x else 0 := by
    have h1 : ∑ x, |a x| = ∑ x, ((if 0 ≤ a x then a x else 0) - if 0 ≤ a x then 0 else a x) :=
      sum_congr rfl fun x _ => by
        split_ifs with h
        · rw [abs_of_nonneg h, sub_zero]
        · rw [abs_of_neg (not_le.mp h), zero_sub]
    have h2 : ∑ x, a x = ∑ x, ((if 0 ≤ a x then a x else 0) + if 0 ≤ a x then 0 else a x) :=
      sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [sum_add_distrib, hsum] at h2
    rw [h1, sum_sub_distrib]
    linarith
  have hcongr : (∑ x, ((if 0 ≤ a x then (ρ x x).re else 0) -
      if 0 ≤ a x then (Fintype.card α : ℝ)⁻¹ else 0)) = ∑ x, if 0 ≤ a x then a x else 0 :=
    sum_congr rfl fun x _ => by split_ifs <;> simp [ha]
  rw [hcongr] at hbound
  change ∑ x, |a x| ≤ _
  linarith

end Quantum

/-! ### No fresh qubits: logarithmic depth suffices -/

section LogDepth

open Matrix EntropyFresh

variable {d : ℕ} [NeZero d]

instance nonempty_fin_pow (n : ℕ) : Nonempty (Fin (d ^ n)) :=
  ⟨⟨0, pow_pos (Nat.pos_of_ne_zero (NeZero.ne d)) n⟩⟩

/-- **Theorem 15.4 in trace distance**: in the closed system of `n` sites of dimension `d` in
which every step is a unitary followed by depolarizing noise of rate `q` on every site, the
trace distance of the state after `t` steps to the maximally mixed state satisfies
`T(ρ_t, I / d ^ n) ^ 2 ≤ (1 - q) ^ t n log d / 2`, whatever the unitaries and the initial
state. This is the entropy form of Theorem 15.4 (`EntropyFresh.relEntropy_maxMixed_evolve_le`)
followed by Pinsker's inequality (`traceDistance_maxMixed_sq_le`). -/
theorem traceDistance_evolve_sq_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (t : ℕ) :
    traceDistance (evolve d q n U ρ₀ t) (maxMixed _) ^ 2 ≤ (1 - q) ^ t * (n * log d) / 2 := by
  obtain ⟨h1, h2⟩ := evolve_state (NeZero.ne d) hq0 hq1 hU hρ₀ hρ₀1 t
  have hP := traceDistance_maxMixed_sq_le h1 h2
  have hD := relEntropy_maxMixed_evolve_le hq0 hq1 hU hρ₀ hρ₀1 t
  have h0 : quantumRelativeEntropy ρ₀ (maxMixed (Fin (d ^ n))) ≤ n * log d := by
    rw [relEntropy_maxMixed hρ₀.isHermitian hρ₀1, Fintype.card_fin, Nat.cast_pow, log_pow]
    linarith [stateEntropy_nonneg hρ₀ hρ₀1]
  have hpow : 0 ≤ (1 - q) ^ t := pow_nonneg (by linarith) t
  nlinarith [mul_le_mul_of_nonneg_left h0 hpow]

/-- **Logarithmic depth suffices (Gottesman, Section 15.4.2, after Theorem 15.4)**: "any
computation in such a system that runs for a time longer than `O(log n)` will give an output
which is very close to completely random." If `q t ≥ log (n log d / (2 ε ^ 2))`, the state of
the closed system after `t` steps is within trace distance `ε` of the maximally mixed state. -/
theorem traceDistance_evolve_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : log (n * log d / (2 * ε ^ 2)) ≤ q * t) :
    traceDistance (evolve d q n U ρ₀ t) (maxMixed _) ≤ ε := by
  have hsq := traceDistance_evolve_sq_le hq0 hq1 hU hρ₀ hρ₀1 t
  have hX : 0 ≤ (n : ℝ) * log d := mul_nonneg (Nat.cast_nonneg n)
    (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)))
  have hexp : (1 - q) ^ t ≤ exp (-(q * t)) := by
    rw [show -(q * t) = (t : ℝ) * (-q) by ring, exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg q) t
  have hsq' : traceDistance (evolve d q n U ρ₀ t) (maxMixed _) ^ 2 ≤ ε ^ 2 := by
    refine hsq.trans ?_
    rcases hX.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_div]; positivity
    · have hε2 : 0 < 2 * ε ^ 2 := by positivity
      have hlog : exp (-(q * t)) ≤ 2 * ε ^ 2 / (n * log d) := by
        rw [← exp_log (div_pos hε2 hpos), exp_le_exp, log_div hε2.ne' hpos.ne',
          ← neg_sub, neg_le_neg_iff, ← log_div hpos.ne' hε2.ne']
        exact ht
      calc (1 - q) ^ t * (n * log d) / 2 ≤ exp (-(q * t)) * (n * log d) / 2 := by gcongr
        _ ≤ 2 * ε ^ 2 / (n * log d) * (n * log d) / 2 := by gcongr
        _ = ε ^ 2 := by rw [div_mul_cancel₀ _ hpos.ne']; ring
  exact (pow_le_pow_iff_left₀ (traceDistance_nonneg _ _) hε.le two_ne_zero).mp hsq'

/-- **The output of logarithmic depth is random for every measurement**: under the hypotheses of
`traceDistance_evolve_le`, every effect `0 ≤ M ≤ 1` (any measurement outcome on any subset of the
sites) has probability within `ε` of its probability `Re tr M / d ^ n` on the maximally mixed
state. -/
theorem abs_prob_evolve_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : log (n * log d / (2 * ε ^ 2)) ≤ q * t)
    {M : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |(M * evolve d q n U ρ₀ t).trace.re - (M * maxMixed _).trace.re| ≤ ε := by
  obtain ⟨h1, h2⟩ := evolve_state (NeZero.ne d) hq0 hq1 hU hρ₀ hρ₀1 t
  exact (abs_re_trace_mul_sub_le h1.isHermitian h2 hM0 hM1).trans
    (traceDistance_evolve_le hq0 hq1 hU hρ₀ hρ₀1 hε ht)

/-- **The measured output of logarithmic depth is uniform**: under the hypotheses of
`traceDistance_evolve_le`, the distribution of a measurement of all sites in the computational
basis is within `ℓ¹` distance `2 ε` of the uniform distribution. -/
theorem sum_abs_diag_evolve_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n : ℕ}
    {U : ℕ → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    {ε : ℝ} (hε : 0 < ε) {t : ℕ} (ht : log (n * log d / (2 * ε ^ 2)) ≤ q * t) :
    ∑ x, |(evolve d q n U ρ₀ t x x).re - ((d : ℝ) ^ n)⁻¹| ≤ 2 * ε := by
  obtain ⟨h1, h2⟩ := evolve_state (NeZero.ne d) hq0 hq1 hU hρ₀ hρ₀1 t
  have h := sum_abs_diag_sub_le h1.isHermitian h2
  rw [Fintype.card_fin, Nat.cast_pow] at h
  linarith [traceDistance_evolve_le hq0 hq1 hU hρ₀ hρ₀1 hε ht]

end LogDepth

/-! ### Qubits with the depolarizing channel of eq. (1.20) -/

section Qubits

open Matrix EntropyFresh

/-- **Theorem 15.4 for qubits in trace distance**: with the depolarizing channel (1.20) of
probability `p` on every qubit (`q = 4 p / 3`, `map_depolarizingChannel_eq_replaceMap`),
`T(ρ_t, I / 2 ^ n) ^ 2 ≤ (1 - 4 p / 3) ^ t n log 2 / 2`; and after
`t ≥ 3 log (n log 2 / (2 ε ^ 2)) / (4 p)` steps the state is within trace distance `ε` of the
maximally mixed state: the depth after which the output is random grows only logarithmically
with the number of qubits. -/
theorem qubit_traceDistance_evolve_le {p : ℝ} (hp0 : 0 < p) (hp34 : p ≤ 3 / 4) {n : ℕ}
    {U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ∀ t, (U t)ᴴ * U t = 1)
    {ρ₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (t : ℕ) :
    traceDistance (evolve 2 (4 * p / 3) n U ρ₀ t) (maxMixed _) ^ 2 ≤
        (1 - 4 * p / 3) ^ t * (n * log 2) / 2 ∧
      ∀ ε > 0, 3 * log (n * log 2 / (2 * ε ^ 2)) / (4 * p) ≤ t →
        traceDistance (evolve 2 (4 * p / 3) n U ρ₀ t) (maxMixed _) ≤ ε := by
  have hq0 : (0 : ℝ) ≤ 4 * p / 3 := by linarith
  have hq1 : 4 * p / 3 ≤ 1 := by linarith
  refine ⟨by exact_mod_cast traceDistance_evolve_sq_le hq0 hq1 hU hρ₀ hρ₀1 t,
    fun ε hε ht => traceDistance_evolve_le hq0 hq1 hU hρ₀ hρ₀1 hε ?_⟩
  rw [div_le_iff₀ (by linarith)] at ht
  push_cast
  linarith

end Qubits

end PinskerLogDepth
