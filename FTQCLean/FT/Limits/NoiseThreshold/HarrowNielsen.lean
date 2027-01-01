/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.QubitOp
import FTQCLean.FT.Limits.NoiseThreshold.UpperBounds

/-!
# Harrow and Nielsen: noisy two-qubit gates can be simulated classically

Gottesman's Section 16.4 ("Upper bounds on fault tolerance", only titled in the 2026 draft)
collects the results showing that fault tolerance is impossible above some noise rates. Harrow
and Nielsen's argument: a two-qubit gate followed by enough depolarizing noise cannot create
entanglement; a circuit of such gates started in a product state then stays in a mixture of
product states and can be simulated by a classical stochastic process, so (unless quantum
computers can be simulated classically) the threshold is below that noise rate.

**Separability of noisy gates.** In Harrow and Nielsen's model (eq. (70)) each qubit of a
two-qubit gate `U` is independently replaced by `I / 2` with probability `q` after the gate:
`E(ρ) = (1 - q) ^ 2 UρU† + q (1 - q) (terms with one qubit replaced) + q ^ 2 I / 4`. The terms
with one qubit replaced are products of states, so `E` maps every state to a separable state
once `(1 - q) ^ 2 σ + q ^ 2 I / 4` is separable for every state `σ`. Harrow and Nielsen show this
through the random robustness of the gate, `R_r(U) ≤ R_r(CNOT) = 8` (Proposition 3), which gives
`q²/(1 - q)² ≥ 8`, that is `q ≥ (8 - √8) / 7 ≈ 0.74` (eq. (72), `harrowNielsen_constant_sq`).
Here, by Parseval and the purity bound, the fifteen non-identity Pauli coefficients of a state
have `ℓ¹` norm at most `3 √5` (`sum_abs_coeff_le`), and the separable ball of
`UpperBounds.TwoQubit.isSeparable_of_sum_abs_le_one` gives separability for
`(3 √5 - 1) (1 - q) ^ 2 ≤ q ^ 2`, about `q ≥ 0.705` (`isSeparable_smul_add_smul_half`,
`isSeparable_depol2_of_le`, `sq_le_of_ge`), below Harrow and Nielsen's constant
(`isSeparable_depol2_gate`, improving the `7 / 8` of `UpperBounds.TwoQubit`).

**Classical simulation** (Harrow and Nielsen, Theorem 4 and Section III C). Gates are linear
maps `Φ` on two qubits, lifted to the register `ℂ^(ι → Fin 2)` as `Φ ⊗ id` (`liftPair`; on a
product operator it acts on the two factors, `liftPair_prodOp`, and `liftPair_id`). A gate
*preserves separability on products* (`IsSepPreserving`) when it maps every product of
one-qubit states to a separable state; noisy gates above the threshold
(`isSepPreserving_noisyGate`) and noise-free local gates (`isSepPreserving_conjL_kronecker`) do.
Separable states have finite decompositions into products of states (`exists_decomp`). The
classical process `simLaw` keeps a finitely supported distribution over product states; at each
gate it replaces the current product state `s` by the states `s[i ↦ A_k, j ↦ B_k]` with
probabilities `t_k`, where `∑_k t_k A_k ⊗ B_k` is a separable decomposition of the gate's output
on `s_i ⊗ s_j`. Then (`runQ_mixOp`, `harrowNielsen_simulation`) the output state of the circuit
*equals* the mixture of product states produced by the process, a probability distribution
(`IsValidLaw`, `weight`), and the probability of every outcome of a computational-basis
measurement equals the probability that the process followed by independent measurements of the
qubits (`prodProb`, `sum_prodProb`) gives it. For noisy circuits above Harrow and Nielsen's
threshold with noise-free one-qubit gates: `noisyCircuit_simulation`.

Sources: A. W. Harrow and M. A. Nielsen, *Robustness of quantum gates in the presence of
noise*, Phys. Rev. A 68, 012308 (2003), arXiv:quant-ph/0301108 (Section III B, Theorem 4;
Section III C; Section V A, Proposition 3 and eqs. (70)-(72)); K. Zyczkowski, P. Horodecki,
A. Sanpera and M. Lewenstein, Phys. Rev. A 58, 883 (1998), for the separable ball; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 16.4 (titled only).

## Main definitions

* `HarrowNielsen.depol2L`, `HarrowNielsen.conjL`, `HarrowNielsen.noisyGate`: noisy gates.
* `HarrowNielsen.IsSepPreserving`: two-qubit maps sending products of states to separable states.
* `HarrowNielsen.prodOp`, `HarrowNielsen.liftPair`, `HarrowNielsen.Gate`, `HarrowNielsen.runQ`:
  circuits on a register of qubits.
* `HarrowNielsen.decompOp`, `HarrowNielsen.mixOp`, `HarrowNielsen.stepLaw`,
  `HarrowNielsen.sepDecomp`, `HarrowNielsen.simLaw`, `HarrowNielsen.prodProb`: the classical
  process.

## Main statements

* `HarrowNielsen.sum_abs_coeff_le`, `HarrowNielsen.isSeparable_depol2_of_le`,
  `HarrowNielsen.isSeparable_depol2_gate`: noisy gates cannot entangle.
* `HarrowNielsen.isSepPreserving_noisyGate`, `HarrowNielsen.isSepPreserving_conjL_kronecker`.
* `HarrowNielsen.liftPair_prodOp`, `HarrowNielsen.liftPair_mixOp`, `HarrowNielsen.exists_decomp`.
* `HarrowNielsen.runQ_mixOp`, `HarrowNielsen.harrowNielsen_simulation`,
  `HarrowNielsen.noisyCircuit_simulation`: the classical simulation.

## Not formalized

The finite-precision part of Theorem 4 (decompositions to `l` bits, the `ε` error and the
`poly(p(n) / ε)` running time; here the decompositions are chosen, `sepDecomp`, and the
simulation is exact); the random robustness `R_r(U) = d_A d_B u₁ u₂`, the optimality of the
controlled-not and separability of gates with ancillas (the operation-separability theorem).
The constant `≈ 0.705` is not optimal for output separability: a Bell state, for instance,
becomes separable already at `q = 1 - 1 / √3`.
-/

open Matrix Finset UpperBounds.TwoQubit
open scoped Kronecker ComplexOrder MatrixOrder

namespace HarrowNielsen

/-! ## Separability of depolarized two-qubit states -/

section Separability

/-- **Parseval for the two-qubit Pauli expansion**: `∑_p Tr (σ_p ρ) ^ 2 = 4 Tr ρ²` for a positive
semidefinite `ρ` (whose Pauli coefficients are real). -/
theorem sum_sq_coeff {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) :
    ∑ p, (coeff p ρ).re ^ 2 = 4 * (ρ * ρ).trace.re := by
  have h := congrArg (fun X => (ρ * X).trace) (pauli_expansion ρ)
  simp only [Matrix.mul_smul, Matrix.mul_sum, trace_smul, trace_sum, smul_eq_mul] at h
  have hc : ∀ p, (ρ * pauli2 p).trace = coeff p ρ := fun p => by rw [coeff, trace_mul_comm]
  simp only [hc] at h
  have hreal : ∀ p, coeff p ρ = ((coeff p ρ).re : ℂ) :=
    fun p => Complex.ext rfl (by simp [coeff_im_eq_zero hρ p])
  have hsum : (1 / 4 : ℂ) * ∑ x, coeff x ρ * coeff x ρ =
      ((1 / 4 * ∑ x, (coeff x ρ).re ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [hreal x]
    ring
  rw [h, hsum, Complex.ofReal_re]
  ring

/-- **The Pauli `ℓ¹` norm of a two-qubit state**: `∑_{p ≠ 00} |Tr (σ_p ρ)| ≤ 3 √5`. By
Parseval and the purity bound `Tr ρ² ≤ 1`, the fifteen non-identity coefficients have
`∑ c_p ² ≤ 3`; Cauchy-Schwarz gives `(∑ |c_p|) ² ≤ 15 · 3`. -/
theorem sum_abs_coeff_le {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ∑ p ∈ univ.erase ((0, 0) : Fin 4 × Fin 4), |(coeff p ρ).re| ≤ 3 * √5 := by
  set E := univ.erase ((0, 0) : Fin 4 × Fin 4)
  have hpur : (ρ * ρ).trace.re ≤ 1 := by
    have h1 := UpperBounds.hsNormSq_le_one hρ htr
    have h2 := FreshAncilla.ofReal_hsNormSq ρ
    rw [hρ.isHermitian.eq] at h2
    rw [← h2, Complex.ofReal_re]
    exact h1
  have h00 : (coeff (0, 0) ρ).re = 1 := by
    rw [coeff, pauli2]
    simp [pauli, htr]
  have hsum := sum_sq_coeff hρ
  rw [← add_sum_erase _ _ (mem_univ ((0, 0) : Fin 4 × Fin 4)), h00] at hsum
  have hE : ∑ p ∈ E, (coeff p ρ).re ^ 2 ≤ 3 := by linarith
  have hcard : (E.card : ℝ) = 15 := by
    rw [card_erase_of_mem (mem_univ _)]
    simp
  have hcs : (∑ p ∈ E, |(coeff p ρ).re|) ^ 2 ≤ 45 := by
    calc (∑ p ∈ E, |(coeff p ρ).re|) ^ 2 ≤ E.card * ∑ p ∈ E, |(coeff p ρ).re| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = 15 * ∑ p ∈ E, (coeff p ρ).re ^ 2 := by simp only [hcard, sq_abs]
      _ ≤ 45 := by linarith
  have h5 : (3 * √5) ^ 2 = 45 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hS : 0 ≤ ∑ p ∈ E, |(coeff p ρ).re| := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ 3 * √5 := by positivity
  nlinarith

/-- **The separable ball, unnormalized**: `(1 / 4) ∑ d_p σ_p` is separable when
`∑_{p ≠ 00} |d_p| ≤ d_00`. -/
theorem isSeparable_of_sum_abs_le (d : Fin 4 × Fin 4 → ℝ)
    (hd : ∑ p ∈ univ.erase (0, 0), |d p| ≤ d (0, 0)) :
    IsSeparable ((1 / 4 : ℂ) • ∑ p, (d p : ℂ) • pauli2 p) := by
  set E := univ.erase ((0, 0) : Fin 4 × Fin 4)
  have hS : 0 ≤ ∑ p ∈ E, |d p| := sum_nonneg fun _ _ => abs_nonneg _
  rcases eq_or_lt_of_le (hS.trans hd) with h0 | h0
  · have hzero : ∀ p, d p = 0 := by
      intro p
      by_cases hp : p = (0, 0)
      · rw [hp, ← h0]
      · have hle : ∑ p ∈ E, |d p| ≤ 0 := by rw [h0]; exact hd
        have := (sum_eq_zero_iff_of_nonneg (s := E) (f := fun p => |d p|)
          fun _ _ => abs_nonneg _).1 (le_antisymm hle hS) p (mem_erase.2 ⟨hp, mem_univ p⟩)
        exact abs_eq_zero.1 this
    simp only [hzero, Complex.ofReal_zero, zero_smul, sum_const_zero, smul_zero]
    exact zero_mem _
  · set c : Fin 4 × Fin 4 → ℝ := fun p => d p / d (0, 0)
    have hc0 : c (0, 0) = 1 := div_self h0.ne'
    have hc : ∑ p ∈ E, |c p| ≤ 1 := by
      simp only [c, abs_div, abs_of_pos h0, ← sum_div]
      rwa [div_le_one h0]
    have hdc : ∀ p, ((d (0, 0) : ℝ) : ℂ) * (c p : ℂ) = d p := fun p => by
      have : d (0, 0) * c p = d p := mul_div_cancel₀ _ h0.ne'
      exact_mod_cast this
    have heq : (1 / 4 : ℂ) • ∑ p, (d p : ℂ) • pauli2 p =
        ((d (0, 0) : ℝ) : ℂ) • ((1 / 4 : ℂ) • ∑ p, (c p : ℂ) • pauli2 p) := by
      symm
      rw [smul_comm ((d (0, 0) : ℝ) : ℂ) (1 / 4 : ℂ), Finset.smul_sum (r := ((d (0, 0) : ℝ) : ℂ))]
      simp only [smul_smul, hdc]
    rw [heq]
    exact (isSeparable_of_sum_abs_le_one c hc0 hc).smul h0.le

/-- **Mixing a state with the maximally mixed state.** If `a, b ≥ 0` and `3 √5 a ≤ a + b`, then
`a ρ + b I / 4` is separable for every two-qubit state `ρ`. -/
theorem isSeparable_smul_add_smul_half {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : 3 * √5 * a ≤ a + b) :
    IsSeparable ((a : ℂ) • ρ + (b : ℂ) • (half ⊗ₖ half)) := by
  set c : Fin 4 × Fin 4 → ℝ := fun p => (coeff p ρ).re
  have hρexp : ρ = (1 / 4 : ℂ) • ∑ p, (c p : ℂ) • pauli2 p := by
    conv_lhs => rw [pauli_expansion ρ]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    congr 1
    exact Complex.ext rfl (by simp [c, coeff_im_eq_zero hρ p])
  have hhalf : half ⊗ₖ half = (1 / 4 : ℂ) • pauli2 (0, 0) := by
    simp only [half, pauli2, smul_kronecker, kronecker_smul, smul_smul, one_kronecker_one]
    simp [pauli]
    norm_num
  set d : Fin 4 × Fin 4 → ℝ := fun p => a * c p + if p = (0, 0) then b else 0
  have hX : (a : ℂ) • ρ + (b : ℂ) • (half ⊗ₖ half) = (1 / 4 : ℂ) • ∑ p, (d p : ℂ) • pauli2 p := by
    rw [hρexp, hhalf]
    simp only [d, Complex.ofReal_add, Complex.ofReal_mul, add_smul, sum_add_distrib, smul_add,
      mul_smul, ← Finset.smul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [smul_comm]
    · rw [smul_comm]
      refine congrArg _ ?_
      rw [sum_eq_single (0, 0)]
      · simp
      · intro p _ hp
        simp [hp]
      · simp
  rw [hX]
  refine isSeparable_of_sum_abs_le d ?_
  have h00 : c (0, 0) = 1 := by
    simp only [c, coeff, pauli2]
    simp [pauli, htr]
  have hE : ∀ p ∈ univ.erase ((0, 0) : Fin 4 × Fin 4), |d p| = a * |c p| := by
    intro p hp
    simp only [d, ite_eq_right (ne_of_mem_erase hp), add_zero, abs_mul, abs_of_nonneg ha]
  rw [sum_congr rfl hE, ← mul_sum]
  have := sum_abs_coeff_le hρ htr
  simp only [d, h00, mul_one, ↓reduceIte]
  nlinarith

/-- A one-qubit marginal of a two-qubit state is a state. -/
theorem isState_partialTraceRight {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsState (partialTraceRight ρ) :=
  ⟨hρ.partialTraceRight, by rw [trace_partialTraceRight, htr]⟩

theorem isState_partialTraceLeft {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsState (partialTraceLeft ρ) :=
  ⟨hρ.partialTraceLeft, by rw [trace_partialTraceLeft, htr]⟩

/-- **Depolarized two-qubit states are separable above `q ≈ 0.705`.** If both qubits of a
two-qubit state are depolarized with strength `q` and `(3 √5 - 1) (1 - q) ^ 2 ≤ q ^ 2`, the
result is separable. Following Harrow and Nielsen, eq. (71), the output splits as
`(1 - q) ^ 2 ρ + q ^ 2 I / 4` plus the two terms in which one qubit is replaced by `I / 2`,
which are products of states; the first part is in the separable ball by
`sum_abs_coeff_le`. -/
theorem isSeparable_depol2_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : (3 * √5 - 1) * (1 - q) ^ 2 ≤ q ^ 2) {ρ : TwoQubitMat} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : IsSeparable (depol2 q ρ) := by
  have hsplit : depol2 q ρ = ((((1 - q) ^ 2 : ℝ) : ℂ) • ρ + ((q ^ 2 : ℝ) : ℂ) • (half ⊗ₖ half)) +
      ((((1 - q) * q : ℝ) : ℂ) • (partialTraceRight ρ ⊗ₖ half) +
        ((q * (1 - q) : ℝ) : ℂ) • (half ⊗ₖ partialTraceLeft ρ)) := by
    rw [depol2]
    abel
  rw [hsplit]
  have h1q : 0 ≤ 1 - q := by linarith
  refine add_mem (isSeparable_smul_add_smul_half hρ htr (sq_nonneg _) (by linarith))
    (add_mem ?_ ?_)
  · exact isSeparable_kronecker (isState_partialTraceRight hρ htr) isState_half
      (mul_nonneg h1q hq0)
  · exact isSeparable_kronecker isState_half (isState_partialTraceLeft hρ htr)
      (mul_nonneg hq0 h1q)

/-- The condition of `isSeparable_depol2_of_le` holds for every `q ≥ 0.71`. -/
theorem sq_le_of_ge {q : ℝ} (hq : 71 / 100 ≤ q) (hq1 : q ≤ 1) :
    (3 * √5 - 1) * (1 - q) ^ 2 ≤ q ^ 2 := by
  have h5 : √5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hx0 : 0 ≤ 1 - q := by linarith
  have hx : (1 - q) ^ 2 ≤ (29 / 100) ^ 2 := by gcongr; linarith
  have hq2 : (71 / 100) ^ 2 ≤ q ^ 2 := by gcongr
  have hc : 0 ≤ 3 * √5 - 1 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  nlinarith

/-- The constant of Harrow and Nielsen, `q_HN = (8 - √8) / 7 ≈ 0.739`, solves
`q ^ 2 = 8 (1 - q) ^ 2`: `8` is the random robustness of the controlled-not, the largest among
two-qubit unitaries (Harrow and Nielsen, Proposition 3 and eq. (72)). -/
theorem harrowNielsen_constant_sq :
    ((8 - √8) / 7) ^ 2 = 8 * (1 - (8 - √8) / 7) ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  ring_nf
  rw [h]
  ring

/-- **Harrow and Nielsen's threshold**: at depolarizing strength `q ≥ (8 - √8) / 7 ≈ 0.739` on
both qubits after a two-qubit unitary, the output is separable for every input state, entangled
or not. (The bound `0.71` of `sq_le_of_ge` is below Harrow and Nielsen's constant: they ask for
separability of the gate with ancillas, while only separability of the outputs is needed.) -/
theorem isSeparable_depol2_gate {q : ℝ} (hq : (8 - √8) / 7 ≤ q) (hq1 : q ≤ 1) {U : TwoQubitMat}
    (hU : Uᴴ * U = 1) {ρ : TwoQubitMat} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    IsSeparable (depol2 q (U * ρ * Uᴴ)) := by
  have h8 : √8 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hq71 : 71 / 100 ≤ q := by linarith
  refine isSeparable_depol2_of_le (by linarith) hq1 (sq_le_of_ge hq71 hq1)
    (hρ.mul_mul_conjTranspose_same U) ?_
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, htr]

end Separability

/-! ## Noisy gates as linear maps -/

section Gates

theorem partialTraceLeft_add' (X Y : TwoQubitMat) :
    partialTraceLeft (X + Y) = partialTraceLeft X + partialTraceLeft Y := by
  ext i j
  simp [partialTraceLeft_apply, sum_add_distrib]

theorem partialTraceLeft_smul' (c : ℂ) (X : TwoQubitMat) :
    partialTraceLeft (c • X) = c • partialTraceLeft X := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]

/-- Depolarizing noise of strength `q` on both qubits, as a linear map: each qubit is
independently replaced by the maximally mixed state with probability `q`. On states it is
`UpperBounds.TwoQubit.depol2` (`depol2L_apply`). -/
noncomputable def depol2L (q : ℝ) : TwoQubitMat →ₗ[ℂ] TwoQubitMat where
  toFun X := (((1 - q) ^ 2 : ℝ) : ℂ) • X + (((1 - q) * q : ℝ) : ℂ) • (partialTraceRight X ⊗ₖ half) +
    ((q * (1 - q) : ℝ) : ℂ) • (half ⊗ₖ partialTraceLeft X) +
    ((q ^ 2 : ℝ) : ℂ) • (X.trace • (half ⊗ₖ half))
  map_add' X Y := by
    simp only [smul_add, partialTraceRight_add, partialTraceLeft_add', add_kronecker,
      kronecker_add, trace_add, add_smul]
    abel
  map_smul' c X := by
    simp only [partialTraceRight_smul, partialTraceLeft_smul', smul_kronecker, kronecker_smul,
      trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
    rw [smul_comm c (((1 - q) ^ 2 : ℝ) : ℂ), smul_comm c (((1 - q) * q : ℝ) : ℂ),
      smul_comm c ((q * (1 - q) : ℝ) : ℂ), smul_comm c ((q ^ 2 : ℝ) : ℂ)]

theorem depol2L_apply {q : ℝ} {X : TwoQubitMat} (htr : X.trace = 1) : depol2L q X = depol2 q X := by
  simp [depol2L, depol2, htr]

theorem trace_depol2L (q : ℝ) (X : TwoQubitMat) : (depol2L q X).trace = X.trace := by
  have hh : (half ⊗ₖ half).trace = 1 := by
    rw [trace_kronecker, isState_half.2, one_mul]
  simp only [depol2L, LinearMap.coe_mk, AddHom.coe_mk, trace_add, trace_smul, trace_kronecker,
    isState_half.2, trace_partialTraceRight, trace_partialTraceLeft, hh, mul_one, one_mul,
    smul_eq_mul]
  push_cast
  ring

/-- Conjugation by a two-qubit unitary, as a linear map. -/
noncomputable def conjL (U : TwoQubitMat) : TwoQubitMat →ₗ[ℂ] TwoQubitMat where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- **A noisy two-qubit gate** in the model of Harrow and Nielsen, eq. (70): the unitary `U`
followed by depolarizing noise of strength `q` on each of its two qubits. -/
noncomputable def noisyGate (q : ℝ) (U : TwoQubitMat) : TwoQubitMat →ₗ[ℂ] TwoQubitMat :=
    (depol2L q).comp (conjL U)

/-- A two-qubit channel *preserves separability on products* when it maps every product of
one-qubit states to a separable state of trace one. (By convexity it then maps separable states
to separable states; Harrow and Nielsen's class `SP` of Section III C.) -/
def IsSepPreserving (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) : Prop :=
  ∀ A B : M2, IsState A → IsState B → IsSeparable (Φ (A ⊗ₖ B)) ∧ (Φ (A ⊗ₖ B)).trace = 1

theorem isState_conj {A U : M2} (hA : IsState A) (hU : Uᴴ * U = 1) : IsState (U * A * Uᴴ) :=
  ⟨hA.1.mul_mul_conjTranspose_same U, by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, hA.2]⟩

theorem isState_kronecker {A B : M2} (hA : IsState A) (hB : IsState B) : (A ⊗ₖ B).trace = 1 := by
  rw [trace_kronecker, hA.2, hB.2, one_mul]

/-- **Noisy gates above Harrow and Nielsen's threshold preserve separability**: for every
two-qubit unitary `U` and `q ≥ (8 - √8) / 7`, the noisy gate maps product states to separable
states. -/
theorem isSepPreserving_noisyGate {q : ℝ} (hq : (8 - √8) / 7 ≤ q) (hq1 : q ≤ 1) {U : TwoQubitMat}
    (hU : Uᴴ * U = 1) : IsSepPreserving (noisyGate q U) := by
  intro A B hA hB
  have hAB : (A ⊗ₖ B).PosSemidef := hA.1.kronecker hB.1
  have htr := isState_kronecker hA hB
  have htrU : (U * (A ⊗ₖ B) * Uᴴ).trace = 1 := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one, htr]
  refine ⟨?_, ?_⟩
  · change IsSeparable (depol2L q (U * (A ⊗ₖ B) * Uᴴ))
    rw [depol2L_apply htrU]
    exact isSeparable_depol2_gate hq hq1 hU hAB htr
  · change (depol2L q (U * (A ⊗ₖ B) * Uᴴ)).trace = 1
    rw [trace_depol2L, htrU]

/-- **Noise-free local gates preserve separability**: conjugation by `u ⊗ v` maps a product of
states to a product of states. (Harrow and Nielsen treat one-qubit gates as two-qubit gates
acting trivially on one qubit.) -/
theorem isSepPreserving_conjL_kronecker {u v : M2} (hu : uᴴ * u = 1) (hv : vᴴ * v = 1) :
    IsSepPreserving (conjL (u ⊗ₖ v)) := by
  intro A B hA hB
  have heq : conjL (u ⊗ₖ v) (A ⊗ₖ B) = ((1 : ℝ) : ℂ) • ((u * A * uᴴ) ⊗ₖ (v * B * vᴴ)) := by
    change (u ⊗ₖ v) * (A ⊗ₖ B) * (u ⊗ₖ v)ᴴ = _
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Complex.ofReal_one,
      one_smul]
  rw [heq]
  refine ⟨isSeparable_kronecker (isState_conj hA hu) (isState_conj hB hv) zero_le_one, ?_⟩
  rw [Complex.ofReal_one, one_smul]
  exact isState_kronecker (isState_conj hA hu) (isState_conj hB hv)

end Gates

/-! ## Two-qubit gates on a register of qubits -/

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The product operator `⊗_l s_l` of one-qubit operators. -/
def prodOp (s : ι → M2) : FinTwoOp ι := Matrix.of fun x y => ∏ l, s l (x l) (y l)

/-- Setting the bits `i` and `j` of a basis state to the pair `a`. -/
def setPair (i j : ι) (x : ι → Fin 2) (a : Fin 2 × Fin 2) : ι → Fin 2 :=
  Function.update (Function.update x i a.1) j a.2

/-- **A two-qubit linear map acting on the qubits `i` and `j`** of the register, `Φ ⊗ id`:
`(Φ ⊗ id)(X)_{xy} = ∑_{a b} Φ(|a⟩⟨b|)_{(x_i x_j)(y_i y_j)} X_{x[ij ↦ a], y[ij ↦ b]}`. On product
operators it acts on the factors `i` and `j` (`liftPair_prodOp`), and it is the identity for
`Φ = id` (`liftPair_id`). -/
noncomputable def liftPair (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) (i j : ι) :
    FinTwoOp ι →ₗ[ℂ] FinTwoOp ι where
  toFun X := Matrix.of fun x y => ∑ a, ∑ b,
    Φ (single a b 1) (x i, x j) (y i, y j) * X (setPair i j x a) (setPair i j y b)
  map_add' X Y := by
    ext x y
    simp [mul_add, sum_add_distrib]
  map_smul' c X := by
    ext x y
    simp [mul_sum, mul_left_comm]

omit [Fintype ι] in
theorem liftPair_apply (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) (i j : ι) (X : FinTwoOp ι)
    (x y : ι → Fin 2) :
    liftPair Φ i j X x y = ∑ a, ∑ b,
      Φ (single a b 1) (x i, x j) (y i, y j) * X (setPair i j x a) (setPair i j y b) := rfl

omit [Fintype ι] in
theorem setPair_fst {i j : ι} (hij : i ≠ j) (x : ι → Fin 2) (a : Fin 2 × Fin 2) :
    setPair i j x a i = a.1 := by
  simp [setPair, Function.update_of_ne hij]

omit [Fintype ι] in
theorem setPair_snd (i j : ι) (x : ι → Fin 2) (a : Fin 2 × Fin 2) : setPair i j x a j = a.2 := by
  simp [setPair]

omit [Fintype ι] in
theorem setPair_of_ne {i j l : ι} (hi : l ≠ i) (hj : l ≠ j) (x : ι → Fin 2)
    (a : Fin 2 × Fin 2) : setPair i j x a l = x l := by
  simp [setPair, Function.update_of_ne hi, Function.update_of_ne hj]

omit [Fintype ι] in
theorem setPair_self (i j : ι) (x : ι → Fin 2) : setPair i j x (x i, x j) = x := by
  simp [setPair]

omit [Fintype ι] in
/-- **Acting on no qubit at all**: the identity map lifts to the identity. -/
theorem liftPair_id (i j : ι) (X : FinTwoOp ι) : liftPair LinearMap.id i j X = X := by
  ext x y
  rw [liftPair_apply]
  simp only [LinearMap.id_apply, single_apply, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (x i, x j), sum_eq_single (y i, y j)]
  · simp [setPair_self]
  · intro b _ hb
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hb h
  · simp
  · intro a _ ha
    refine sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact ha h
  · simp

/-- The factors of a product operator away from the qubits `i` and `j`. -/
def restProd (i j : ι) (s : ι → M2) (x y : ι → Fin 2) : ℂ :=
  ∏ l ∈ (univ.erase i).erase j, s l (x l) (y l)

/-- Splitting a product over the qubits into the factors at `i`, at `j` and the rest. -/
theorem prod_split {i j : ι} (hij : i ≠ j) (f : ι → ℂ) :
    ∏ l, f l = f i * (f j * ∏ l ∈ (univ.erase i).erase j, f l) := by
  rw [mul_prod_erase (univ.erase i) f (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    mul_prod_erase univ f (mem_univ i)]

theorem restProd_setPair {i j : ι} (s : ι → M2) (x y : ι → Fin 2) (a b : Fin 2 × Fin 2) :
    restProd i j s (setPair i j x a) (setPair i j y b) = restProd i j s x y := by
  refine prod_congr rfl fun l hl => ?_
  have hlj := ne_of_mem_erase hl
  have hli := ne_of_mem_erase (mem_of_mem_erase hl)
  rw [setPair_of_ne hli hlj, setPair_of_ne hli hlj]

/-- **Lifted maps act on the factors `i` and `j` of a product operator**:
`(Φ ⊗ id)(⊗_l s_l) = Φ(s_i ⊗ s_j) ⊗ (⊗_{l ≠ i, j} s_l)`. -/
theorem liftPair_prodOp (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) {i j : ι} (hij : i ≠ j) (s : ι → M2)
    (x y : ι → Fin 2) :
    liftPair Φ i j (prodOp s) x y = Φ (s i ⊗ₖ s j) (x i, x j) (y i, y j) * restProd i j s x y := by
  have hΦ : Φ (s i ⊗ₖ s j) = ∑ a, ∑ b, (s i a.1 b.1 * s j a.2 b.2) • Φ (single a b 1) := by
    conv_lhs => rw [matrix_eq_sum_single (s i ⊗ₖ s j)]
    simp only [map_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← map_smul, smul_single, smul_eq_mul, mul_one, kroneckerMap_apply]
  have hsplit : ∀ a b, prodOp s (setPair i j x a) (setPair i j y b) =
      s i a.1 b.1 * (s j a.2 b.2 * restProd i j s x y) := by
    intro a b
    rw [prodOp, of_apply, prod_split hij, setPair_fst hij, setPair_fst hij, setPair_snd,
      setPair_snd]
    congr 2
    exact restProd_setPair s x y a b
  rw [liftPair_apply, hΦ]
  simp only [hsplit, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-! ### Mixtures of product states -/

/-- The operator `∑_k t_k A_k ⊗ B_k` of a finite list of weighted pairs of one-qubit
operators. -/
def decompOp (L : List (ℝ × M2 × M2)) : TwoQubitMat :=
    (L.map fun e => (e.1 : ℂ) • (e.2.1 ⊗ₖ e.2.2)).sum

/-- A separable decomposition: nonnegative weights and one-qubit states. -/
def IsValidDecomp (L : List (ℝ × M2 × M2)) : Prop :=
  ∀ e ∈ L, 0 ≤ e.1 ∧ IsState e.2.1 ∧ IsState e.2.2

omit [Fintype ι] [DecidableEq ι] in
/-- **Separable operators have finite decompositions into products of states.** -/
theorem exists_decomp {X : TwoQubitMat} (hX : IsSeparable X) :
    ∃ L : List (ℝ × M2 × M2), IsValidDecomp L ∧ X = decompOp L := by
  induction hX using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨t, ht, A, B, hA, hB, rfl⟩ := hX
    exact ⟨[(t, A, B)], by simp [IsValidDecomp, ht, hA, hB], by simp [decompOp]⟩
  | zero => exact ⟨[], by simp [IsValidDecomp], by simp [decompOp]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨L₁, h₁, rfl⟩ := hX
    obtain ⟨L₂, h₂, rfl⟩ := hY
    exact ⟨L₁ ++ L₂, fun e he => (List.mem_append.1 he).elim (h₁ e) (h₂ e), by simp [decompOp]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The trace of a separable decomposition is the sum of its weights. -/
theorem trace_decompOp {L : List (ℝ × M2 × M2)} (hL : IsValidDecomp L) :
    (decompOp L).trace = (((L.map Prod.fst).sum : ℝ) : ℂ) := by
  induction L with
  | nil => simp [decompOp]
  | cons e L ih =>
    have he := hL e List.mem_cons_self
    have ih' := ih fun d hd => hL d (List.mem_cons_of_mem e hd)
    simp only [decompOp] at ih' ⊢
    rw [List.map_cons, List.sum_cons, trace_add, ih', trace_smul, trace_kronecker, he.2.1.2,
      he.2.2.2, List.map_cons, List.sum_cons]
    push_cast
    ring

/-- A product of one-qubit states with the qubits `i` and `j` replaced. -/
def updPair (s : ι → M2) (i j : ι) (A B : M2) : ι → M2 :=
  Function.update (Function.update s i A) j B

omit [Fintype ι] in
theorem updPair_isState {s : ι → M2} (hs : ∀ l, IsState (s l)) (i j : ι) {A B : M2}
    (hA : IsState A) (hB : IsState B) (l : ι) : IsState (updPair s i j A B l) := by
  unfold updPair
  by_cases hlj : l = j
  · subst hlj
    simpa using hB
  · rw [Function.update_of_ne hlj]
    by_cases hli : l = i
    · subst hli
      simpa using hA
    · rw [Function.update_of_ne hli]
      exact hs l

theorem prodOp_updPair {i j : ι} (hij : i ≠ j) (s : ι → M2) (A B : M2) (x y : ι → Fin 2) :
    prodOp (updPair s i j A B) x y = A (x i) (y i) * (B (x j) (y j) * restProd i j s x y) := by
  rw [prodOp, of_apply, prod_split hij]
  simp only [updPair, Function.update_self, Function.update_of_ne hij]
  congr 2
  refine prod_congr rfl fun l hl => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hl),
    Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hl))]

/-- The mixture `∑_e w_e ⊗_l s_{e,l}` of a finite list of weighted product operators. -/
def mixOp (P : List (ℝ × (ι → M2))) : FinTwoOp ι := (P.map fun e => (e.1 : ℂ) • prodOp e.2).sum

omit [DecidableEq ι] in
@[simp] theorem mixOp_nil : mixOp ([] : List (ℝ × (ι → M2))) = 0 := rfl

omit [DecidableEq ι] in
theorem mixOp_cons (e : ℝ × (ι → M2)) (P : List (ℝ × (ι → M2))) :
    mixOp (e :: P) = (e.1 : ℂ) • prodOp e.2 + mixOp P := by
  simp [mixOp]

omit [DecidableEq ι] in
theorem mixOp_append (P Q : List (ℝ × (ι → M2))) : mixOp (P ++ Q) = mixOp P + mixOp Q := by
  simp [mixOp]

omit [DecidableEq ι] in
theorem mixOp_map_mul (w : ℝ) (P : List (ℝ × (ι → M2))) :
    mixOp (P.map fun e => (w * e.1, e.2)) = (w : ℂ) • mixOp P := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [List.map_cons, mixOp_cons, mixOp_cons, ih, smul_add, smul_smul]
    push_cast
    rfl

theorem decompOp_apply_mul {i j : ι} (hij : i ≠ j) (L : List (ℝ × M2 × M2)) (s : ι → M2)
    (x y : ι → Fin 2) :
    decompOp L (x i, x j) (y i, y j) * restProd i j s x y =
      mixOp (L.map fun d => (d.1, updPair s i j d.2.1 d.2.2)) x y := by
  induction L with
  | nil => simp [decompOp]
  | cons d L ih =>
    rw [List.map_cons, mixOp_cons, Matrix.add_apply, ← ih]
    simp only [decompOp, List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, kroneckerMap_apply, prodOp_updPair hij]
    ring

/-- **One gate on a product state**: if `Φ(s_i ⊗ s_j) = ∑_k t_k A_k ⊗ B_k`, then
`(Φ ⊗ id)(⊗_l s_l) = ∑_k t_k ⊗_l s'_{k,l}` with `s'_k` equal to `s` except `A_k` at `i` and `B_k`
at `j`. -/
theorem liftPair_prodOp_eq_mixOp (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) {i j : ι} (hij : i ≠ j) {s :
    ι → M2}
    {L : List (ℝ × M2 × M2)} (hΦ : Φ (s i ⊗ₖ s j) = decompOp L) :
    liftPair Φ i j (prodOp s) = mixOp (L.map fun d => (d.1, updPair s i j d.2.1 d.2.2)) := by
  ext x y
  rw [liftPair_prodOp Φ hij, hΦ, decompOp_apply_mul hij]

/-- **One step of the classical simulation**: from a weighted product state `(w, s)`, each term
`(t, A, B)` of the decomposition `dec (s_i) (s_j)` gives the weighted product state
`(w t, s[i ↦ A, j ↦ B])`. Read as a stochastic process: the term is chosen with probability
`t`, and the qubits `i` and `j` are reset to the states `A` and `B`. -/
def stepLaw (dec : M2 → M2 → List (ℝ × M2 × M2)) (i j : ι) (P : List (ℝ × (ι → M2))) :
    List (ℝ × (ι → M2)) :=
  P.flatMap fun e => (dec (e.2 i) (e.2 j)).map fun d => (e.1 * d.1, updPair e.2 i j d.2.1 d.2.2)

theorem liftPair_mixOp (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) {i j : ι} (hij : i ≠ j)
    (dec : M2 → M2 → List (ℝ × M2 × M2)) :
    ∀ P : List (ℝ × (ι → M2)), (∀ e ∈ P, Φ (e.2 i ⊗ₖ e.2 j) = decompOp (dec (e.2 i) (e.2 j))) →
      liftPair Φ i j (mixOp P) = mixOp (stepLaw dec i j P)
  | [], _ => by simp [stepLaw]
  | e :: P, h => by
    rw [mixOp_cons, map_add, map_smul, liftPair_prodOp_eq_mixOp Φ hij (h e List.mem_cons_self),
      liftPair_mixOp Φ hij dec P fun e' he' => h e' (List.mem_cons_of_mem e he'), stepLaw,
      stepLaw, List.flatMap_cons, mixOp_append, ← mixOp_map_mul, List.map_map]
    rfl

end Register

/-! ## The classical simulation -/

section Simulation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A gate of a circuit: a linear map `map` on the two distinct qubits `fst` and `snd`. -/
structure Gate (ι : Type) where
  /-- The first qubit of the gate. -/
  fst : ι
  /-- The second qubit of the gate. -/
  snd : ι
  ne : fst ≠ snd
  /-- The two-qubit operation. -/
  map : TwoQubitMat →ₗ[ℂ] TwoQubitMat

/-- The state of the register after the circuit `C`, the first gate acting first. -/
noncomputable def runQ : List (Gate ι) → FinTwoOp ι → FinTwoOp ι
  | [], X => X
  | g :: C, X => runQ C (liftPair g.map g.fst g.snd X)

open Classical in
/-- A separable decomposition of `Φ (A ⊗ B)`, chosen when it exists (Harrow and Nielsen find it
by a search over a grid of product states, Carathéodory giving at most `16` terms). -/
noncomputable def sepDecomp (Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat) (A B : M2) : List (ℝ × M2 × M2) :=
  if h : IsSeparable (Φ (A ⊗ₖ B)) then Classical.choose (exists_decomp h) else []

theorem sepDecomp_spec {Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat} {A B : M2}
    (h : IsSeparable (Φ (A ⊗ₖ B))) :
    IsValidDecomp (sepDecomp Φ A B) ∧ Φ (A ⊗ₖ B) = decompOp (sepDecomp Φ A B) := by
  unfold sepDecomp
  split_ifs
  exact Classical.choose_spec (exists_decomp h)

/-- **The classical stochastic process** of Harrow and Nielsen (proof of Theorem 4): a list of
weighted product states, updated gate by gate by `stepLaw` with the separable decompositions of
the gates' outputs on product inputs. -/
noncomputable def simLaw : List (Gate ι) → List (ℝ × (ι → M2)) → List (ℝ × (ι → M2))
  | [], P => P
  | g :: C, P => simLaw C (stepLaw (sepDecomp g.map) g.fst g.snd P)

/-- A finitely supported distribution over product states: nonnegative weights, and every
factor a one-qubit state. -/
def IsValidLaw (P : List (ℝ × (ι → M2))) : Prop := ∀ e ∈ P, 0 ≤ e.1 ∧ ∀ l, IsState (e.2 l)

/-- The total weight of a list of weighted product states. -/
def weight (P : List (ℝ × (ι → M2))) : ℝ := (P.map Prod.fst).sum

omit [Fintype ι] in
theorem weight_map_updPair (w : ℝ) (s : ι → M2) (i j : ι) (L : List (ℝ × M2 × M2)) :
    weight (L.map fun d => (w * d.1, updPair s i j d.2.1 d.2.2)) = w * (L.map Prod.fst).sum := by
  induction L with
  | nil => simp [weight]
  | cons d L ih =>
    simp only [weight, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

omit [Fintype ι] in
/-- **One step of the process keeps a probability distribution over product states.** -/
theorem stepLaw_valid {Φ : TwoQubitMat →ₗ[ℂ] TwoQubitMat} (hΦ : IsSepPreserving Φ) (i j : ι) :
    ∀ P : List (ℝ × (ι → M2)), IsValidLaw P →
      IsValidLaw (stepLaw (sepDecomp Φ) i j P) ∧ weight (stepLaw (sepDecomp Φ) i j P) = weight P
  | [], _ => ⟨by simp [IsValidLaw, stepLaw], by simp [weight, stepLaw]⟩
  | e :: P, hP => by
    have he := hP e List.mem_cons_self
    obtain ⟨hsep, htr⟩ := hΦ (e.2 i) (e.2 j) (he.2 i) (he.2 j)
    obtain ⟨hvalid, heq⟩ := sepDecomp_spec hsep
    have ih := stepLaw_valid hΦ i j P fun e' he' => hP e' (List.mem_cons_of_mem e he')
    have hsum : (((sepDecomp Φ (e.2 i) (e.2 j)).map Prod.fst).sum : ℝ) = 1 := by
      have h := trace_decompOp hvalid
      rw [← heq, htr] at h
      exact_mod_cast h.symm
    refine ⟨?_, ?_⟩
    · intro e' he'
      rw [stepLaw, List.flatMap_cons, List.mem_append] at he'
      rcases he' with he' | he'
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he'
        have hd' := hvalid d hd
        exact ⟨mul_nonneg he.1 hd'.1, updPair_isState he.2 i j hd'.2.1 hd'.2.2⟩
      · exact ih.1 e' he'
    · have h2 := ih.2
      simp only [weight, stepLaw] at h2 ⊢
      rw [List.flatMap_cons, List.map_append, List.sum_append, h2, List.map_cons, List.sum_cons]
      have h3 := weight_map_updPair e.1 e.2 i j (sepDecomp Φ (e.2 i) (e.2 j))
      simp only [weight] at h3
      rw [h3, hsum, mul_one]

/-- **Harrow and Nielsen, Theorem 4 (exact form).** If every gate of the circuit `C` maps
products of one-qubit states to separable states (for instance noisy two-qubit gates above the
threshold, `isSepPreserving_noisyGate`, and noise-free one-qubit gates,
`isSepPreserving_conjL_kronecker`), then for every finitely supported distribution `P` over
product states, the circuit maps the mixture `∑_e w_e ⊗_l s_{e,l}` to the mixture given by the
classical stochastic process `simLaw C P`, which is again a distribution over product states of
the same total weight. -/
theorem runQ_mixOp (C : List (Gate ι)) (hC : ∀ g ∈ C, IsSepPreserving g.map)
    (P : List (ℝ × (ι → M2))) (hP : IsValidLaw P) :
    runQ C (mixOp P) = mixOp (simLaw C P) ∧ IsValidLaw (simLaw C P) ∧
      weight (simLaw C P) = weight P := by
  induction C generalizing P with
  | nil => exact ⟨rfl, hP, rfl⟩
  | cons g C ih =>
    have hg := hC g List.mem_cons_self
    have hstep := stepLaw_valid hg g.fst g.snd P hP
    have hlift : liftPair g.map g.fst g.snd (mixOp P) =
        mixOp (stepLaw (sepDecomp g.map) g.fst g.snd P) := by
      refine liftPair_mixOp g.map g.ne _ P fun e he => ?_
      have he' := hP e he
      exact (sepDecomp_spec (hg _ _ (he'.2 g.fst) (he'.2 g.snd)).1).2
    obtain ⟨h1, h2, h3⟩ := ih (fun g' hg' => hC g' (List.mem_cons_of_mem g hg')) _ hstep.1
    refine ⟨?_, h2, h3.trans hstep.2⟩
    rw [runQ, hlift, h1]
    rfl

/-- The probability of the outcome `y` of a computational-basis measurement of the product state
`⊗_l s_l`: the bits are independent, bit `l` being `y_l` with probability `(s_l)_{y_l y_l}`. -/
noncomputable def prodProb (s : ι → M2) (y : ι → Fin 2) : ℝ := ∏ l, (s l (y l) (y l)).re

omit [Fintype ι] [DecidableEq ι] in
theorem isState_diag {A : M2} (hA : IsState A) (a : Fin 2) : A a a = ((A a a).re : ℂ) := by
  have h := hA.1.isHermitian.apply a a
  rw [Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- The independent bits form a probability distribution on the outcomes. -/
theorem sum_prodProb {s : ι → M2} (hs : ∀ l, IsState (s l)) : ∑ y, prodProb s y = 1 := by
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset (Fin 2)))
    fun l b => (s l b b).re
  simp only [Fintype.piFinset_univ] at h
  simp only [prodProb]
  rw [← h]
  refine prod_eq_one fun l _ => ?_
  have := congrArg Complex.re (hs l).2
  simpa [trace, Complex.re_sum] using this

omit [DecidableEq ι] in
theorem prodOp_diag {s : ι → M2} (hs : ∀ l, IsState (s l)) (y : ι → Fin 2) :
    prodOp s y y = ((prodProb s y : ℝ) : ℂ) := by
  rw [prodOp, of_apply, prodProb, Complex.ofReal_prod]
  exact prod_congr rfl fun l _ => isState_diag (hs l) (y l)

omit [DecidableEq ι] in
/-- The measured distribution of a mixture of product states. -/
theorem re_mixOp_diag {P : List (ℝ × (ι → M2))} (hP : IsValidLaw P) (y : ι → Fin 2) :
    (mixOp P y y).re = (P.map fun e => e.1 * prodProb e.2 y).sum := by
  induction P with
  | nil => simp
  | cons e P ih =>
    rw [mixOp_cons, Matrix.add_apply, Complex.add_re,
      ih fun e' he' => hP e' (List.mem_cons_of_mem e he'), Matrix.smul_apply,
      prodOp_diag (hP e List.mem_cons_self).2, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, List.map_cons, List.sum_cons]

/-- **Classical simulation of circuits of separability-preserving gates** (Harrow and Nielsen,
Theorem 4, without the discretization). Start the register in a product state `⊗_l s_l` (for
instance a computational-basis state) and apply a circuit whose gates all map products of
states to separable states. The following classical process has exactly the output distribution
of a computational-basis measurement of the circuit's output state: keep a product state, at
each gate draw a term `(t, A, B)` of a separable decomposition of the gate's output on the
current factors with probability `t` and reset the two qubits to `A` and `B`, and finally
measure every qubit independently. In formulas: the output state is the mixture `simLaw` of
product states, a probability distribution, and the probability of every outcome `y` is
`∑_e w_e ∏_l (s_{e,l})_{y_l y_l}`. -/
theorem harrowNielsen_simulation (C : List (Gate ι)) (hC : ∀ g ∈ C, IsSepPreserving g.map)
    {s : ι → M2} (hs : ∀ l, IsState (s l)) :
    runQ C (prodOp s) = mixOp (simLaw C [(1, s)]) ∧ IsValidLaw (simLaw C [(1, s)]) ∧
      weight (simLaw C [(1, s)]) = 1 ∧
      ∀ y, (runQ C (prodOp s) y y).re =
        ((simLaw C [(1, s)]).map fun e => e.1 * prodProb e.2 y).sum := by
  have hP : IsValidLaw [((1 : ℝ), s)] := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨zero_le_one, hs⟩
  have hmix : mixOp [((1 : ℝ), s)] = prodOp s := by simp [mixOp]
  obtain ⟨h1, h2, h3⟩ := runQ_mixOp C hC _ hP
  rw [hmix] at h1
  refine ⟨h1, h2, by rw [h3]; simp [weight], fun y => ?_⟩
  rw [h1, re_mixOp_diag h2]

/-- **Noisy circuits above Harrow and Nielsen's threshold are classically simulable.** In a
circuit of two-qubit unitaries each followed by depolarizing noise of strength
`q ≥ (8 - √8) / 7 ≈ 0.739` on both of its qubits, together with noise-free one-qubit gates,
started in a product state, the measured output distribution is that of the classical process
`simLaw` over product states. -/
theorem noisyCircuit_simulation {q : ℝ} (hq : (8 - √8) / 7 ≤ q) (hq1 : q ≤ 1)
    (C : List (Gate ι))
    (hC : ∀ g ∈ C, (∃ U : TwoQubitMat, Uᴴ * U = 1 ∧ g.map = noisyGate q U) ∨
      ∃ u v : M2, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ g.map = conjL (u ⊗ₖ v))
    {s : ι → M2} (hs : ∀ l, IsState (s l)) (y : ι → Fin 2) :
    (runQ C (prodOp s) y y).re = ((simLaw C [(1, s)]).map fun e => e.1 * prodProb e.2 y).sum ∧
      IsValidLaw (simLaw C [(1, s)]) ∧ weight (simLaw C [(1, s)]) = 1 := by
  have hSP : ∀ g ∈ C, IsSepPreserving g.map := by
    intro g hg
    rcases hC g hg with ⟨U, hU, h⟩ | ⟨u, v, hu, hv, h⟩
    · rw [h]
      exact isSepPreserving_noisyGate hq hq1 hU
    · rw [h]
      exact isSepPreserving_conjL_kronecker hu hv
  obtain ⟨-, h2, h3, h4⟩ := harrowNielsen_simulation C hSP hs
  exact ⟨h4 y, h2, h3⟩

end Simulation

end HarrowNielsen
