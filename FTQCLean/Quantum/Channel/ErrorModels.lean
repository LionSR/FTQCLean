/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Twirling
import FTQCLean.Clifford.Matrix.Gates

/-!
# Quantum errors: single-qubit channels, twirling and independent noise

The error models of Gottesman's Chapter 1 ("Know your enemy: quantum errors") and the
discretization of errors of Section 2.4, on top of the Kraus families of
`FTQCLean.Quantum.Channel.Noise` and the Pauli twirling of `FTQCLean.Quantum.Channel.Twirling`.

On one qubit: the algebra of the Pauli matrices and their basis of the `2 × 2` matrices; the
bit-flip, bit-phase-flip, dephasing, depolarizing, amplitude damping and phase damping channels,
their action on density matrices in components, their composition laws (the Markovian decay of
coherence with time constant `T₂`) and their process matrices; the phase rotation `R_θ` and its
Pauli expansion `R_θ = cos θ I - i sin θ Z`, under which a coherent rotation becomes, after
twirling, a dephasing channel with error probability `sin² θ`; the unitary freedom of Kraus
representations, with the completely dephasing channel as a basis measurement and the phase
damping channel as a dephasing channel; Clifford twirling of any channel to a depolarizing
channel; a dephasing error turned into a bit-flip error by a Hadamard gate.

On a register: an independent channel `⨂ i, E_i` splits, according to the set of sites where a
nontrivial Kraus operator acts, into a part with at most `t` errors, which is a `t`-site error
map, and a remainder; for stochastic channels the remainder has trace equal to the probability of
more than `t` errors, which is at most `C(n, t + 1) ε^(t + 1)` (the warm-up of the proof of
Theorem 1.1).

Source: Gottesman, Sections 1.1-1.4 (pp. 9-24), eqs. (1.1)-(1.30); Section 2.4.1,
eqs. (2.20)-(2.24) (p. 30); Section 2.4.4, Corollary 2.5 (p. 33).

## Main definitions

* `qubitBasis`: the Pauli matrices `I`, `X`, `Y`, `Z` as a Hermitian error basis indexed by
  `Fin 4`; `pauliChannel p` is its Pauli channel.
* `bitFlipChannel p`, `bitPhaseFlipChannel p`, `phaseDampingChannel γ`.
* `rotationMixture θ`: the equal mixture of the rotations `R_θ` and `R_{-θ}`.
* `t2DephasingParam T t`: the error probability `(1 - e^{-t/T})/2` of Markovian dephasing.
* `cliffordTwirl K`: the Pauli twirl followed by the average over the Clifford rotation cycling
  `X → Y → Z`.
* `KrausFamily.restrict`, `KrausFamily.errorSet`, `KrausFamily.lowWeightPart`,
  `KrausFamily.highWeightPart`.

## Main statements

* `pauliX_mul_pauliY` and companions: `X Y = i Z`, `Y Z = i X`, `Z X = i Y`; anticommutation.
* `qubit_eq_sum_coeff`: every `2 × 2` matrix is `∑_σ (tr(σ A)/2) σ` (operator basis).
* `map_dephasingChannel_apply`, `map_amplitudeDampingChannel_apply`, `map_depolarizingChannel'`:
  eqs. (1.12), (1.25)-(1.26) in components, and (1.22).
* `map_depolarizingChannel_conj`: the depolarizing channel commutes with every unitary.
* `dephasingChannel_comp`, `depolarizingChannel_comp`, `amplitudeDampingChannel_comp`:
  composition laws; `t2Dephasing_comp`: the semigroup law of eq. (1.16).
* `rot_eq_cos_sub_sin`: eq. (2.20); `map_rotationMixture`: eq. (1.15);
  `twirl_single_rot`: the twirl of `R_θ` is the dephasing channel with `p = sin² θ`,
  the probabilities of eqs. (2.23)-(2.24).
* `KrausFamily.map_eq_of_unitary_mix`: unitary freedom of Kraus representations;
  `map_measureBasis_eq_dephasing`: the completely dephasing channel is the measurement of the
  standard basis; `map_phaseDampingChannel`: phase damping is dephasing.
* `chiDiag_amplitudeDampingChannel`: the Pauli-twirl approximation of amplitude damping.
* `map_cliffordTwirl`: Clifford twirling turns a channel into the depolarizing channel with
  `p = 1 - χ_{I I}`.
* `hadamard_conj_dephasing`: a dephasing error before a Hadamard gate is a bit flip after it
  (Section 1.4).
* `KrausFamily.map_pi_eq_low_add_high`, `KrausFamily.isSiteErrors_lowWeightPart`: an
  independent channel splits into a `t`-site error map and the part with more than `t` errors.
* `sum_prod_errorSet_eq`, `sum_prod_card_errorSet_eq`: the distribution of the error locations
  of independent noise, and the binomial distribution of their number (Section 1.3.2).
* `sum_prod_card_errorSet_gt_le`, `sum_prod_card_errorSet_gt_le_choose`: the union bound
  `C(n, t + 1) ε^(t + 1)` on the probability of more than `t` errors (Lemma 1.2 (a)).
* `KrausFamily.independent_approx_siteErrors`: an independent stochastic channel is a
  `t`-site error map plus a completely positive remainder of trace at most
  `C(n, t + 1) ε^(t + 1)` (the warm-up of the proof of Theorem 1.1).
-/

open Matrix

/-! ### The Pauli matrices of one qubit -/

section PauliAlgebra

namespace Matrix

private theorem zmod_two_one_add_one' : (1 : ZMod 2) + 1 = 0 :=
  rfl

@[simp] theorem pauliX_apply_zero_zero : pauliX 0 0 = 0 := by simp [pauliX]
@[simp] theorem pauliX_apply_zero_one : pauliX 0 1 = 1 := by simp [pauliX, zmod_two_one_add_one']
@[simp] theorem pauliX_apply_one_zero : pauliX 1 0 = 1 := by simp [pauliX]
@[simp] theorem pauliX_apply_one_one : pauliX 1 1 = 0 := by
  simp [pauliX, zmod_two_one_add_one']

@[simp] theorem pauliZ_apply_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ]
@[simp] theorem pauliZ_apply_zero_one : pauliZ 0 1 = 0 := by simp [pauliZ]
@[simp] theorem pauliZ_apply_one_zero : pauliZ 1 0 = 0 := by simp [pauliZ]
@[simp] theorem pauliZ_apply_one_one : pauliZ 1 1 = -1 := by simp [pauliZ]

@[simp] theorem pauliY_apply_zero_zero : pauliY 0 0 = 0 := by
  simp [pauliY, Matrix.mul_apply, F2.sum_univ_two]
@[simp] theorem pauliY_apply_zero_one : pauliY 0 1 = -Complex.I := by
  simp [pauliY, Matrix.mul_apply, F2.sum_univ_two]
@[simp] theorem pauliY_apply_one_zero : pauliY 1 0 = Complex.I := by
  simp [pauliY, Matrix.mul_apply, F2.sum_univ_two]
@[simp] theorem pauliY_apply_one_one : pauliY 1 1 = 0 := by
  simp [pauliY, Matrix.mul_apply, F2.sum_univ_two]

/-- Two qubit matrices are equal when their four entries are. -/
theorem qubit_ext {A B : Matrix (ZMod 2) (ZMod 2) ℂ} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    assumption

@[simp] theorem one_apply_zero_one' : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) 0 1 = 0 := by
  simp
@[simp] theorem one_apply_one_zero' : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) 1 0 = 0 := by
  simp

/-- The Pauli matrix `X` is Hermitian (Gottesman, p. 11). -/
theorem pauliX_conjTranspose : pauliXᴴ = pauliX :=
  qubit_ext (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])
    (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])

/-- The Pauli matrix `Y` is Hermitian (Gottesman, p. 11). -/
theorem pauliY_conjTranspose : pauliYᴴ = pauliY :=
  qubit_ext (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])
    (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])

/-- The Pauli matrix `Z` is Hermitian (Gottesman, p. 11). -/
theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ :=
  qubit_ext (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])
    (by simp [conjTranspose_apply]) (by simp [conjTranspose_apply])

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  simpa [pauliX_conjTranspose] using pauliX_conjTranspose_mul_self

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  simpa [pauliY_conjTranspose] using pauliY_conjTranspose_mul_self

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  simpa [pauliZ_conjTranspose] using pauliZ_conjTranspose_mul_self

/-- `X Y = i Z`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ :=
  qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
      F2.sum_univ_two])
    (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])

/-- `Y Z = i X`. -/
theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX :=
  qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
      F2.sum_univ_two])
    (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])

/-- `Z X = i Y`. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY :=
  qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
      F2.sum_univ_two])
    (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])

/-- `X` and `Z` anticommute: a bit flip and a phase flip anticommute (Gottesman, eq. (1.8),
p. 11). -/
theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) :=
  qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
      F2.sum_univ_two])
    (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])

theorem trace_pauliX : pauliX.trace = 0 := by simp [trace, F2.sum_univ_two]
theorem trace_pauliY : pauliY.trace = 0 := by simp [trace, F2.sum_univ_two]
theorem trace_pauliZ : pauliZ.trace = 0 := by simp [trace, F2.sum_univ_two]

end Matrix

/-- The four Pauli matrices `I`, `X`, `Y`, `Z` of one qubit, indexed by `Fin 4`
(Gottesman, eq. (1.3), p. 11). -/
noncomputable def qubitPauli : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ :=
  ![1, pauliX, pauliY, pauliZ]

/-- The sign of the conjugation of one Pauli matrix by another: `1` when they commute, `-1`
when they anticommute. -/
def qubitSign (u v : Fin 4) : ℂ :=
  if u = 0 ∨ v = 0 ∨ u = v then 1 else -1

/-- The Pauli matrices of one qubit as a Hermitian error basis. -/
noncomputable def qubitBasis : HermitianErrorBasis (Fin 4) (ZMod 2) where
  op := qubitPauli
  sign := qubitSign
  conjTranspose_op v := by
    fin_cases v
    exacts [conjTranspose_one, pauliX_conjTranspose, pauliY_conjTranspose,
      pauliZ_conjTranspose]
  op_mul_self v := by
    fin_cases v
    exacts [mul_one 1, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self]
  op_mul_op_mul_op u v := by
    fin_cases u <;> fin_cases v <;>
      refine qubit_ext ?_ ?_ ?_ ?_ <;>
      simp [qubitPauli, qubitSign, Matrix.mul_apply, F2.sum_univ_two]
  sum_sign_mul_star v w := by
    fin_cases v <;> fin_cases w <;> simp [qubitSign, Fin.sum_univ_four] <;> norm_num
  trace_op_mul_op v w := by
    fin_cases v <;> fin_cases w <;>
      simp [qubitPauli, trace, Matrix.mul_apply, F2.sum_univ_two, ZMod.card] <;> norm_num
  card_eq := by simp [ZMod.card]

@[simp] theorem qubitBasis_op (v : Fin 4) : qubitBasis.op v = qubitPauli v :=
  rfl

/-- The Pauli channel of Definition 1.4 is the Pauli channel of the qubit basis. -/
theorem pauliChannel_eq (p : Fin 4 → ℝ) : pauliChannel p = qubitBasis.pauliMixture p :=
  rfl

/-- **Pauli expansion of a qubit operator** (Gottesman, Section 2.4.4, proof of Corollary 2.5,
p. 33): `A = ∑_σ (tr(σ A)/2) σ` over `σ ∈ {I, X, Y, Z}`. -/
theorem qubit_eq_sum_coeff (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    A = ∑ v, ((2 : ℂ)⁻¹ * (qubitPauli v * A).trace) • qubitPauli v := by
  have h := qubitBasis.eq_sum_coeff A
  simpa [HermitianErrorBasis.coeff, ZMod.card] using h

end PauliAlgebra

/-! ### Single-qubit channels -/

section SingleQubit

/-- The bit-flip channel: `X` with probability `p` (the Pauli channel with `p_X = p`;
Gottesman, Definition 1.4, p. 15). -/
noncomputable def bitFlipChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![1 - p, p] ![1, pauliX]

/-- The bit-phase-flip channel: `Y` with probability `p` (Gottesman, Definition 1.4, p. 15). -/
noncomputable def bitPhaseFlipChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![1 - p, p] ![1, pauliY]

private theorem two_weights_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ i, 0 ≤ (![1 - p, p] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i
  exacts [sub_nonneg.mpr hp1, hp]

theorem isTP_bitFlipChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : (bitFlipChannel p).IsTP := by
  refine KrausFamily.isTP_mixture (two_weights_nonneg hp hp1) (by simp [Fin.sum_univ_two])
    fun i ↦ ?_
  fin_cases i
  exacts [by simp, pauliX_conjTranspose_mul_self]

theorem isTP_bitPhaseFlipChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (bitPhaseFlipChannel p).IsTP := by
  refine KrausFamily.isTP_mixture (two_weights_nonneg hp hp1) (by simp [Fin.sum_univ_two])
    fun i ↦ ?_
  fin_cases i
  exacts [by simp, pauliY_conjTranspose_mul_self]

theorem map_bitFlipChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (bitFlipChannel p).map ρ = ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliX * ρ * pauliX) := by
  rw [bitFlipChannel, KrausFamily.map_mixture (two_weights_nonneg hp hp1), Fin.sum_univ_two]
  simp [pauliX_conjTranspose]

theorem map_bitPhaseFlipChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (bitPhaseFlipChannel p).map ρ = ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliY * ρ * pauliY) := by
  rw [bitPhaseFlipChannel, KrausFamily.map_mixture (two_weights_nonneg hp hp1),
    Fin.sum_univ_two]
  simp [pauliY_conjTranspose]

/-- **The dephasing channel in components** (Gottesman, eq. (1.12), p. 12): the diagonal entries
are kept and the off-diagonal entries are multiplied by `1 - 2p`. -/
theorem map_dephasingChannel_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    (dephasingChannel p).map ρ a b = if a = b then ρ a b else (1 - 2 * p : ℝ) * ρ a b := by
  rw [map_dephasingChannel hp hp1, pauliZ_conjTranspose]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Matrix.mul_apply, F2.sum_univ_two] <;> ring

/-- The completely dephasing channel `R_{1/2}` removes the off-diagonal entries
(Gottesman, p. 12). -/
theorem map_dephasingChannel_half_apply (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    (dephasingChannel (1 / 2)).map ρ a b = if a = b then ρ a b else 0 := by
  rw [map_dephasingChannel_apply (by norm_num) (by norm_num)]
  norm_num

/-- Dephasing channels with `p > 1/2` are related to those with `p < 1/2` by a `Z` operation
(Gottesman, p. 12): `R_p(ρ) = Z R_{1-p}(ρ) Z`. -/
theorem map_dephasingChannel_one_sub {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel p).map ρ = pauliZ * (dephasingChannel (1 - p)).map ρ * pauliZ := by
  rw [map_dephasingChannel hp hp1, map_dephasingChannel (by linarith) (by linarith),
    pauliZ_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [show pauliZ * (pauliZ * ρ * pauliZ) * pauliZ = ρ by
      simp only [← Matrix.mul_assoc, pauliZ_mul_self, Matrix.one_mul]
      rw [Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one],
    show (1 - (1 - p) : ℝ) = p by ring]
  exact add_comm _ _

/-- **Composition of dephasing channels**: `R_p ∘ R_q = R_{p + q - 2 p q}`; the coherence factors
`1 - 2p` multiply. -/
theorem dephasingChannel_comp {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel p).map ((dephasingChannel q).map ρ) =
      (dephasingChannel (p + q - 2 * p * q)).map ρ := by
  ext a b
  rw [map_dephasingChannel_apply hp hp1, map_dephasingChannel_apply hq hq1,
    map_dephasingChannel_apply (by nlinarith) (by nlinarith)]
  split_ifs
  · rfl
  · push_cast
    ring

/-- The error probability `(1 - e^{-t/T₂})/2` of Markovian dephasing after time `t` with
dephasing time `T₂` (Gottesman, eq. (1.16), p. 13). -/
noncomputable def t2DephasingParam (T t : ℝ) : ℝ :=
  (1 - Real.exp (-t / T)) / 2

theorem t2DephasingParam_nonneg {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) :
    0 ≤ t2DephasingParam T t := by
  have : Real.exp (-t / T) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hT.le)
  unfold t2DephasingParam
  linarith

theorem t2DephasingParam_le_one {T t : ℝ} : t2DephasingParam T t ≤ 1 := by
  have := Real.exp_pos (-t / T)
  unfold t2DephasingParam
  linarith

/-- Markovian dephasing decays the off-diagonal entries by `e^{-t/T₂}` (Gottesman, eq. (1.16),
p. 13). -/
theorem map_t2Dephasing_apply {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) {a b : ZMod 2} (hab : a ≠ b) :
    (dephasingChannel (t2DephasingParam T t)).map ρ a b = Real.exp (-t / T) * ρ a b := by
  rw [map_dephasingChannel_apply (t2DephasingParam_nonneg hT ht) t2DephasingParam_le_one]
  simp only [hab, ↓reduceIte, t2DephasingParam]
  congr 1
  push_cast
  ring

/-- **Markovian dephasing is a semigroup** (Gottesman, eq. (1.16), p. 13): dephasing for time
`s` and then for time `t` is dephasing for time `s + t`. -/
theorem t2Dephasing_comp {T s t : ℝ} (hT : 0 < T) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel (t2DephasingParam T s)).map
        ((dephasingChannel (t2DephasingParam T t)).map ρ) =
      (dephasingChannel (t2DephasingParam T (s + t))).map ρ := by
  rw [dephasingChannel_comp (t2DephasingParam_nonneg hT hs) t2DephasingParam_le_one
    (t2DephasingParam_nonneg hT ht) t2DephasingParam_le_one]
  congr 2
  unfold t2DephasingParam
  rw [show -(s + t) / T = -s / T + -t / T by ring, Real.exp_add]
  ring_nf

/-- `X ρ X + Y ρ Y + Z ρ Z = 2 tr(ρ) I - ρ` for every qubit operator. -/
theorem pauli_twirl_sum (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ =
      (2 * ρ.trace) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) - ρ := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, F2.sum_univ_two, trace] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

/-- **The depolarizing channel as replacement by the maximally mixed state**
(Gottesman, eq. (1.22), p. 14): `D_p(ρ) = (1 - 4p/3) ρ + (4p/3) tr(ρ) I/2`. -/
theorem map_depolarizingChannel' {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ =
      ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((4 * p / 3 : ℝ) * (ρ.trace / 2)) • (1 : Matrix _ _ ℂ) := by
  rw [map_depolarizingChannel hp hp1, pauliX_conjTranspose, pauliY_conjTranspose,
    pauliZ_conjTranspose, pauli_twirl_sum]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- **The depolarizing channel in components** (Gottesman, eq. (1.21), p. 14). -/
theorem map_depolarizingChannel_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ 0 0 = (1 - 2 * p / 3 : ℝ) * ρ 0 0 + (2 * p / 3 : ℝ) * ρ 1 1 ∧
    (depolarizingChannel p).map ρ 0 1 = (1 - 4 * p / 3 : ℝ) * ρ 0 1 ∧
    (depolarizingChannel p).map ρ 1 0 = (1 - 4 * p / 3 : ℝ) * ρ 1 0 ∧
    (depolarizingChannel p).map ρ 1 1 = (1 - 2 * p / 3 : ℝ) * ρ 1 1 + (2 * p / 3 : ℝ) * ρ 0 0 := by
  rw [map_depolarizingChannel' hp hp1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [trace, F2.sum_univ_two] <;> ring

/-- The completely depolarizing channel `D_{3/4}` replaces every state by the maximally mixed
state (Gottesman, Definition 1.3 and p. 14). -/
theorem map_depolarizingChannel_three_quarters (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel (3 / 4)).map ρ = (ρ.trace / 2) • (1 : Matrix _ _ ℂ) := by
  rw [map_depolarizingChannel' (by norm_num) (by norm_num)]
  norm_num

/-- **The depolarizing channel is unitarily invariant** (Gottesman, p. 14: "invariant under any
kind of unitary rotation"): `D_p(U ρ Uᴴ) = U D_p(ρ) Uᴴ`. -/
theorem map_depolarizingChannel_conj {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {U : Matrix (ZMod 2) (ZMod 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ZMod 2) ℂ)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map (U * ρ * Uᴴ) = U * (depolarizingChannel p).map ρ * Uᴴ := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr : (U * ρ * Uᴴ).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle, h1, Matrix.one_mul]
  rw [map_depolarizingChannel' hp hp1, map_depolarizingChannel' hp hp1, htr, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, h2]

/-- The depolarizing channel shrinks the Bloch sphere uniformly (Gottesman, p. 15):
`D_p(σ) = (1 - 4p/3) σ` for `σ = X, Y, Z`. -/
theorem map_depolarizingChannel_pauli {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) {v : Fin 4}
    (hv : v ≠ 0) :
    (depolarizingChannel p).map (qubitPauli v) = ((1 - 4 * p / 3 : ℝ) : ℂ) • qubitPauli v := by
  rw [map_depolarizingChannel' hp hp1]
  fin_cases v
  · exact absurd rfl hv
  all_goals simp [qubitPauli, trace_pauliX, trace_pauliY, trace_pauliZ]

/-- **Composition of depolarizing channels**: `D_p ∘ D_q = D_{p + q - 4 p q / 3}`; the shrinking
factors `1 - 4p/3` multiply. -/
theorem depolarizingChannel_comp {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ((depolarizingChannel q).map ρ) =
      (depolarizingChannel (p + q - 4 * p * q / 3)).map ρ := by
  have htr : ((depolarizingChannel q).map ρ).trace = ρ.trace :=
    KrausFamily.trace_map (isTP_depolarizingChannel hq hq1) ρ
  rw [map_depolarizingChannel' hp hp1 ((depolarizingChannel q).map ρ), htr,
    map_depolarizingChannel' hq hq1, map_depolarizingChannel' (by nlinarith) (by nlinarith)]
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The amplitude damping channel in components** (Gottesman, eqs. (1.25)-(1.26), p. 15): the
population of `|1⟩` decays to `|0⟩` with probability `p` and the coherences are multiplied by
`√(1 - p)`. -/
theorem map_amplitudeDampingChannel_apply {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (amplitudeDampingChannel p).map ρ 0 0 = ρ 0 0 + p * ρ 1 1 ∧
    (amplitudeDampingChannel p).map ρ 0 1 = (√(1 - p) : ℝ) * ρ 0 1 ∧
    (amplitudeDampingChannel p).map ρ 1 0 = (√(1 - p) : ℝ) * ρ 1 0 ∧
    (amplitudeDampingChannel p).map ρ 1 1 = (1 - p : ℝ) * ρ 1 1 := by
  have h1 : ((√(1 - p) : ℝ) : ℂ) * ((√(1 - p) : ℝ) : ℂ) = 1 - (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
    push_cast
    ring
  have h2 : ((√p : ℝ) : ℂ) * ((√p : ℝ) : ℂ) = (p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp]
  have hA : ∀ x : ℂ, ((√p : ℝ) : ℂ) * x * ((√p : ℝ) : ℂ) = p * x := fun x ↦ by
    linear_combination x * h2
  have hB : ∀ x : ℂ, ((√(1 - p) : ℝ) : ℂ) * x * ((√(1 - p) : ℝ) : ℂ) = (1 - p) * x :=
    fun x ↦ by linear_combination x * h1
  simp only [KrausFamily.map_apply]
  change (∑ i : Fin 2, (_ : Matrix (ZMod 2) (ZMod 2) ℂ)) 0 0 = _ ∧
    (∑ i : Fin 2, (_ : Matrix (ZMod 2) (ZMod 2) ℂ)) 0 1 = _ ∧
    (∑ i : Fin 2, (_ : Matrix (ZMod 2) (ZMod 2) ℂ)) 1 0 = _ ∧
    (∑ i : Fin 2, (_ : Matrix (ZMod 2) (ZMod 2) ℂ)) 1 1 = _
  simp only [Fin.sum_univ_two, amplitudeDampingChannel]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mul_apply, diagonal_apply, hA, hB]
  ring

/-- The ground state `|0⟩⟨0|` is a fixed point of amplitude damping (Gottesman, p. 16). -/
theorem map_amplitudeDampingChannel_ground {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).map (Matrix.single 0 0 1) = Matrix.single 0 0 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := map_amplitudeDampingChannel_apply hp hp1 (Matrix.single 0 0 1)
  refine qubit_ext ?_ ?_ ?_ ?_ <;> simp_all

/-- At `p = 1` amplitude damping sends every state to the ground state (Gottesman, p. 16). -/
theorem map_amplitudeDampingChannel_one (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (amplitudeDampingChannel 1).map ρ = ρ.trace • Matrix.single 0 0 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := map_amplitudeDampingChannel_apply (p := 1) (by norm_num)
    le_rfl ρ
  refine qubit_ext ?_ ?_ ?_ ?_ <;> simp_all [trace, F2.sum_univ_two]

/-- **Composition of amplitude damping channels**: `A_p ∘ A_q = A_{1 - (1 - p)(1 - q)}`; the
survival probabilities `1 - p` multiply, as in a decay with time constant `T₁`
(Gottesman, p. 16). -/
theorem amplitudeDampingChannel_comp {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (amplitudeDampingChannel p).map ((amplitudeDampingChannel q).map ρ) =
      (amplitudeDampingChannel (1 - (1 - p) * (1 - q))).map ρ := by
  have hr : 0 ≤ 1 - (1 - p) * (1 - q) := by nlinarith
  have hr1 : 1 - (1 - p) * (1 - q) ≤ 1 := by nlinarith
  obtain ⟨a00, a01, a10, a11⟩ := map_amplitudeDampingChannel_apply hq hq1 ρ
  obtain ⟨b00, b01, b10, b11⟩ :=
    map_amplitudeDampingChannel_apply hp hp1 ((amplitudeDampingChannel q).map ρ)
  obtain ⟨c00, c01, c10, c11⟩ := map_amplitudeDampingChannel_apply hr hr1 ρ
  have hs : (√(1 - (1 - (1 - p) * (1 - q))) : ℝ) = √(1 - p) * √(1 - q) := by
    rw [sub_sub_cancel, Real.sqrt_mul (sub_nonneg.mpr hp1)]
  refine qubit_ext ?_ ?_ ?_ ?_
  · rw [b00, a00, a11, c00]; push_cast; ring
  · rw [b01, a01, c01, hs]; push_cast; ring
  · rw [b10, a10, c10, hs]; push_cast; ring
  · rw [b11, a11, c11]; push_cast; ring

end SingleQubit

/-! ### Coherent rotations and the discretization of errors -/

section Rotation

@[simp] theorem Qubit.rot_apply_zero_zero (θ : ℝ) :
    Qubit.rot θ 0 0 = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [Qubit.rot, diagonal_apply_eq, show (0 : F2).val + 1 = 1 from rfl, pow_one,
    show (-1 : ℂ) * (θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

@[simp] theorem Qubit.rot_apply_one_one (θ : ℝ) :
    Qubit.rot θ 1 1 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Qubit.rot, diagonal_apply_eq, show (1 : F2).val + 1 = 2 from rfl,
    show (-1 : ℂ) ^ 2 * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

@[simp] theorem Qubit.rot_apply_zero_one (θ : ℝ) : Qubit.rot θ 0 1 = 0 := by
  simp [Qubit.rot]

@[simp] theorem Qubit.rot_apply_one_zero (θ : ℝ) : Qubit.rot θ 1 0 = 0 := by
  simp [Qubit.rot]

/-- **The phase rotation in Pauli form** (Gottesman, eq. (2.20), p. 30):
`R_θ = cos θ I - i sin θ Z`. -/
theorem rot_eq_cos_sub_sin (θ : ℝ) :
    Qubit.rot θ = (Real.cos θ : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) -
      (Complex.I * Real.sin θ) • pauliZ := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
      one_apply_zero_one', one_apply_one_zero', pauliZ_apply_zero_zero, pauliZ_apply_zero_one,
      pauliZ_apply_one_zero, pauliZ_apply_one_one, Qubit.rot_apply_zero_zero,
      Qubit.rot_apply_zero_one, Qubit.rot_apply_one_zero, Qubit.rot_apply_one_one] <;>
    ring

/-- The Pauli coefficients of the rotation `R_θ`: `cos θ` on `I`, `-i sin θ` on `Z`, and none on
`X`, `Y` (Gottesman, eq. (2.21), p. 30). -/
theorem coeff_rot (θ : ℝ) :
    qubitBasis.coeff (Qubit.rot θ) = ![(Real.cos θ : ℂ), 0, 0, -(Complex.I * Real.sin θ)] := by
  refine qubitBasis.coeff_eq_of_eq_sum ?_
  rw [rot_eq_cos_sub_sin, Fin.sum_univ_four]
  change _ = (Real.cos θ : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) + (0 : ℂ) • pauliX +
    (0 : ℂ) • pauliY + (-(Complex.I * Real.sin θ)) • pauliZ
  rw [zero_smul, zero_smul, add_zero, add_zero, neg_smul, sub_eq_add_neg]

/-- **A coherent rotation, discretized** (Gottesman, Section 2.4.1, eqs. (2.21)-(2.24),
p. 30): the Pauli twirl of the unitary channel `R_θ` is the dephasing channel with error
probability `sin² θ`; after syndrome measurement the rotation is no error with probability
`cos² θ` and a `Z` error with probability `sin² θ`. -/
theorem twirl_single_rot (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (qubitBasis.twirl (KrausFamily.single (Qubit.rot θ))).map ρ =
      (dephasingChannel (Real.sin θ ^ 2)).map ρ := by
  have hs0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
  have hs1 : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
  have hcs : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
    rw [← Real.cos_sq_add_sin_sq θ]
    ring
  have hc : ∀ v, qubitBasis.chiDiag (KrausFamily.single (Qubit.rot θ)) v =
      Complex.normSq (qubitBasis.coeff (Qubit.rot θ) v) := fun v ↦
    Fintype.sum_unique (fun _ : Unit ↦ Complex.normSq (qubitBasis.coeff (Qubit.rot θ) v))
  have hn0 : Complex.normSq (qubitBasis.coeff (Qubit.rot θ) 0) = Real.cos θ ^ 2 := by
    rw [coeff_rot]
    change Complex.normSq (Real.cos θ : ℂ) = _
    rw [Complex.normSq_ofReal, sq]
  have hn1 : ∀ v : Fin 4, v = 1 ∨ v = 2 →
      Complex.normSq (qubitBasis.coeff (Qubit.rot θ) v) = 0 := by
    rintro v (rfl | rfl) <;> rw [coeff_rot] <;> exact Complex.normSq_zero
  have hn3 : Complex.normSq (qubitBasis.coeff (Qubit.rot θ) 3) = Real.sin θ ^ 2 := by
    rw [coeff_rot]
    change Complex.normSq (-(Complex.I * Real.sin θ)) = _
    rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal, one_mul,
      sq]
  rw [HermitianErrorBasis.map_twirl, map_dephasingChannel hs0 hs1, pauliZ_conjTranspose,
    Fin.sum_univ_four, hcs, hc, hc, hc, hc, hn0, hn1 1 (Or.inl rfl), hn1 2 (Or.inr rfl), hn3,
    Complex.ofReal_zero, zero_smul, zero_smul, add_zero, add_zero]
  change _ • (1 * ρ * 1) + _ = _
  rw [Matrix.mul_one, Matrix.one_mul]
  rfl

/-- The equal mixture of the rotations `R_θ` and `R_{-θ}`: the dephasing of a qubit coupled
to an environment qubit by `Z ⊗ Z` (Gottesman, eqs. (1.14)-(1.15), p. 13). -/
noncomputable def rotationMixture (θ : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![1 / 2, 1 / 2] ![Qubit.rot θ, Qubit.rot (-θ)]

/-- **Dephasing from an interaction with the environment** (Gottesman, eq. (1.15), p. 13): an
equal mixture of `R_θ ψ` and `R_{-θ} ψ` is the dephasing channel `R_{(1 - cos 2θ)/2}`. -/
theorem map_rotationMixture (θ : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (rotationMixture θ).map ρ = (dephasingChannel ((1 - Real.cos (2 * θ)) / 2)).map ρ := by
  have hp0 : 0 ≤ (1 - Real.cos (2 * θ)) / 2 := by
    have := Real.cos_le_one (2 * θ); linarith
  have hp1 : (1 - Real.cos (2 * θ)) / 2 ≤ 1 := by
    have := Real.neg_one_le_cos (2 * θ); linarith
  have hw : ∀ i, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  have hcsC := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hd : ∀ (φ : ℝ) (a b : ZMod 2), (Qubit.rot φ * ρ * (Qubit.rot φ)ᴴ) a b =
      Qubit.rot φ a a * ρ a b * star (Qubit.rot φ b b) := by
    intro φ a b
    simp only [Qubit.rot, diagonal_conjTranspose, diagonal_mul, mul_diagonal, diagonal_apply_eq,
      Pi.star_apply]
  ext a b
  rw [rotationMixture, KrausFamily.map_mixture hw, map_dephasingChannel_apply hp0 hp1,
    Fin.sum_univ_two, Real.cos_two_mul']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hd]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp only [Qubit.rot_apply_zero_zero, Qubit.rot_apply_one_one, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, star_sub, star_add, star_mul', star_neg, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    push_cast
  · linear_combination (ρ 0 0) * hcsC - (Complex.sin θ ^ 2 * ρ 0 0) * Complex.I_sq
  · linear_combination (Complex.sin θ ^ 2 * ρ 0 1) * Complex.I_sq
  · linear_combination (Complex.sin θ ^ 2 * ρ 1 0) * Complex.I_sq
  · linear_combination (ρ 1 1) * hcsC - (Complex.sin θ ^ 2 * ρ 1 1) * Complex.I_sq

end Rotation

/-! ### Unitary freedom of Kraus representations -/

section Freedom

/-- **Unitary freedom of the Kraus representation** (Gottesman, p. 10: "the decomposition into
`A_k` operators is not unique"; Wolf, Theorem 2.1): if `B_j = ∑_i u_{j i} A_i` for a matrix `u`
with orthonormal columns, `∑_j conj(u_{j i}) u_{j i'} = δ_{i i'}`, the two Kraus families define
the same map. -/
theorem KrausFamily.map_eq_of_unitary_mix {α β : Type} [Fintype α] {K L : KrausFamily α β}
    [DecidableEq K.Index] (u : L.Index → K.Index → ℂ)
    (hu : ∀ i i', ∑ j, u j i * star (u j i') = if i = i' then 1 else 0)
    (hL : ∀ j, L.op j = ∑ i, u j i • K.op i) (ρ : Matrix α α ℂ) : L.map ρ = K.map ρ := by
  have key : ∀ j, L.op j * ρ * (L.op j)ᴴ =
      ∑ i', ∑ i, (u j i * star (u j i')) • (K.op i * ρ * (K.op i')ᴴ) := by
    intro j
    rw [hL]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_comm]
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hu, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- The measurement of the standard basis of a qubit, with the projectors `|a⟩⟨a|` as Kraus
operators. -/
noncomputable def measureBasis : KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨ZMod 2, fun a ↦ Matrix.single a a 1⟩

/-- **The completely dephasing channel is a basis measurement** (Gottesman, Section 1.2.2,
pp. 12-13: "a completely dephasing channel converts a qubit into a probabilistic classical
bit"): the Kraus operators `I/√2`, `Z/√2` of `R_{1/2}` and the projectors `|0⟩⟨0|`, `|1⟩⟨1|`
define the same channel, two Kraus decompositions related by the Hadamard matrix. -/
theorem map_measureBasis_eq_dephasing (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    measureBasis.map ρ = (dephasingChannel (1 / 2)).map ρ := by
  ext a b
  rw [map_dephasingChannel_half_apply, KrausFamily.map_apply]
  change (∑ c : ZMod 2, (Matrix.single c c 1 * ρ * (Matrix.single c c 1)ᴴ :
    Matrix (ZMod 2) (ZMod 2) ℂ)) a b = _
  rw [Matrix.sum_apply, F2.sum_univ_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Matrix.mul_apply, Matrix.single_apply]

/-- The phase damping channel with parameter `γ`: Kraus operators `diag(1, √(1 - γ))` and
`diag(0, √γ)`; the environment learns that the qubit is in `|1⟩` with probability `γ`. -/
noncomputable def phaseDampingChannel (γ : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨Fin 2, ![Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - γ) : ℝ) : ℂ),
    Matrix.diagonal fun a ↦ if a = 0 then 0 else ((√γ : ℝ) : ℂ)]⟩

/-- **Phase damping is dephasing** (Gottesman, Section 1.2.2, p. 12, on the non-uniqueness of
the Kraus decomposition): the phase damping channel with parameter `γ` is the dephasing channel
with `p = (1 - √(1 - γ))/2`. -/
theorem map_phaseDampingChannel {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (phaseDampingChannel γ).map ρ = (dephasingChannel ((1 - √(1 - γ)) / 2)).map ρ := by
  have hs := Real.sqrt_nonneg (1 - γ)
  have hs1 : √(1 - γ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1 : ((√(1 - γ) : ℝ) : ℂ) ^ 2 = 1 - (γ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring
  have h2 : ((√γ : ℝ) : ℂ) ^ 2 = (γ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hγ]
  have hA : ∀ x : ℂ, ((√γ : ℝ) : ℂ) * x * ((√γ : ℝ) : ℂ) = γ * x := fun x ↦ by
    linear_combination x * h2
  have hB : ∀ x : ℂ, ((√(1 - γ) : ℝ) : ℂ) * x * ((√(1 - γ) : ℝ) : ℂ) = (1 - γ) * x :=
    fun x ↦ by linear_combination x * h1
  ext a b
  rw [map_dephasingChannel_apply (by linarith) (by linarith), KrausFamily.map_apply,
    show (1 - 2 * ((1 - √(1 - γ)) / 2) : ℝ) = √(1 - γ) by ring]
  change (∑ i : Fin 2, (_ : Matrix (ZMod 2) (ZMod 2) ℂ)) a b = _
  rw [Fin.sum_univ_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [phaseDampingChannel, Matrix.mul_apply, F2.sum_univ_two, Complex.conj_ofReal, hA, hB] <;>
    ring

/-- The phase damping channel is a quantum channel. -/
theorem isTP_phaseDampingChannel {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (phaseDampingChannel γ).IsTP := by
  refine KrausFamily.isTP_iff_forall_trace_map.mpr fun ρ ↦ ?_
  rw [map_phaseDampingChannel hγ hγ1]
  exact KrausFamily.trace_map (isTP_dephasingChannel (by
    have := Real.sqrt_le_one.mpr (show 1 - γ ≤ 1 by linarith); linarith)
    (by have := Real.sqrt_nonneg (1 - γ); linarith)) ρ

end Freedom

/-! ### Process matrices of the standard channels -/

section ProcessMatrices

/-- **The Pauli-twirl approximation of amplitude damping**: the diagonal of the process matrix of
the amplitude damping channel is `((1 + √(1-p))/2)², p/4, p/4, ((1 - √(1-p))/2)²` on
`I, X, Y, Z`; twirling turns amplitude damping into this Pauli channel. -/
theorem chiDiag_amplitudeDampingChannel {p : ℝ} (hp : 0 ≤ p) :
    qubitBasis.chiDiag (amplitudeDampingChannel p) =
      ![((1 + √(1 - p)) / 2) ^ 2, p / 4, p / 4, ((1 - √(1 - p)) / 2) ^ 2] := by
  have h0 : ∀ v, qubitBasis.coeff ((amplitudeDampingChannel p).op (0 : Fin 2)) v =
      ![(((1 + √(1 - p)) / 2 : ℝ) : ℂ), 0, 0, (((1 - √(1 - p)) / 2 : ℝ) : ℂ)] v := by
    intro v
    fin_cases v <;>
      simp [HermitianErrorBasis.coeff, amplitudeDampingChannel, qubitPauli, trace, Matrix.mul_apply,
        F2.sum_univ_two, ZMod.card] <;> ring
  have h1 : ∀ v, qubitBasis.coeff ((amplitudeDampingChannel p).op (1 : Fin 2)) v =
      ![0, ((√p / 2 : ℝ) : ℂ), Complex.I * ((√p / 2 : ℝ) : ℂ), 0] v := by
    intro v
    fin_cases v <;>
      simp [HermitianErrorBasis.coeff, amplitudeDampingChannel, qubitPauli, trace, Matrix.mul_apply,
        F2.sum_univ_two, ZMod.card, Matrix.single_apply] <;> ring
  have hpp : √p * √p = p := Real.mul_self_sqrt hp
  funext v
  change ∑ i : Fin 2, Complex.normSq (qubitBasis.coeff ((amplitudeDampingChannel p).op i) v) = _
  rw [Fin.sum_univ_two, h0, h1]
  fin_cases v
  · change Complex.normSq (((1 + √(1 - p)) / 2 : ℝ) : ℂ) + Complex.normSq 0 =
      ((1 + √(1 - p)) / 2) ^ 2
    rw [Complex.normSq_ofReal, Complex.normSq_zero, add_zero, sq]
  · change Complex.normSq 0 + Complex.normSq ((√p / 2 : ℝ) : ℂ) = p / 4
    rw [Complex.normSq_zero, zero_add, Complex.normSq_ofReal, div_mul_div_comm, hpp]
    ring
  · change Complex.normSq 0 + Complex.normSq (Complex.I * ((√p / 2 : ℝ) : ℂ)) = p / 4
    rw [Complex.normSq_zero, zero_add, Complex.normSq_mul, Complex.normSq_I, one_mul,
      Complex.normSq_ofReal, div_mul_div_comm, hpp]
    ring
  · change Complex.normSq (((1 - √(1 - p)) / 2 : ℝ) : ℂ) + Complex.normSq 0 =
      ((1 - √(1 - p)) / 2) ^ 2
    rw [Complex.normSq_ofReal, Complex.normSq_zero, add_zero, sq]

end ProcessMatrices

/-! ### Clifford twirling and the Hadamard gate -/

section Clifford

/-- The single-qubit Clifford rotation `C = (1/2) [[1 - i, -1 - i], [1 - i, 1 + i]]`, a rotation
by `2π/3` about the axis `(1, 1, 1)` of the Bloch sphere: it cycles `X → Y → Z → X`. -/
noncomputable def cycleClifford : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = 0 then (if b = 0 then (1 - Complex.I) / 2 else (-1 - Complex.I) / 2)
    else (if b = 0 then (1 - Complex.I) / 2 else (1 + Complex.I) / 2)

@[simp] theorem cycleClifford_apply_zero_zero : cycleClifford 0 0 = (1 - Complex.I) / 2 := by
  simp [cycleClifford]
@[simp] theorem cycleClifford_apply_zero_one : cycleClifford 0 1 = (-1 - Complex.I) / 2 := by
  simp [cycleClifford]
@[simp] theorem cycleClifford_apply_one_zero : cycleClifford 1 0 = (1 - Complex.I) / 2 := by
  simp [cycleClifford]
@[simp] theorem cycleClifford_apply_one_one : cycleClifford 1 1 = (1 + Complex.I) / 2 := by
  simp [cycleClifford]

/-- The cyclic relabelling `I ↦ I`, `X ↦ Y`, `Y ↦ Z`, `Z ↦ X` of the Pauli matrices. -/
def pauliCycle : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := by decide
  right_inv := by decide

theorem cycleClifford_mul_conjTranspose : cycleClifford * cycleCliffordᴴ = 1 := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, F2.sum_univ_two, conjTranspose_apply, Complex.ext_iff,
      map_ofNat] <;> norm_num

/-- `C σ_v Cᴴ = σ_{cycle v}`: `C` cycles `X → Y → Z → X`. -/
theorem cycleClifford_conj (v : Fin 4) :
    cycleClifford * qubitPauli v * cycleCliffordᴴ = qubitPauli (pauliCycle v) := by
  fin_cases v
  · simpa [qubitPauli, pauliCycle] using cycleClifford_mul_conjTranspose
  all_goals
    refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [qubitPauli, pauliCycle, Matrix.mul_apply, F2.sum_univ_two, conjTranspose_apply,
      Complex.ext_iff, map_ofNat] <;> norm_num

/-- The three powers `1`, `C`, `C²` of the cycling Clifford rotation. -/
noncomputable def cyclePower : Fin 3 → Matrix (ZMod 2) (ZMod 2) ℂ :=
  ![1, cycleClifford, cycleClifford * cycleClifford]

/-- The relabelling `I ↦ I`, `X ↦ Z`, `Y ↦ X`, `Z ↦ Y` of the Pauli matrices by `C²`. -/
def pauliCycle2 : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by decide
  right_inv := by decide

/-- The relabellings of the Pauli matrices by the powers of `C`. -/
def cyclePerm : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.refl _, pauliCycle, pauliCycle2]

theorem cyclePower_conj (k : Fin 3) (v : Fin 4) :
    cyclePower k * qubitPauli v * (cyclePower k)ᴴ = qubitPauli (cyclePerm k v) := by
  fin_cases k
  · simp [cyclePower, cyclePerm]
  · exact cycleClifford_conj v
  · have h2 : pauliCycle2 v = pauliCycle (pauliCycle v) := by
      fin_cases v <;> rfl
    change cycleClifford * cycleClifford * qubitPauli v * (cycleClifford * cycleClifford)ᴴ =
      qubitPauli (pauliCycle2 v)
    rw [h2, conjTranspose_mul, ← cycleClifford_conj, ← cycleClifford_conj]
    simp only [Matrix.mul_assoc]

/-- **Clifford twirl**: the Pauli twirl of a channel, conjugated by the three powers of the
cycling Clifford rotation `C` and averaged: `ρ ↦ (1/3) ∑_k C^k T(E)(C^{-k} ρ C^k) C^{-k}`. -/
noncomputable def cliffordTwirl (K : KrausFamily (ZMod 2) (ZMod 2)) :
    KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨Fin 3 × (qubitBasis.twirl K).Index, fun x ↦ ((√(1 / 3 : ℝ) : ℝ) : ℂ) •
    (cyclePower x.1 * (qubitBasis.twirl K).op x.2 * (cyclePower x.1)ᴴ)⟩

theorem map_cliffordTwirl_eq_average (K : KrausFamily (ZMod 2) (ZMod 2))
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (cliffordTwirl K).map ρ = (1 / 3 : ℂ) • ∑ k, cyclePower k *
      (qubitBasis.twirl K).map ((cyclePower k)ᴴ * ρ * cyclePower k) * (cyclePower k)ᴴ := by
  have hs : ((√(1 / 3 : ℝ) : ℝ) : ℂ) * ((√(1 / 3 : ℝ) : ℝ) : ℂ) = 1 / 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [KrausFamily.map_apply]
  change ∑ x : Fin 3 × (qubitBasis.twirl K).Index, _ = _
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cliffordTwirl, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal, hs,
    Matrix.mul_assoc]

/-- **Clifford twirling yields a depolarizing channel** (Gottesman, Section 1.2.3, pp. 13-14: the
depolarizing channel is the symmetric Pauli channel): the Clifford twirl of any qubit channel is
the depolarizing channel with error probability `1 - χ_{I I}`, one minus the entanglement
fidelity. -/
theorem map_cliffordTwirl {K : KrausFamily (ZMod 2) (ZMod 2)} (hK : K.IsTP)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (cliffordTwirl K).map ρ = (depolarizingChannel (1 - qubitBasis.chiDiag K 0)).map ρ := by
  set q := qubitBasis.chiDiag K
  have hq : ∀ v, 0 ≤ q v := qubitBasis.chiDiag_nonneg K
  have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by
    rw [← Fin.sum_univ_four]; exact qubitBasis.sum_chiDiag_of_isTP hK
  have hk : ∀ k, cyclePower k * (qubitBasis.twirl K).map ((cyclePower k)ᴴ * ρ * cyclePower k) *
      (cyclePower k)ᴴ = (qubitBasis.pauliMixture (q ∘ (cyclePerm k).symm)).map ρ := fun k ↦ by
    rw [qubitBasis.twirl_map_eq_pauliMixture,
      qubitBasis.conj_map_pauliMixture (cyclePerm k) (fun _ ↦ 1) (fun _ ↦ by simp)
        (fun v ↦ by rw [one_smul]; exact cyclePower_conj k v) hq ρ]
  have hw : ∀ i, 0 ≤ (![1 - (1 - q 0), (1 - q 0) / 3, (1 - q 0) / 3, (1 - q 0) / 3] :
      Fin 4 → ℝ) i := fun i ↦ by
    fin_cases i <;> simp <;> linarith [hq 0, hq 1, hq 2, hq 3]
  rw [map_cliffordTwirl_eq_average]
  simp_rw [hk]
  rw [depolarizingChannel, pauliChannel_eq, qubitBasis.map_pauliMixture hw, Fin.sum_univ_three]
  rw [qubitBasis.map_pauliMixture (p := q ∘ (cyclePerm 0).symm) (fun v ↦ hq _),
    qubitBasis.map_pauliMixture (p := q ∘ (cyclePerm 1).symm) (fun v ↦ hq _),
    qubitBasis.map_pauliMixture (p := q ∘ (cyclePerm 2).symm) (fun v ↦ hq _)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← add_smul, ← add_smul, smul_smul]
  congr 1
  fin_cases v
  · change (1 / 3 : ℂ) * ((q 0 : ℂ) + q 0 + q 0) = ((1 - (1 - q 0) : ℝ) : ℂ)
    push_cast
    ring
  · change (1 / 3 : ℂ) * ((q 1 : ℂ) + q 3 + q 2) = (((1 - q 0) / 3 : ℝ) : ℂ)
    rw [show ((1 - q 0) / 3 : ℝ) = 1 / 3 * (q 1 + q 3 + q 2) by linarith]
    push_cast
    ring
  · change (1 / 3 : ℂ) * ((q 2 : ℂ) + q 1 + q 3) = (((1 - q 0) / 3 : ℝ) : ℂ)
    rw [show ((1 - q 0) / 3 : ℝ) = 1 / 3 * (q 2 + q 1 + q 3) by linarith]
    push_cast
    ring
  · change (1 / 3 : ℂ) * ((q 3 : ℂ) + q 2 + q 1) = (((1 - q 0) / 3 : ℝ) : ℂ)
    rw [show ((1 - q 0) / 3 : ℝ) = 1 / 3 * (q 3 + q 2 + q 1) by linarith]
    push_cast
    ring

/-! #### The Hadamard gate -/

/-- The unnormalized Hadamard matrix `[[1, 1], [1, -1]]`. -/
private def hadamard0 : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

@[simp] private theorem hadamard0_apply_zero_zero : hadamard0 0 0 = 1 := by simp [hadamard0]
@[simp] private theorem hadamard0_apply_zero_one : hadamard0 0 1 = 1 := by simp [hadamard0]
@[simp] private theorem hadamard0_apply_one_zero : hadamard0 1 0 = 1 := by simp [hadamard0]
@[simp] private theorem hadamard0_apply_one_one : hadamard0 1 1 = -1 := by simp [hadamard0]

private theorem hadamard_eq : Qubit.hadamard = ((√2 : ℝ) : ℂ)⁻¹ • hadamard0 := by
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [Qubit.hadamard, show (1 : ZMod 2).val = 1 from rfl]

private theorem sqrt_two_inv_mul : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- Conjugating by the Hadamard gate is conjugating by `[[1, 1], [1, -1]]`, halved. -/
private theorem hadamard_conj_eq (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Qubit.hadamard * A * Qubit.hadamardᴴ = (1 / 2 : ℂ) • (hadamard0 * A * hadamard0ᴴ) := by
  rw [hadamard_eq, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, sqrt_two_inv_mul]

/-- The Hadamard gate is unitary. -/
theorem qubit_hadamard_mul_conjTranspose : Qubit.hadamard * Qubit.hadamardᴴ = 1 := by
  have h := hadamard_conj_eq 1
  rw [Matrix.mul_one] at h
  rw [h]
  refine qubit_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, F2.sum_univ_two,
      conjTranspose_apply] <;> norm_num

/-- The relabelling `X ↔ Z` of the Pauli matrices by the Hadamard gate. -/
def hadamardPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3

/-- The signs of the conjugation by the Hadamard gate: `H Y H = -Y`. -/
def hadamardSign : Fin 4 → ℂ :=
  ![1, 1, -1, 1]

/-- The conjugation table of the Hadamard gate (Gottesman, Section 1.4, p. 24: "a `Z` error
that occurs before a Hadamard gate will change into an `X` error after the gate"):
`H X H = Z`, `H Y H = -Y`, `H Z H = X`. -/
theorem hadamard_conj (v : Fin 4) :
    Qubit.hadamard * qubitPauli v * Qubit.hadamardᴴ =
      hadamardSign v • qubitPauli (hadamardPerm v) := by
  rw [hadamard_conj_eq]
  fin_cases v <;>
    refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [qubitPauli, hadamardSign, hadamardPerm, Equiv.swap_apply_of_ne_of_ne, Matrix.mul_apply,
      F2.sum_univ_two, conjTranspose_apply] <;>
    ring

/-- **A Hadamard gate exchanges the `X` and `Z` error probabilities of a Pauli channel**
(Gottesman, Section 1.4, p. 24). -/
theorem hadamard_conj_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ v, 0 ≤ p v)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Qubit.hadamard * (pauliChannel p).map (Qubit.hadamardᴴ * ρ * Qubit.hadamard) *
        Qubit.hadamardᴴ = (pauliChannel (p ∘ hadamardPerm)).map ρ := by
  have h := qubitBasis.conj_map_pauliMixture hadamardPerm hadamardSign
    (fun v ↦ by fin_cases v <;> simp [hadamardSign]) hadamard_conj hp ρ
  rw [pauliChannel_eq, h, pauliChannel_eq]
  rfl

/-- **Dephasing noise before a Hadamard gate is bit-flip noise after it** (Gottesman,
Section 1.4, p. 24): `H R_p(Hᴴ ρ H) Hᴴ = (1 - p) ρ + p X ρ X`. -/
theorem hadamard_conj_dephasing {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Qubit.hadamard * (dephasingChannel p).map (Qubit.hadamardᴴ * ρ * Qubit.hadamard) *
        Qubit.hadamardᴴ = (bitFlipChannel p).map ρ := by
  have hHZ : Qubit.hadamard * pauliZ * Qubit.hadamardᴴ = pauliX := by
    simpa [qubitPauli, hadamardSign, hadamardPerm] using hadamard_conj 3
  rw [map_dephasingChannel hp hp1, map_bitFlipChannel hp hp1, pauliZ_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [show Qubit.hadamard * (Qubit.hadamardᴴ * ρ * Qubit.hadamard) * Qubit.hadamardᴴ =
      (Qubit.hadamard * Qubit.hadamardᴴ) * ρ * (Qubit.hadamard * Qubit.hadamardᴴ) by
        simp only [Matrix.mul_assoc],
    show Qubit.hadamard * (pauliZ * (Qubit.hadamardᴴ * ρ * Qubit.hadamard) * pauliZ) *
        Qubit.hadamardᴴ = (Qubit.hadamard * pauliZ * Qubit.hadamardᴴ) * ρ *
          (Qubit.hadamard * pauliZ * Qubit.hadamardᴴ) by simp only [Matrix.mul_assoc],
    hHZ, qubit_hadamard_mul_conjTranspose, Matrix.one_mul, Matrix.mul_one]

end Clifford

/-! ### Independent channels and the number of error locations -/

namespace KrausFamily

section Restrict

variable {α β : Type}

/-- The subfamily of the Kraus operators whose index satisfies `s`: discarding the other Kraus
operators gives a completely positive map that need not preserve the trace. -/
def restrict (K : KrausFamily α β) (s : K.Index → Prop) [DecidablePred s] : KrausFamily α β :=
  ⟨{j // s j}, fun j ↦ K.op j.val⟩

/-- A map splits into the maps of a subfamily and of the complementary subfamily. -/
theorem map_eq_restrict_add [Fintype α] (K : KrausFamily α β) (s : K.Index → Prop)
    [DecidablePred s] (ρ : Matrix α α ℂ) :
    K.map ρ = (K.restrict s).map ρ + (K.restrict fun j ↦ ¬ s j).map ρ := by
  rw [map_apply, map_apply, map_apply]
  exact (Fintype.sum_subtype_add_sum_subtype s fun j ↦ K.op j * ρ * (K.op j)ᴴ).symm

open scoped MatrixOrder ComplexOrder in
/-- A subfamily of a quantum channel is trace nonincreasing. -/
theorem IsTP.restrict [Finite α] [DecidableEq α] [Fintype β] {K : KrausFamily α β}
    (h : K.IsTP) (s : K.Index → Prop) [DecidablePred s] : (K.restrict s).IsTraceNonincreasing := by
  have hK : ∑ j, (K.op j)ᴴ * K.op j = 1 := h
  have hsplit : (1 : Matrix α α ℂ) - (K.restrict s).effect =
      ∑ j : {j // ¬ s j}, (K.op j.val)ᴴ * K.op j.val := by
    rw [← hK, effect, ← Fintype.sum_subtype_add_sum_subtype s fun j ↦ (K.op j)ᴴ * K.op j]
    change _ + _ - ∑ j : {j // s j}, (K.op j.val)ᴴ * K.op j.val = _
    abel
  rw [IsTraceNonincreasing, Matrix.le_iff, hsplit]
  exact posSemidef_sum _ fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self _

end Restrict

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The set of sites at which the choice `j` of a Kraus operator on every site differs from the
distinguished choice `g` of no error: the error locations of the Kraus operator `⨂ i, K_{j i}`
(Gottesman, Section 1.3.2, p. 18). -/
def errorSet {κ : ι → Type} [∀ i, DecidableEq (κ i)] (g j : ∀ i, κ i) : Finset ι :=
  Finset.univ.filter fun i ↦ j i ≠ g i

omit [DecidableEq ι] in
theorem mem_errorSet {κ : ι → Type} [∀ i, DecidableEq (κ i)] {g j : ∀ i, κ i} {i : ι} :
    i ∈ errorSet g j ↔ j i ≠ g i := by
  simp [errorSet]

variable {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (K : ∀ i, KrausFamily (X i) (X i)) [∀ i, DecidableEq (K i).Index]

/-- The part of an independent channel `⨂ i, E_i` with errors on at most `t` sites: the Kraus
operators `⨂ i, K_{j i}` with `j i ≠ g i` for at most `t` sites (the map `F` in the proof of
Gottesman, Theorem 1.1, p. 22). -/
def lowWeightPart (g : ∀ i, (K i).Index) (t : ℕ) : KrausFamily (∀ i, X i) (∀ i, X i) :=
  (ManyBody.prodFamily K).restrict fun j ↦ (errorSet g j).card ≤ t

/-- The part of an independent channel with errors on more than `t` sites. -/
def highWeightPart (g : ∀ i, (K i).Index) (t : ℕ) : KrausFamily (∀ i, X i) (∀ i, X i) :=
  (ManyBody.prodFamily K).restrict fun j ↦ ¬ (errorSet g j).card ≤ t

omit [∀ i, DecidableEq (X i)] in
/-- An independent channel is the sum of its parts with at most and with more than `t`
errors. -/
theorem map_pi_eq_low_add_high (g : ∀ i, (K i).Index) (t : ℕ)
    (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (ManyBody.prodFamily K).map ρ = (lowWeightPart K g t).map ρ + (highWeightPart K g t).map ρ :=
  map_eq_restrict_add _ _ ρ

/-- **The part with at most `t` errors is a `t`-site error map** (Gottesman, proof of
Theorem 1.1, pp. 20-22): if the no-error Kraus operator on each site is a multiple of the
identity, every Kraus operator of the part with at most `t` error locations is an error on at
most `t` sites. -/
theorem isSiteErrors_lowWeightPart (g : ∀ i, (K i).Index)
    (hg : ∀ i, ∃ c : ℂ, (K i).op (g i) = c • 1) (t : ℕ) :
    (lowWeightPart K g t).IsSiteErrors t := by
  choose c hc using hg
  intro j
  change piKronecker (fun i ↦ (K i).op (j.val i)) ∈ _
  have hoff : ∀ i ∉ errorSet g j.val, (K i).op (j.val i) = c i • 1 := fun i hi ↦ by
    have hi' : j.val i = g i := by simpa [errorSet] using hi
    rw [hi', hc]
  rw [piKronecker_eq_smul_piKronecker_ite (errorSet g j.val) _ c hoff]
  exact (ManyBody.IsSupportedOn.smul _ (ManyBody.piKronecker_mem_supportedOperators
    fun i hi ↦ ite_eq_right hi)).mem_weightAtMostOperators j.property

/-- The part with at most `t` errors of an independent channel is trace nonincreasing. -/
theorem isTraceNonincreasing_lowWeightPart {K : ∀ i, KrausFamily (X i) (X i)}
    [∀ i, DecidableEq (K i).Index] (hK : ∀ i, (K i).IsTP) (g : ∀ i, (K i).Index) (t : ℕ) :
    (lowWeightPart K g t).IsTraceNonincreasing :=
  (KrausFamily.IsTP.prodFamily hK).restrict _

/-- For an independent channel of mixtures of isometries, `K_{i k} = √(w_{i k}) U_{i k}`, the
trace of the part of the channel with Kraus operators indexed by `s` is the probability of `s`
under the product distribution, times the trace of the input. -/
theorem trace_map_restrict_pi {K : ∀ i, KrausFamily (X i) (X i)} (w : ∀ i, (K i).Index → ℝ)
    (U : ∀ i, (K i).Index → Matrix (X i) (X i) ℂ) (hw : ∀ i k, 0 ≤ w i k)
    (hU : ∀ i k, (U i k)ᴴ * U i k = 1) (hK : ∀ i k, (K i).op k = ((√(w i k) : ℝ) : ℂ) • U i k)
    (s : (ManyBody.prodFamily K).Index → Prop) [DecidablePred s]
    (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (((ManyBody.prodFamily K).restrict s).map ρ).trace =
      ((∑ j : {j // s j}, ∏ i, w i (j.val i) : ℝ) : ℂ) * ρ.trace := by
  rw [trace_map_eq_trace_effect_mul, effect, Matrix.sum_mul, Matrix.trace_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((piKronecker fun i ↦ (K i).op (j.val i))ᴴ * piKronecker (fun i ↦ (K i).op (j.val i)) *
      ρ).trace = _
  rw [conjTranspose_piKronecker, piKronecker_mul]
  have h : ∀ i, ((K i).op (j.val i))ᴴ * (K i).op (j.val i) = (w i (j.val i) : ℂ) • 1 := fun i ↦ by
    rw [hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw _ _)]
  simp only [h]
  rw [HermitianErrorBasis.piKron_smul', piKronecker_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.ofReal_prod]

end Register

end KrausFamily

section Probability

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
  [∀ i, DecidableEq (κ i)]

/-- **The distribution of the error locations** (Gottesman, Section 1.3.2, p. 18): under
independent errors, the probability that the set of sites with an error is exactly `S` is
`∏_{i ∈ S} ε_i ∏_{i ∉ S} (1 - ε_i)`, where `ε_i = 1 - w_i(g_i)` is the error probability of
site `i`. -/
theorem sum_prod_errorSet_eq (w : ∀ i, κ i → ℝ) (hsum : ∀ i, ∑ k, w i k = 1) (g : ∀ i, κ i)
    (S : Finset ι) :
    ∑ j ∈ univ.filter (fun j ↦ KrausFamily.errorSet g j = S), ∏ i, w i (j i) =
      (∏ i ∈ S, (1 - w i (g i))) * ∏ i ∈ univ \ S, w i (g i) := by
  set A : ∀ i, Finset (κ i) := fun i ↦ if i ∈ S then univ.filter (· ≠ g i) else {g i}
  have hfilter : univ.filter (fun j ↦ KrausFamily.errorSet g j = S) = Fintype.piFinset A := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · rintro rfl i
      by_cases hi : j i = g i
      · simp [KrausFamily.mem_errorSet, hi]
      · simp [KrausFamily.mem_errorSet, hi]
    · intro h
      ext i
      have := h i
      rw [KrausFamily.mem_errorSet]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, mem_filter, mem_univ, true_and] at this
        simp [this, hi]
      · simp only [hi, ↓reduceIte, mem_singleton] at this
        simp [this, hi]
  have hcompl : ∀ i, ∑ k ∈ univ.filter (· ≠ g i), w i k = 1 - w i (g i) := fun i ↦ by
    rw [← hsum i, ← Finset.sum_filter_add_sum_filter_not univ (· ≠ g i) (w i)]
    simp [Finset.filter_eq']
  rw [hfilter, ← prod_univ_sum]
  have : ∀ i, ∑ k ∈ A i, w i k = if i ∈ S then 1 - w i (g i) else w i (g i) := fun i ↦ by
    by_cases hi : i ∈ S
    · simp [A, hi, hcompl]
    · simp [A, hi]
  simp only [this]
  rw [prod_ite, Finset.filter_mem_eq_inter, univ_inter]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext i
  simp

/-- **Independent errors with equal rates** (Gottesman, Section 1.3.2, p. 18, the table for the
3-qubit dephasing channel): the probability of errors at exactly `k` of the `n` sites is
`C(n, k) ε^k (1 - ε)^(n - k)`. -/
theorem sum_prod_card_errorSet_eq (w : ∀ i, κ i → ℝ) (hsum : ∀ i, ∑ k, w i k = 1)
    (g : ∀ i, κ i) {ε : ℝ} (hε : ∀ i, w i (g i) = 1 - ε) (k : ℕ) :
    ∑ j ∈ univ.filter (fun j ↦ (KrausFamily.errorSet g j).card = k), ∏ i, w i (j i) =
      (Fintype.card ι).choose k * ε ^ k * (1 - ε) ^ (Fintype.card ι - k) := by
  rw [← sum_fiberwise_of_maps_to (g := fun j ↦ KrausFamily.errorSet g j)
    (t := powersetCard k univ) (fun j hj ↦ by
      simp only [mem_filter, mem_univ, true_and] at hj
      simp [mem_powersetCard, hj])]
  have hS : ∀ S ∈ powersetCard k univ,
      ∑ j ∈ (univ.filter fun j ↦ (KrausFamily.errorSet g j).card = k).filter
          (fun j ↦ KrausFamily.errorSet g j = S), ∏ i, w i (j i) =
        ε ^ k * (1 - ε) ^ (Fintype.card ι - k) := fun S hS ↦ by
    rw [mem_powersetCard] at hS
    rw [Finset.filter_filter]
    have hfilt : (univ.filter fun j : ∀ i, κ i ↦ (KrausFamily.errorSet g j).card = k ∧
        KrausFamily.errorSet g j = S) = univ.filter fun j ↦ KrausFamily.errorSet g j = S := by
      ext j
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact hS.2
    rw [hfilt, sum_prod_errorSet_eq w hsum g S]
    simp only [hε, sub_sub_cancel, prod_const, card_sdiff_of_subset hS.1, card_univ, hS.2]
  rw [sum_congr rfl hS, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  ring

/-- **The union bound for more than `t` errors** (Gottesman, Lemma 1.2 (a), p. 19, for unequal
error rates): the probability of errors at more than `t` sites is at most the sum over the sets
`T` of `t + 1` sites of `∏_{i ∈ T} ε_i`. -/
theorem sum_prod_card_errorSet_gt_le (w : ∀ i, κ i → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hsum : ∀ i, ∑ k, w i k = 1) (g : ∀ i, κ i) (t : ℕ) :
    ∑ j ∈ univ.filter (fun j ↦ ¬ (KrausFamily.errorSet g j).card ≤ t), ∏ i, w i (j i) ≤
      ∑ T ∈ powersetCard (t + 1) univ, ∏ i ∈ T, (1 - w i (g i)) := by
  set f : (∀ i, κ i) → ℝ := fun j ↦ ∏ i, w i (j i)
  have hf : ∀ j, 0 ≤ f j := fun j ↦ prod_nonneg fun i _ ↦ hw i (j i)
  have hcompl : ∀ i, ∑ k ∈ univ.filter (· ≠ g i), w i k = 1 - w i (g i) := fun i ↦ by
    rw [← hsum i, ← Finset.sum_filter_add_sum_filter_not univ (· ≠ g i) (w i)]
    simp [Finset.filter_eq']
  -- each set `T` of `t + 1` sites: the probability that all of `T` has errors
  have hT : ∀ T : Finset ι, ∑ j, (if T ⊆ KrausFamily.errorSet g j then f j else 0) =
      ∏ i ∈ T, (1 - w i (g i)) := fun T ↦ by
    set B : ∀ i, Finset (κ i) := fun i ↦ if i ∈ T then univ.filter (· ≠ g i) else univ
    have hfilter : univ.filter (fun j ↦ T ⊆ KrausFamily.errorSet g j) = Fintype.piFinset B := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, B, subset_iff,
        KrausFamily.mem_errorSet]
      constructor
      · intro h i
        by_cases hi : i ∈ T
        · simp [hi, h hi]
        · simp [hi]
      · intro h i hi
        have := h i
        simp only [hi, ↓reduceIte, mem_filter, mem_univ, true_and] at this
        exact this
    rw [← sum_filter, hfilter, ← prod_univ_sum]
    have : ∀ i, ∑ k ∈ B i, w i k = if i ∈ T then 1 - w i (g i) else 1 := fun i ↦ by
      by_cases hi : i ∈ T
      · simp [B, hi, hcompl]
      · simp [B, hi, hsum]
    simp only [this]
    rw [prod_ite, prod_const_one, mul_one, Finset.filter_mem_eq_inter, univ_inter]
  calc ∑ j ∈ univ.filter (fun j ↦ ¬ (KrausFamily.errorSet g j).card ≤ t), f j
      ≤ ∑ j ∈ univ.filter (fun j ↦ ¬ (KrausFamily.errorSet g j).card ≤ t),
          ∑ T ∈ powersetCard (t + 1) univ, (if T ⊆ KrausFamily.errorSet g j then f j else 0) := by
        refine sum_le_sum fun j hj ↦ ?_
        simp only [mem_filter, mem_univ, true_and, not_le] at hj
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (s := KrausFamily.errorSet g j)
          (n := t + 1) hj
        have hmem : T ∈ powersetCard (t + 1) univ := by simp [mem_powersetCard, hTcard]
        calc f j = if T ⊆ KrausFamily.errorSet g j then f j else 0 := by simp [hTsub]
          _ ≤ _ := single_le_sum (f := fun T ↦ if T ⊆ KrausFamily.errorSet g j then f j else 0)
              (fun T _ ↦ by split_ifs <;> simp [hf]) hmem
    _ ≤ ∑ j, ∑ T ∈ powersetCard (t + 1) univ,
          (if T ⊆ KrausFamily.errorSet g j then f j else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
          sum_nonneg fun T _ ↦ by split_ifs <;> simp [hf]
    _ = ∑ T ∈ powersetCard (t + 1) univ, ∏ i ∈ T, (1 - w i (g i)) := by
        rw [sum_comm]
        exact sum_congr rfl fun T _ ↦ hT T

/-- **Probability of more than `t` errors** (Gottesman, Lemma 1.2 (a), p. 19): if every site
has error probability at most `ε`, the probability of errors at more than `t` of the `n` sites
is at most `C(n, t + 1) ε^(t + 1)`. -/
theorem sum_prod_card_errorSet_gt_le_choose (w : ∀ i, κ i → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hsum : ∀ i, ∑ k, w i k = 1) (g : ∀ i, κ i) {ε : ℝ} (hε : ∀ i, 1 - w i (g i) ≤ ε)
    (t : ℕ) :
    ∑ j ∈ univ.filter (fun j ↦ ¬ (KrausFamily.errorSet g j).card ≤ t), ∏ i, w i (j i) ≤
      (Fintype.card ι).choose (t + 1) * ε ^ (t + 1) := by
  have hle : ∀ i, w i (g i) ≤ 1 := fun i ↦ by
    rw [← hsum i]
    exact single_le_sum (fun k _ ↦ hw i k) (mem_univ _)
  refine (sum_prod_card_errorSet_gt_le w hw hsum g t).trans ?_
  calc ∑ T ∈ powersetCard (t + 1) univ, ∏ i ∈ T, (1 - w i (g i))
      ≤ ∑ T ∈ powersetCard (t + 1) univ, ε ^ (t + 1) := by
        refine sum_le_sum fun T hT ↦ ?_
        rw [mem_powersetCard] at hT
        rw [← hT.2, ← prod_const]
        exact Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr (hle i)) fun i _ ↦ hε i
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end Probability

namespace KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Independent channels are close to `t`-site error maps** (Gottesman, Section 1.3.4,
the warm-up of the proof of Theorem 1.1, p. 20): let `E = ⨂ i, E_i` be an independent channel
whose factors are mixtures `E_i(ρ) = ∑_k w_{i k} U_{i k} ρ U_{i k}ᴴ` of isometries, with the
no-error operator `U_{i g_i} = I` of probability at least `1 - ε`. Then `E = F + G`, where `F` is a
trace-nonincreasing `t`-site error map and `G` is completely positive with
`tr G(ρ) = q tr ρ` for a probability `q ≤ C(n, t + 1) ε^(t + 1)` of more than `t` errors. -/
theorem independent_approx_siteErrors {K : ∀ i, KrausFamily (X i) (X i)} (w : ∀ i, (K i).Index → ℝ)
    (U : ∀ i, (K i).Index → Matrix (X i) (X i) ℂ) (hw : ∀ i k, 0 ≤ w i k)
    (hsum : ∀ i, ∑ k, w i k = 1) (hU : ∀ i k, (U i k)ᴴ * U i k = 1)
    (hK : ∀ i k, (K i).op k = ((√(w i k) : ℝ) : ℂ) • U i k) (g : ∀ i, (K i).Index)
    (hg : ∀ i, U i (g i) = 1) {ε : ℝ} (hε : ∀ i, 1 - w i (g i) ≤ ε) (t : ℕ) :
    ∃ F G : KrausFamily (∀ i, X i) (∀ i, X i), F.IsSiteErrors t ∧ F.IsTraceNonincreasing ∧
      (∀ ρ, (ManyBody.prodFamily K).map ρ = F.map ρ + G.map ρ) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q ≤ (Fintype.card ι).choose (t + 1) * ε ^ (t + 1) ∧
        ∀ ρ, (G.map ρ).trace = q * ρ.trace := by
  classical
  have hTP : ∀ i, (K i).IsTP := fun i ↦ by
    change ∑ k, ((K i).op k)ᴴ * (K i).op k = 1
    simp only [hK, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw _ _)]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  refine ⟨lowWeightPart K g t, highWeightPart K g t,
    isSiteErrors_lowWeightPart K g (fun i ↦ ⟨((√(w i (g i)) : ℝ) : ℂ), by rw [hK, hg]⟩) t,
    isTraceNonincreasing_lowWeightPart hTP g t, map_pi_eq_low_add_high K g t, ?_⟩
  refine ⟨∑ j ∈ Finset.univ.filter (fun j ↦ ¬ (errorSet g j).card ≤ t), ∏ i, w i (j i),
    Finset.sum_nonneg fun j _ ↦ Finset.prod_nonneg fun i _ ↦ hw i (j i),
    sum_prod_card_errorSet_gt_le_choose w hw hsum g hε t, fun ρ ↦ ?_⟩
  rw [highWeightPart, trace_map_restrict_pi w U hw hU hK]
  congr 2
  exact (Finset.sum_subtype (Finset.univ.filter fun j ↦ ¬ (errorSet g j).card ≤ t)
    (p := fun j ↦ ¬ (errorSet g j).card ≤ t) (fun j ↦ by simp)
    (fun j ↦ ∏ i, w i (j i))).symm

end KrausFamily
