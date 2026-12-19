/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WordOverhead
import FTQCLean.FT.Hamiltonian.LinearCells

/-!
# Theorem 15.5 in the Hamiltonian model with a size linear in the size of the circuit

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), with its overhead
clause in the form of the book: when the simulated circuit has `T` locations, the simulation has
at most `K T log (2 + T / ε) ^ 29` locations.

The simulated circuit is the circuit of the word arranged in time steps as the tower simulates
it (`QHam.wordSize`): the Clifford circuit with feed-forward of the word on its register, one
ancilla per gate and the magic states of its `T` gates, one location per time step, with a wait
on every qubit at every step between its first and its last location. For a word of `k` gates
on `m` qubits its number `T` of locations is between `(k + 2 m)² / 12` and `3 (5 k + 2 m)²`
(`QHam.sq_le_wordSize`, `QHam.wordSize_le`), so the size of the simulation, quadratic in
`k + 2 m` (`QHam.thm155WordDistance_overhead`), is linear in `T`.

## Restriction

The overhead is polylogarithmic with respect to this arrangement of the word, not with respect
to an arrangement with fewer locations (gates on disjoint qubits in one time step, no ancilla
for a Hadamard gate or a `CNOT`, magic states prepared when they are needed). The towers of
this library cannot reach such an arrangement: the raw magic states are qubits of the input,
whose first locations have minimal rank (`MInj.MagicIn.minr`), and a model with feed-forward
performs a location after every location of smaller rank (`QHam.FFHamModel.time_rank`); so
every magic state waits from the first step that depends on a measurement to the step of its
gate, and a word of `k` gates `T` on one qubit has of the order of `k²` locations in every
schedule.

## Main definitions

* `QHam.wordSize gl`: the number of locations of the circuit of a word arranged in time steps.

## Main statements

* `QHam.thm155WordDistance_linear`, `QHam.thm155WordDistance_mixed_linear`: Clifford + `T`
  words, from a unit vector and from a mixed state of the bath.
* `QHam.thm155GateSetDistance_linear`, `QHam.thm155GateSetDistance_mixed_linear`: circuits over
  a finite gate set, compiled into a word of polylogarithmic length.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Theorem 10.4, Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309).
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The size of the circuit of a word**: the number of locations, waits included, of the
Clifford circuit with feed-forward of the word on its register, one ancilla per gate and the
magic states of its `T` gates, arranged with one location per time step. It is the level `0` of
the scheduled tower of the word with no round of distillation. -/
noncomputable def wordSize (gl : List (RGate ι)) : ℕ :=
  Fintype.card (wlev gl 0 0).B.L

/-- The circuit of a word of `k` gates on `m` qubits has at least `(k + 2 m)² / 12` locations. -/
theorem sq_le_wordSize (gl : List (RGate ι)) :
    (gl.length + 2 * Fintype.card ι) ^ 2 ≤ 12 * wordSize gl :=
  sq_le_card_wlev_zero gl

/-- The circuit of a word of `k` gates on `m` qubits has at least `k + 2 m` locations. -/
theorem le_wordSize (gl : List (RGate ι)) : gl.length + 2 * Fintype.card ι ≤ wordSize gl :=
  le_card_wlev_zero gl

/-- The circuit of a word of `k` gates on `m` qubits has at most `3 (5 k + 2 m)²` locations. -/
theorem wordSize_le (gl : List (RGate ι)) :
    wordSize gl ≤ 3 * (5 * gl.length + 2 * Fintype.card ι) ^ 2 := by
  have h := card_jlevelW_le (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth 0)) 0
  rw [pow_zero, one_mul] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  have hL0 : Fintype.card (Fac.depth 0).L = 0 := Fintype.card_eq_zero_iff.mpr ⟨Empty.elim⟩
  have ht := card_TIdx_le gl.get
  rw [card_compW, card_ccirc_L, card_Lv_depth, hL0]
  omega

end Size

/-- **A bound quadratic in `T` is linear in `V`** when `T ≤ V` and `T² ≤ 12 V`. -/
theorem quadBound_le_polyBound {K : ℝ} (hK : 0 ≤ K) (a : ℕ) {T V : ℕ} (h1 : T ≤ V)
    (h2 : T ^ 2 ≤ 12 * V) {ε : ℝ} (hε : 0 < ε) :
    quadBound K a T ε ≤ FProg.polyBound (12 * K) a V ε := by
  have hT : (1 : ℝ) ≤ 2 + T / ε := by
    have : (0 : ℝ) ≤ T / ε := by positivity
    linarith
  have hlog : Real.log (2 + T / ε) ≤ Real.log (2 + V / ε) :=
    Real.log_le_log (by linarith) (by
      have : (T : ℝ) / ε ≤ V / ε := div_le_div_of_nonneg_right (by exact_mod_cast h1) hε.le
      linarith)
  have h2' : (T : ℝ) ^ 2 ≤ 12 * V := by exact_mod_cast h2
  unfold quadBound FProg.polyBound
  calc K * (T : ℝ) ^ 2 * Real.log (2 + T / ε) ^ a
      ≤ K * (12 * V) * Real.log (2 + V / ε) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2' hK)
          (pow_le_pow_left₀ (Real.log_nonneg hT) hlog a)
          (pow_nonneg (Real.log_nonneg hT) a) (by positivity)
    _ = 12 * K * V * Real.log (2 + V / ε) ^ a := by ring

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance and a size linear in the size of the circuit** (Gottesman, Theorem 15.5,
p. 309, in the model of Definition 15.2). There are a threshold `pT > 0` and a constant `K`
with the following property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†`
on the register `|0…0⟩`, any coupling strength `η < pT` and any `ε > 0`. Then there are a
number `r` of rounds of distillation and a level `n` of the scheduled tower of the word, with at
most `K T log (2 + T / ε) ^ 29` locations, `T = QHam.wordSize gl` the number of locations of
the circuit of the word arranged in time steps, that simulates the output distribution of the
word within statistical distance `ε` in the Hamiltonian model with coupling strength `η`.

Restrictions with respect to the book's statement:

* `T` is the size of one arrangement of the word: one location per time step, an ancilla per
  gate, the magic states present from the first step. It is of the order of `(k + 2 m)²` for
  `k` gates on `m` qubits. The overhead is not polylogarithmic with respect to an arrangement
  of the word with fewer locations (see the module docstring);
* the others are those of `QHam.thm155WordDistance_overhead`. -/
theorem thm155WordDistance_linear : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_overhead.{u}
  refine ⟨pT, hpT, 12 * K, by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1.trans (quadBound_le_polyBound hK 29 (le_wordSize gl) (sq_le_wordSize gl) hε),
    h2⟩

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and a size linear in the size of the circuit** (Gottesman,
Theorem 15.5, p. 309): `QHam.thm155WordDistance_linear` with the outcome distribution from every
mixed state of the bath. The restrictions are those of `QHam.thm155WordDistance_linear` and
`QHam.thm155WordDistance_mixed`. -/
theorem thm155WordDistance_mixed_linear : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_linear.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and a
size linear in the size of the compiled circuit** (Gottesman, Theorem 15.5, p. 309, in the model
of Definition 15.2, with Section 15.1.1). There is a threshold `pT > 0`, and for every finite
gate set `U` of unitary gates, each on at least one qubit, a constant `K`, with the following
property. Take any bath `H`, any circuit `c` of `N` gates of the set on the register `|0…0⟩`,
any coupling strength `η < pT` and any `ε > 0`. Then there are a Clifford + `T` word `gl` of at
most `K N log (2 + N / (ε / 2)) ^ 4` gates, a number `r` of rounds of distillation and a level
`n` of the scheduled tower of the word, with at most `K T log (2 + T / (ε / 2)) ^ 29`
locations, `T = QHam.wordSize gl` the number of locations of the circuit of the word arranged
in time steps, that simulates the measurement distribution of `c` within statistical distance
`ε` in the Hamiltonian model with coupling strength `η`.

Restrictions with respect to the book's statement: the two overheads are stated separately,
that of the compilation with respect to the number of gates of `c` and that of the simulation
with respect to the size of the arrangement of the compiled word
(see `QHam.thm155WordDistance_linear`); the others are those of
`QHam.thm155GateSetDistance_overhead`. -/
theorem thm155GateSetDistance_linear : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (ε / 2) ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, K₁, hK₁, h⟩ := thm155WordDistance_linear.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  refine ⟨K₁ + K₂, by positivity, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  have hmono : ∀ (a T : ℕ) {K K' : ℝ}, K ≤ K' →
      FProg.polyBound K a T (ε / 2) ≤ FProg.polyBound K' a T (ε / 2) := fun a T K K' hKK => by
    have hT : (1 : ℝ) ≤ 2 + T / (ε / 2) := by
      have : (0 : ℝ) ≤ T / (ε / 2) := by positivity
      linarith
    unfold FProg.polyBound
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKK (Nat.cast_nonneg T))
      (pow_nonneg (Real.log_nonneg hT) a)
  exact ⟨gl, r, n, hlen.trans (hmono 4 _ (by linarith)), hsz.trans (hmono 29 _ (by linarith)),
    hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath and a size linear in the size of the compiled circuit**:
`QHam.thm155GateSetDistance_linear` with the outcome distribution from every mixed state of the
bath. The restrictions are those of `QHam.thm155GateSetDistance_linear` and
`QHam.thm155GateSetDistance_mixed`. -/
theorem thm155GateSetDistance_mixed_linear : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤ FProg.polyBound K 29 (wordSize gl) (ε / 2) ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_linear.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, r, n, hlen, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, r, n, hlen, hsz, hS.mixed⟩

end GateSet

end QHam
