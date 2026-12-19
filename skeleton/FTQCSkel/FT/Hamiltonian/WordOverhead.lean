/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCSkel.FT.Hamiltonian.GateSetThreshold
import FTQCSkel.FT.Hamiltonian.OverheadRounds

/-!
# Theorem 15.5 in the Hamiltonian model with an explicit size bound

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), with its overhead
clause in a first form: the number of rounds of distillation and the level of the scheduled
tower are chosen in closed form (`QHam.exists_rounds_level_le`), and the simulation of a word of
`k` gates on `m` qubits within statistical distance `ε` has at most
`K T² log (2 + T / ε) ^ 29` locations, `T = k + 2 m`, with `K` an absolute constant.

The bound is quadratic in `T`: the level `0` of the scheduled tower has one location per time
step. This falls short of the book's claim of an overhead polylogarithmic in `T / ε`, that is, a
size linear in `T` up to the polylogarithmic factor.

## Main statements

* `QHam.ffSimulates_wlev_of_one_le`: every level simulates the word within distance `1`.
* `QHam.thm155WordDistance_overhead`, `QHam.thm155WordDistance_mixed_overhead`: Clifford + `T`
  words, from a unit vector and from a mixed state of the bath.
* `QHam.thm155GateSetDistance_overhead`, `QHam.thm155GateSetDistance_mixed_overhead`: circuits
  over a finite gate set, with `K T² log (2 + T / ε) ^ 37`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309); Section 15.1.1.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

-- SKEL unit=g15.oh_word size=S route=exists_ffHamModelW, norm_evolution_eq_one, statDist_le_one
/-- **Every level of the scheduled tower of a word simulates the word within statistical
distance `ε ≥ 1`** in the Hamiltonian model: the model exists at every coupling strength, its
evolution preserves the norm, and two probability distributions are within distance `1`. -/
theorem ffSimulates_wlev_of_one_le (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (r n : ℕ)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 1 ≤ ε) :
    FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n) (isoM (wlev gl r n).ι *ᵥ tT)
      (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  sorry

-- SKEL unit=g15.oh_word size=M route=thm155WordDistance_rw with exists_rounds_level_le
/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance and an explicit size** (Gottesman, Theorem 15.5, p. 309, in the model of
Definition 15.2). There are a threshold `pT > 0` and a constant `K` with the following property.
Take any bath `H`, any word `gl` of `k` Clifford gates and `T`, `T†` on the register `|0…0⟩` of
`m` qubits, any coupling strength `η < pT` and any `ε > 0`. Then there are a number `r` of
rounds of distillation and a level `n` of the scheduled tower of the word, with at most
`K T² log (2 + T / ε) ^ 29` locations, `T = k + 2 m`, such that for every continuous
self-adjoint Hamiltonian of the bath and every continuous self-adjoint coupling of each qubit to
the bath of norm at most `η`, there is a Hamiltonian model with feed-forward of the level with
its constructed schedule in which, from every normalized state of the bath, the distribution of
the outcomes is within statistical distance `ε` of the output distribution of the word.

Restrictions with respect to the book's statement:

* the size is quadratic in `T`, not linear up to the polylogarithmic factor as the book claims:
  the level `0` is scheduled with one location per time step;
* the others are those of `QHam.thm155WordDistance_rw`: exact words of Clifford gates and `T`,
  `T†` with perfect raw `|T⟩` states on the leaves of the factories; a qubit is coupled to the
  bath from its first location to its last; the controller is noiseless and instantaneous; the
  Hamiltonians are bounded and continuous; the initial state of the bath is pure (removed in
  `QHam.thm155WordDistance_mixed_overhead`). -/
theorem thm155WordDistance_overhead : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  sorry

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and an explicit size** (Gottesman, Theorem 15.5, p. 309):
`QHam.thm155WordDistance_overhead` with the outcome distribution from every mixed state of the
bath. The size `K T² log (2 + T / ε) ^ 29` is quadratic in `T`, which falls short of the book's
claim; the other restrictions are those of `QHam.thm155WordDistance_mixed`. -/
theorem thm155WordDistance_mixed_overhead : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_overhead.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and an
explicit size** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2, with
Section 15.1.1). There is a threshold `pT > 0`, and for every finite gate set `U` of unitary
gates, each on at least one qubit, a constant `K`, with the following property. Take any bath
`H`, any circuit `c` of `N` gates of the set on the register `|0…0⟩` of `m` qubits, any coupling
strength `η < pT` and any `ε > 0`. Then there are a Clifford + `T` word `gl`, a number `r` of
rounds of distillation and a level `n` of the scheduled tower of the word, with at most
`K T² log (2 + T / ε) ^ 37` locations, `T = N + 2 m`, that simulates the measurement
distribution of `c` within statistical distance `ε` in the Hamiltonian model with coupling
strength `η`.

Restrictions with respect to the book's statement: the size is quadratic in `T`, not linear up
to the polylogarithmic factor as the book claims; the others are those of
`QHam.thm155GateSetDistance`. -/
theorem thm155GateSetDistance_overhead : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, K₁, hK₁, h⟩ := thm155WordDistance_overhead.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hε hlen),
    hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath and an explicit size**: `QHam.thm155GateSetDistance_overhead` with the
outcome distribution from every mixed state of the bath. The size `K T² log (2 + T / ε) ^ 37`
is quadratic in `T`, which falls short of the book's claim; the other restrictions are those of
`QHam.thm155GateSetDistance_mixed`. -/
theorem thm155GateSetDistance_mixed_overhead : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_overhead.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, r, n, hsz, hS.mixed⟩

end GateSet

end QHam
