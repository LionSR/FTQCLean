/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MixedWordDistance
import FTQCLean.FT.Universal.GateSet

/-!
# Theorem 15.5 for circuits over a finite gate set, with the statistical distance

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), for an arbitrary
circuit of gates of a finite gate set instead of an exact word of Clifford and `T` gates. The
circuit is compiled into a Clifford + `T` word of polylogarithmic overhead whose measurement
distribution is within half of the allowed error (`HilbertMB.MemTower.FProg.exists_word_approx`,
Section 15.1.1 with Theorem 15.1), and the word is simulated within the other half
(`QHam.thm155WordDistance_rw`, `QHam.thm155WordDistance_mixed`).

## Main statements

* `QHam.FFSimulates.triangle`, `QHam.FFSimulatesMixed.triangle`: the target distribution of a
  simulation may be replaced by a close one.
* `QHam.thm155GateSetDistance`: Theorem 15.5 for circuits over a finite gate set, from a unit
  vector of the bath.
* `QHam.thm155GateSetDistance_mixed`: the same from every mixed state of the bath.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309); Section 15.1.1.
-/

open Matrix

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

section Triangle

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The target of a simulation may be replaced by a close distribution**: a level that
simulates `ideal` within statistical distance `ε` simulates every `ideal'` within
`ε + statDist ideal ideal'`, with the same models. -/
theorem FFSimulates.triangle {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal ideal' : Out → ℝ} {η ε ε' δ : ℝ}
    (h : FFSimulates H lv σt φ₀ ideal η ε) (h' : statDist ideal ideal' ≤ ε')
    (hδ : ε + ε' ≤ δ) : FFSimulates H lv σt φ₀ ideal' η δ := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun h₀ hh₀ => by
    linarith [h4 h₀ hh₀, statDist_triangle (outDistQ (fun p => A.C.readout
      (lv.dec (regRec lv.B.prog p.1))) (M.evolution (vec 0 φ₀ h₀))) ideal ideal']⟩

/-- **The target of a simulation from mixed states of the bath may be replaced by a close
distribution**. -/
theorem FFSimulatesMixed.triangle {A : FCircuit Out} {lv : ILevel A} {σt : lv.B.L → ℕ}
    {φ₀ : (lv.B.Q → F2) → ℂ} {ideal ideal' : Out → ℝ} {η ε ε' δ : ℝ}
    (h : FFSimulatesMixed H lv σt φ₀ ideal η ε) (h' : statDist ideal ideal' ≤ ε')
    (hδ : ε + ε' ≤ δ) : FFSimulatesMixed H lv σt φ₀ ideal' η δ := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨M, h1, h2, h3, h4⟩ := h HB hB hBm hBc g hgs hgm hgc hgη
  exact ⟨M, h1, h2, h3, fun ρ => by
    linarith [h4 ρ, statDist_triangle (ρ.law fun h => outDistQ (fun p => A.C.readout
      (lv.dec (regRec lv.B.prog p.1))) (M.evolution (vec 0 φ₀ h))) ideal ideal']⟩

end Triangle

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance**
(Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2, p. 308, with Section 15.1.1).
There is a threshold `pT > 0`, and for every finite gate set `U` of unitary gates, each on at
least one qubit, a constant `K`, with the following property. Take any bath `H`, any circuit `c`
of gates of the set on the register `|0…0⟩`, any coupling strength `η < pT` and any `ε > 0`.
Then there are a Clifford + `T` word `gl` of at most `K T log (2 + 2 T / ε) ^ 4` gates (`T` the
number of gates of `c`), a number `r` of rounds of distillation and a level `n` of the scheduled
tower of the word, of the size stated, such that for every continuous self-adjoint Hamiltonian
of the bath and every continuous self-adjoint coupling of each qubit to the bath of norm at
most `η`, there is a Hamiltonian model with feed-forward of the level with its constructed
schedule in which, from every normalized state of the bath, the outcome distribution is within
statistical distance `ε` of the measurement distribution of `c`. The gate set need not be
universal, and the threshold does not depend on it.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_rw` except
the exact Clifford + `T` words (perfect raw `|T⟩` states on the leaves of the factories, their
first locations coupled to the bath; coupling of a qubit from its first to its last location;
`r` and `n` not in closed form, with a size bound quadratic in the size of the compiled word
with its factories; noiseless instantaneous controller; bounded continuous Hamiltonians; pure
initial state of the bath, removed in `QHam.thm155GateSetDistance_mixed`). The circuit is over a
finite gate set, as in Section 15.1.1. -/
theorem thm155GateSetDistance : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155WordDistance_rw.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := FProg.exists_word_approx U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, hlen, r, n, hsz, hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and a
mixed initial state of the bath** (Gottesman, Theorem 15.5, p. 309, in the model of
Definition 15.2, p. 308, with Section 15.1.1): `QHam.thm155GateSetDistance` with the outcome
distribution from every mixed state of the bath; the model does not depend on the state.

Restrictions with respect to the book's statement: those of `QHam.thm155WordDistance_mixed`
except the exact Clifford + `T` words (perfect raw `|T⟩` states; coupling of a qubit from its
first to its last location; `r` and `n` not in closed form, with a size bound quadratic in the
size of the compiled word with its factories; noiseless instantaneous controller; bounded
continuous Hamiltonians). The circuit is over a finite gate set, as in Section 15.1.1. -/
theorem thm155GateSetDistance_mixed : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ FProg.polyBound K 4 c.length (ε / 2) ∧ ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, hlen, r, n, hsz, hS.mixed⟩

end GateSet

end QHam
