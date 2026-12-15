/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.PreThreshold

/-!
# Theorem 15.5 on the Clifford tower with the schedule in the model, qubits coupled early

The forms of Theorem 15.5 of `FTQCLean.FT.Hamiltonian.DistanceThreshold`, in which the
Hamiltonian model of the level-`L` circuit of the Clifford tower `QHam.towerS` is a hypothesis,
with a weaker restriction on the coupling: the model is a model of the circuit with its prewaits
`QHam.pfill (towerS C L) σ ∅` for any schedule `σ` of the level, so a coupling term may act on a
qubit at every step before its first location. The count of coupling terms per location is
required at the locations of the tower only.

**Remaining restrictions.** A coupling term still belongs to a location acting on its qubits
during its step: a qubit is not coupled after its last location (the bath could read a measured
outcome, see the module docstring of `FTQCSkel.FT.Hamiltonian.PreThreshold`), nor at the steps
between two of its locations at which no location acts on it (the circuits of `QHam.towerS` have
no waiting steps; `FTQCSkel.FT.Hamiltonian.PreThreshold` has the tower in which they are
locations).

## Main statements

* `QHam.statDist_tower_le_of_hamModel_pre`: the bound at every level.
* `QHam.exists_level_statDist_of_hamModel_pre`,
  `QHam.exists_level_polylog_statDist_of_hamModel_pre`: the threshold and the overhead.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Out] [DecidableEq Out]

-- SKEL unit=g15.ap_clifford size=M route=copy statDist_tower_le_of_hamModel; gram_pfill, preW
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
Clifford tower, the qubits coupled before their first location.** For a schedule `σ` of the
level-`L` simulation of `C` and a Hamiltonian model of the level with its prewaits, with coupling
terms of norm at most `η`, at most `m` of them at each location of the level (any number at the
prewaits), and `m η` below the threshold, the outcome distribution from a normalized bath state
is within statistical distance `ε (2 + 3 ε)` of the ideal one, `ε = (1 + p_L) ^ T - 1`. -/
theorem statDist_tower_le_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) (σ : (towerS C L).L → ℕ)
    (hσ : IsSched (towerS C L).prog σ) {r : ℕ} (M : HamModel (pfill (towerS C L) σ ∅) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
        (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  sorry

-- SKEL unit=g15.ap_clifford size=S route=copy exists_level_statDist_of_hamModel
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, the threshold, with the
schedule as part of the model, the qubits coupled before their first location**: a coupling
with `m η < 1 / 10484640` is below threshold. For every `ε > 0`, from some level on, for every
schedule of the level, every Hamiltonian model of the level with its prewaits with coupling terms
of norm at most `η`, at most `m` at each location of the level, any bath and any normalized bath
state gives an outcome distribution within statistical distance `ε` of the ideal one.

Restricted relative to the book: a qubit is coupled only at the steps of its locations and
before its first one; the bath starts in a pure state. -/
theorem exists_level_statDist_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ σ : (towerS C L).L → ℕ, IsSched (towerS C L).prog σ →
      ∀ (r : ℕ) (M : HamModel (pfill (towerS C L) σ ∅) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
        (C.bornLaw 0) ≤ ε := by
  sorry

-- SKEL unit=g15.ap_clifford size=S route=copy exists_level_polylog_statDist_of_hamModel
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, with its overhead and the
schedule as part of the model, the qubits coupled before their first location.** For a Clifford
circuit `C` of `T` locations acting on prepared qubits, `0 < m η < 1 / 10484640` and
`0 < δ ≤ 1`, there is a level `L` such that, for every schedule of the level, every Hamiltonian
model of the level with its prewaits with coupling terms of norm at most `η`, at most `m` at each
location of the level, gives from a normalized bath state an outcome distribution within
statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`,
`c = 10484640`; the prewaits are not counted.

Restricted relative to the book: a qubit is coupled only at the steps of its locations and
before its first one; the bath starts in a pure state. -/
theorem exists_level_polylog_statDist_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ σ : (towerS C L).L → ℕ, IsSched (towerS C L).prog σ →
        ∀ (r : ℕ) (M : HamModel (pfill (towerS C L) σ ∅) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  sorry

end QHam
