/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistanceThreshold
import FTQCSkel.FT.Hamiltonian.WaitGram
import FTQCSkel.FT.Hamiltonian.WaitModel

/-!
# Theorem 15.5 in the Hamiltonian model, with the schedule constructed

Theorem 15.5 for Clifford circuits in the Hamiltonian model of Definition 15.2, in the form the
book states it: there is a threshold on the strength of the coupling such that, below it, for
every `ε > 0` a fault-tolerant simulation of the circuit has an output distribution within
statistical distance `ε` of the ideal one, with overhead polylogarithmic in `T / ε`.

The simulation is the tower `QHam.towerW` of Steane simulations in which every waiting step is a
location. Its schedule, the system Hamiltonian performing it, and the attribution of the coupling
terms to the locations are constructed (`QHam.exists_hamModel_wfill`); the bath, its Hamiltonian
and the coupling of each qubit to the bath are arbitrary (`QHam.HamSimulates`). The threshold is
a bound on the norm of the coupling terms alone: `2 η < 1 / c`, `c = QHam.cohW`.

Restrictions relative to the book, stated in the docstrings:

* Clifford circuits (preparations and measurements in the `Z` and `X` bases, `CNOT`, Hadamard and
  phase gates), whose locations act on prepared qubits;
* the coupling term of a qubit acts from the time step of the first location of the qubit to
  that of its last location: a qubit not yet prepared or already measured is not coupled;
* the bath starts in a pure state; its Hamiltonian and the coupling are continuous in time and
  bounded, with no bound on the Hamiltonian of the bath; the cells of the record are noiseless.

## Main definitions

* `QHam.HamSimulates`: a scheduled circuit simulates a distribution within `ε` under every
  Hamiltonian model with coupling strength `η`.
* `QHam.towerH`: the tower over an arbitrary Clifford circuit, performed one location per step.

## Main statements

* `QHam.statDist_towerW_le_of_hamModel`: the bound at every level.
* `QHam.exists_level_statDist_towerW`, `QHam.exists_level_polylog_statDist_towerW`: Theorem 15.5
  for a scheduled circuit with its waiting steps.
* `QHam.exists_level_statDist_clifford_hamiltonian`: Theorem 15.5 for every Clifford circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Out] [DecidableEq Out]

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` simulates the distribution `P` within `ε` in the
Hamiltonian model with coupling strength `η`** (Definition 15.2 with one coupling term per
qubit). For every continuous self-adjoint Hamiltonian `HB` of the bath and every continuous
self-adjoint coupling `g q` of each qubit `q` to the bath with `‖g q s‖ ≤ η`, there is a
Hamiltonian model of `D` with the schedule `σ` and the bath `HB`, in which the coupling at every
time is the sum of the `g q` over the qubits on which a location acts during the time step, such
that from every normalized state of the bath the outcome distribution is within statistical
distance `ε` of `P`. -/
def HamSimulates (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) → Continuous HB →
    ∀ (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H), (∀ q s, IsSelfAdjoint (g q s)) →
      (∀ q s, g q s ∈ qloc D.L H {q}) → (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : HamModel D H (Fintype.card D.Q - 1), M.time = σ ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with Busy D.prog σ j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (readQ D) (M.evolution (initVec _ _ h₀))) P ≤ ε

-- SKEL unit=g15.wait_thm155 size=M route=statDist_le_of_cover, gramDecodes_towerW, W_mem_runSpan
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
tower with its waiting steps.** For a Hamiltonian model of the level-`L` circuit with coupling
terms of norm at most `η`, at most `m` of them at each location, and `m η ≤ 1 / c`,
`c = QHam.cohW`, the outcome distribution from a normalized bath state is within statistical
distance `ε (2 + 3 ε)` of the ideal one, `ε = (1 + p_L) ^ T - 1`,
`p_L = (c m η) ^ (2 ^ L) / c`. -/
theorem statDist_towerW_le_of_hamModel (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    (L : ℕ) {r : ℕ} (M : HamModel (towerW C τ L) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hth : m * η ≤ 1 / cohW) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerW C τ L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohW 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  sorry

-- SKEL unit=g15.wait_thm155 size=M route=levels ≥ 1 are filled: exists_hamModel_wfill with m = 2
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, the
threshold, with the schedule constructed.** Let `C` be a Clifford circuit whose locations act on
prepared qubits, with a schedule in which a location (a gate or a wait) acts on every alive
qubit at every step. If `2 η < 1 / c`, `c = QHam.cohW = 135880934400000`, then for every `ε > 0`,
from some level on, the simulation `QHam.towerW` of `C` with its schedule simulates the ideal
outcome distribution of `C` within statistical distance `ε`, for every bath and every coupling of
each qubit to the bath of norm at most `η` (`QHam.HamSimulates`).

Restricted relative to the book: the coupling of a qubit acts from its first to its last
location; the bath starts in a pure state. -/
theorem exists_level_statDist_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulates H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η ε := by
  sorry

-- SKEL unit=g15.wait_thm155 size=M route=L = ⌈log₂ x⌉₊ + 1; arithmetic of polylog_level_le for cohW
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, with its
overhead and the schedule constructed.** For `C` as in `QHam.exists_level_statDist_towerW` with
`T` locations, `0 < 2 η < 1 / c`, `c = QHam.cohW`, and `0 < δ ≤ 1`, there is a level `L` at
which the simulation of `C` simulates its ideal outcome distribution within statistical distance
`5 δ`, and the level-`L` circuit has at most `810000² x ^ (log₂ 810000) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (2 c η)))`: polylogarithmic in `T / δ`. -/
theorem exists_level_polylog_statDist_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulates H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  sorry

/-- **The tower over an arbitrary Clifford circuit**: the circuit is performed one location per
time step with its waiting steps as locations (`QHam.wfill` for `QHam.seqTime`), and simulated
by the tower `QHam.towerW`. -/
noncomputable def towerH (C : STower.Circuit Out) (L : ℕ) : STower.Circuit Out :=
  towerW (wfill C (seqTime C)) (wtime C.prog (seqTime C)) L

/-- The schedule of the level `L` of `QHam.towerH`. -/
noncomputable def timeH (C : STower.Circuit Out) (L : ℕ) : (towerH C L).L → ℕ :=
  timeW (wfill C (seqTime C)) (wtime C.prog (seqTime C)) L

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, for every Clifford circuit, with
the schedule constructed.** There is a threshold on the coupling strength, `2 η < 1 / c` with
`c = QHam.cohW = 135880934400000`: for every Clifford circuit `C` whose locations act on prepared
qubits and every `ε > 0`, from some level on, the simulation `QHam.towerH C L` with its schedule
has, for every bath, every Hamiltonian of the bath and every coupling of each qubit to the bath
of norm at most `η`, an outcome distribution within statistical distance `ε` of the ideal
outcome distribution of `C` (`QHam.HamSimulates`).

Restricted relative to the book: Clifford circuits; the coupling of a qubit acts from its first
to its last location; the bath starts in a pure state. -/
theorem exists_level_statDist_clifford_hamiltonian (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulates H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  have h := exists_level_statDist_towerW (H := H) (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hη hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

end QHam
