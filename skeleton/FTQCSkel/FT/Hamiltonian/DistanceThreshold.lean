/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Tower.CoherentCliffordPolylog
import FTQCSkel.FT.Hamiltonian.DistanceSupport

/-!
# Theorem 15.5 in the Hamiltonian model as a statistical distance

Theorem 15.5 bounds the statistical distance between the output distribution of the simulation
under the noisy evolution and the output distribution of the ideal circuit. This file proves this
form for the Hamiltonian model of Definition 15.2 on the Clifford tower, the schedule of the
level-`L` circuit being part of the model (`QHam.HamModel`):

* a statement for any expansion of an evolution in fault-path operators
  (`QHam.statDist_le_of_cover`): if the Gram form of any two fault runs on good fault paths is
  proportional to a probability distribution `P`, the fault-path operators send the initial state
  to combinations of fault runs, the final state is normalized and the bad part has norm at most
  `ε`, then the output distribution is within `ε (2 + 3 ε)` of `P`;
* the evolution of the model is unitary, so the final state is normalized
  (`QHam.HamModel.norm_evolution`); the two hypotheses of the coherent-noise theorem of the
  library, isometric noise and bath operators independent of the outcomes, are not needed;
* the bound, the threshold and the overhead on the Clifford tower.

## Main statements

* `QHam.statDist_le_of_cover`
* `QHam.statDist_tower_le_of_hamModel`, `QHam.exists_level_statDist_of_hamModel`,
  `QHam.exists_level_polylog_statDist_of_hamModel`

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- SKEL unit=g15.ham_distance size=M route=factor_of_gram on the good part, then the factor bound
/-- **The statistical distance from a fault-path expansion.** Let `W` be operators indexed by the
fault paths of a circuit `D`, `P` a probability distribution on the outcomes and `good` a set of
fault paths such that the Gram form of any two fault runs on good fault paths is proportional to
`P`. If every `W Φ` sends `ψ₀` to a combination of fault runs on `Φ` tensored with bath vectors,
the vector `(∑ Φ, W Φ) ψ₀` is normalized and the bad part has norm at most `ε`, then the outcome
distribution of `(∑ Φ, W Φ) ψ₀` is within statistical distance `ε (2 + 3 ε)` of `P`. -/
theorem statDist_le_of_cover [Fintype Out] [DecidableEq Out] (D : STower.Circuit Out)
    {P : Out → ℝ} (hP : IsProbDist P) (good : Finset D.L → Prop) [DecidablePred good]
    (hG : ∀ Φ Φ', good Φ → good Φ' → ∀ M ∈ Frames D Φ, ∀ M' ∈ Frames D Φ', ∃ c : ℂ, ∀ o,
      gramQ (readQ D) (runC D.prog M) (runC D.prog M') o = c * P o)
    (W : Finset D.L → CoherentTower.Op (Cfg D.L D.Q) H) (ψ₀ : StateSp (Cfg D.L D.Q) H)
    (hspan : ∀ Φ, W Φ ψ₀ ∈ runSpan D Φ D.prog) (hn : ‖(∑ Φ, W Φ) ψ₀‖ = 1) {ε : ℝ}
    (hB : ‖(∑ Φ with ¬ good Φ, W Φ) ψ₀‖ ≤ ε) :
    statDist (outDistQ (readQ D) ((∑ Φ, W Φ) ψ₀)) P ≤ ε * (2 + 3 * ε) := by
  sorry

variable [CompleteSpace H]

-- SKEL unit=g15.ham_distance size=S route=evolution_mem_unitary; a unitary operator is an isometry
/-- **The evolution of the Hamiltonian model preserves the norm.** -/
theorem HamModel.norm_evolution {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Ψ : StateSp (Cfg D.L D.Q) H) : ‖M.evolution Ψ‖ = ‖Ψ‖ := by
  sorry

variable [Fintype Out] [DecidableEq Out]

-- SKEL unit=g15.ham_distance size=M route=statDist_le_of_cover, GramDecodes, norm_sum_cbadS_ne_le
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
Clifford tower.** For a Hamiltonian model of the level-`L` simulation of `C` with coupling terms
of norm at most `η`, at most `m` of them at each location, and `m η` below the threshold, the
outcome distribution from a normalized bath state is within statistical distance `ε (2 + 3 ε)`
of the ideal one, `ε = (1 + p_L) ^ T - 1`, `p_L = p_th (m η / p_th) ^ (2 ^ L)`. -/
theorem statDist_tower_le_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {r : ℕ} (M : HamModel (towerS C L) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  sorry

-- SKEL unit=g15.ham_distance size=S route=exists_level_tower_lt with δ = min 1 (ε / 5)
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, the threshold, with the
schedule as part of the model**: a coupling with `m η < 1 / 10484640` is below threshold. For
every `ε > 0`, from some level on, every Hamiltonian model of the simulation of `C` with coupling
terms of norm at most `η`, at most `m` at each location, any bath and any normalized bath state
gives an outcome distribution within statistical distance `ε` of the ideal one. -/
theorem exists_level_statDist_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (r : ℕ) (M : HamModel (towerS C L) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
        ε := by
  sorry

-- SKEL unit=g15.ham_distance size=S route=polylog_level_le and card_towerS_le, as in pass 1
/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, with its overhead and the
schedule as part of the model.** For a Clifford circuit `C` of `T` locations acting on prepared
qubits, `0 < m η < 1 / 10484640` and `0 < δ ≤ 1`, there is a level `L` such that every
Hamiltonian model of the level-`L` simulation with coupling terms of norm at most `η`, at most
`m` at each location, gives from a normalized bath state an outcome distribution within
statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  sorry

end QHam
