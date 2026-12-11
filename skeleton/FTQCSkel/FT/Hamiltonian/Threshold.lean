/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordAKP
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.Support

/-!
# Theorem 15.5 in the Hamiltonian model, for the Clifford tower

Theorem 15.5 states a threshold for the Hamiltonian noise of Definition 15.2: if the coupling of
every qubit to the bath has norm at most `η` below a threshold, a fault-tolerant simulation of
polylogarithmic overhead produces an outcome distribution close to the ideal one, for any bath.
This file proves it for the Steane tower of Clifford circuits on prepared qubits
(`STower.towerS`) with a schedule given as data (`QHam.HamModel`), for the outcomes of ideal
probability zero: the fault-path operators of the model sum to the evolution
(`NonMarkovianLimit.sum_limitW_of_stepwise`), are locally bounded by `m η` per location, `m` the
number of coupling terms of a location (`NonMarkovianLimit.isLocallyBounded_limitW_of_stepwise`),
and have the support property (`QHam.HamModel.bornLaw_pos_of_W`), so
`QCohAKP.wrongProbQ_le_of_cover` applies.

## Main statements

* `QHam.HamModel.sum_W`, `QHam.HamModel.isLocallyBounded_W`: the fault-path expansion of the
  evolution and its bound.
* `QHam.HamModel.evolution_mem_unitary`: the evolution is unitary.
* `QHam.wrongProbQ_tower_le_of_hamModel`: the bound at every level.
* `QHam.exists_level_wrongProbQ_of_hamModel`: the threshold `m η < 1 / 10484640`.
* `QHam.exists_level_polylog_of_hamModel`: the threshold with polylogarithmic overhead.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

-- SKEL unit=g15.ham_thm155 size=M route=switchedEvolution (insert none Ξ) = switchedEvolution Ξ:
--   the generators of every step agree on [0, 1) since a term with cloc j a = none vanishes there
--   (cloc_none, timeOrderedExp_congr_Ico, tprod_congr). Then in limitW split the subsets of Ω by
--   membership of none (Finset.sum_powerset_insert on Ω = insert none (Ω.erase none)): the two
--   halves have opposite signs
/-- A fault path through the coupling terms without location vanishes. -/
theorem limitW_eq_zero_of_none_mem {Ω : Finset (Option D.L)} (h : none ∈ Ω) :
    limitW M.HS M.HB M.hSB M.cloc M.steps Ω = 0 := by
  sorry

-- SKEL unit=g15.ham_thm155 size=S route=sum_limitW_of_stepwise (one_le_steps, HS_stepwise,
--   HB_stepwise, hSB_stepwise) over Finset (Option D.L); the sets containing none contribute 0
--   (limitW_eq_zero_of_none_mem) and the others are the images Ω.map some
--   (Finset.sum_bij or sum over the image of the embedding Finset.mapEmbedding)
/-- **The fault-path expansion of the evolution** (eq. (15.33)): the fault-path operators sum to
the evolution of the model. -/
theorem sum_W : ∑ Ω, M.W Ω = M.evolution := by
  sorry

-- SKEL unit=g15.ham_thm155 size=S route=isLocallyBounded_limitW_of_stepwise (HS_isSelfAdjoint,
--   HB_isSelfAdjoint, hSB_isSelfAdjoint and the stepwise continuity) at the set S.map some; the
--   sum over the supersets of S.map some equals the sum over Φ ⊇ S of W Φ as in sum_W;
--   Finset.prod_map
/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η := by
  sorry

-- SKEL unit=g15.ham_thm155 size=S route=a time-ordered product of unitaries (induction with
--   tprod_succ); each step by timeOrderedExp_mem_unitary for the continuous representatives of
--   HS, HB and the coupling terms on the step (timeOrderedExp_congr_Ico), self-adjoint on [0, 1)
/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) := by
  sorry

end HamModel

variable [DecidableEq Out]

-- SKEL unit=g15.ham_thm155 size=S route=wrongProbQ_le_of_cover with q₀ = m η, W = M.W,
--   U = M.evolution: sum_W; isLocallyBounded_W weakened to the constant rate m η (each factor
--   locCount * η ≤ m * η, Finset.prod_le_prod); the support from bornLaw_pos_of_W. 0 ≤ η from
--   hη at a = 0, s = 0
/-- **The Hamiltonian model on the Clifford tower at every level.** For a Hamiltonian model of
the level-`L` simulation of `C` with coupling terms of norm at most `η`, at most `m` of them at
each location, and `m η` below the threshold, an impossible outcome has probability at most
`(((1 + p_L) ^ T - 1) ‖h₀‖) ^ 2`, `p_L = p_th (m η / p_th) ^ (2 ^ L)`. -/
theorem wrongProbQ_tower_le_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {r : ℕ} (M : HamModel (towerS C L) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H) :
    wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤
      (((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) * ‖h₀‖) ^ 2 := by
  sorry

-- SKEL unit=g15.ham_thm155 size=S route=as QCoh.exists_level_wrongProbQ_le and
--   QCoh.exists_level_wrongProbQ with q₀ = m η: NonMarkovianLevel.exists_level_tower_lt,
--   small_cohS, thresholdRate_cohS, then wrongProbQ_tower_le_of_hamModel
/-- **Theorem 15.5 in the Hamiltonian model, for the Clifford tower**: a coupling with
`m η < 1 / 10484640` is below threshold. For every `ε > 0`, from some level on, every Hamiltonian
model of the simulation of `C` with coupling terms of norm at most `η`, at most `m` at each
location, and any bath gives an impossible outcome with probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (r : ℕ) (M : HamModel (towerS C L) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
      wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  sorry

-- SKEL unit=g15.ham_thm155 size=M route=the proof of QCoh.exists_level_polylog with q = m η and
--   wrongProbQ_tower_le_of_hamModel in place of wrongProbQ_tower_le: the level is
--   ⌈logb 2 x⌉₊, the size bound is card_towerS_le; the estimate of towerRate at this level is
--   repeated from that proof
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, with its overhead, for the
Clifford tower** (Gottesman, Theorem 15.5, p. 309, with Definition 15.2, p. 308). Let the
coupling of system and bath be a sum of terms of norm at most `η`, each acting during a time step
on the qubits of one location of the step and the bath, at most `m` of them at each location,
with `0 < m η < 1 / 10484640`. For every accuracy `0 < δ ≤ 1` there is a level `L` such that for
every Hamiltonian model of the level-`L` simulation of `C`, with any bath and any Hamiltonian of
the bath, the final state gives an outcome that the ideal circuit never gives with probability at
most `(δ ‖h₀‖) ^ 2`, and the level-`L` circuit has at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`, `c = 10484640`: polylogarithmic in `T / δ`.
The evolution is unitary (`QHam.HamModel.evolution_mem_unitary`), so for a unit vector `h₀` of
the bath the bound is a probability.

**Scope restriction (relative to Theorem 15.5):**
* the fault-tolerant simulation is the Steane tower `STower.towerS` of a circuit of preparations,
  CNOT, Hadamard and phase gates and measurements; there are no magic states, so the circuits are
  not universal;
* the schedule is given as data (`QHam.HamModel`: a time step for every location, in the order of
  the program, locations of one step on disjoint qubits), and the coupling acts on a qubit only
  during the steps in which a location acts on it: a waiting qubit is coupled to the bath only
  where the circuit has a wait location. Theorem 15.5 lets every qubit couple at all times; this
  needs a tower whose idle steps are wait locations;
* the conclusion bounds the probability of the outcomes of ideal probability zero, not the
  statistical distance to the ideal distribution;
* the bath is any complete inner product space with a pure initial state `h₀`, the Hamiltonian of
  the bath and the coupling terms are bounded, self-adjoint and continuous in time during each
  time step, with no bound on the Hamiltonian of the bath; the cells of the record are noiseless,
  as in Definition 15.2;
* the threshold is `η < 1 / (10484640 m)`, explicit and not optimized; a coupling term on one
  qubit at each of the at most two qubits of a location gives `m = 2`. -/
theorem exists_level_polylog_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbQ C (towerS C L) (M.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  sorry

end QHam
