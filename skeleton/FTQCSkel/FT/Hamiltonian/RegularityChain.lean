/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCSkel.FT.Hamiltonian.RegularityLemma156

/-!
# Theorem 15.5 for a bath and a coupling with no regularity in time: the Clifford tower

`QHam.HamModel` asks the Hamiltonian of the bath and the coupling terms to be continuous during
each time step. Definition 15.2 assumes nothing on the time dependence. This file replaces the
bath Hamiltonian and the coupling of a model by integrable ones (`QHam.HamModel.Noise`: strongly
measurable, the bath Hamiltonian of integrable norm, the coupling terms bounded), with the
evolution of the Dyson series (`QHam.HamModel.Noise.evolution`), and proves that this evolution
is a limit of evolutions of models with the same schedule, the same system Hamiltonian, the same
locations of the coupling terms and the same bound on the coupling
(`QHam.HamModel.Noise.exists_tendsto_evolution`). Every bound on the final state that holds for
all such models and is closed under limits therefore holds for integrable baths and couplings
(`QHam.HamModel.Noise.evolution_mem_of_isClosed`); Theorem 15.5 for the Clifford tower is the
instance `QHam.exists_level_polylog_of_hamModel_noise`.

**Scope restriction (system Hamiltonian):** the terms of the system Hamiltonian stay continuous
during each time step (`QHam.HamModel.k_continuousOn`); the proof of the support of the
fault-path operators (`QHam.HamModel.exists_stepEvol_eq`) is written for such terms.

## Main definitions

* `QHam.HamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model.
* `QHam.HamModel.Noise.evolution`, `QHam.HamModel.Noise.W`: its evolution and fault-path
  operators.

## Main statements

* `QHam.HamModel.evolution_eq_dysonExp`: the evolution of a model is the Dyson series.
* `QHam.HamModel.Noise.sum_W`, `QHam.HamModel.Noise.isLocallyBounded_W`: Lemma 15.6.
* `QHam.HamModel.Noise.exists_tendsto_evolution`, `QHam.HamModel.Noise.evolution_mem_unitary`.
* `QHam.exists_level_polylog_of_hamModel_noise`: Theorem 15.5 for the Clifford tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

-- SKEL unit=g15.rg_chain size=M route=dysonExp_eq_tprod_timeOrderedExp with the stepwise fields
/-- **The evolution of a Hamiltonian model is the Dyson series** of `H_S + H_B + H_SB` over the
`steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps := by
  sorry

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model** (Definition 15.2
with no regularity in time): the Hamiltonian of the bath and the coupling terms of `M` are
replaced by Bochner integrable ones, with the same locations of the coupling terms. -/
structure Noise (M : HamModel D H r) where
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (M.steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (M.steps : ℝ))
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < M.steps, ∀ a l, M.cloc j a = some l →
    ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc D.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < M.steps, ∀ a, M.cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace Noise

variable {M} (N : M.Noise)

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`: the
Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H :=
  dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps

/-- **The fault-path operators** of Lemma 15.6 with the bath Hamiltonian and the coupling `N`. -/
noncomputable def W (Ω : Finset D.L) : CoherentTower.Op (Cfg D.L D.Q) H :=
  regW M.HS N.HB N.hSB M.cloc M.steps (Ω.map Function.Embedding.some)

-- SKEL unit=g15.rg_chain size=S route=sum_regW; regW vanishes on sets containing none, cloc_none
/-- **Eq. (15.39)**: the fault-path operators sum to the evolution. -/
theorem sum_W : ∑ Ω, N.W Ω = N.evolution := by
  sorry

-- SKEL unit=g15.rg_chain size=S route=isLocallyBounded_regW; sets containing none contribute 0
/-- **Eq. (15.42)**: the fault-path operators are locally bounded with the rate `m_L η`. -/
theorem isLocallyBounded_W {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    IsLocallyBounded N.W fun l => locCount M.cloc M.steps (some l) * η := by
  sorry

-- SKEL unit=g15.rg_chain size=S route=dysonExp_mem_unitary
/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    N.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) := by
  sorry

-- SKEL unit=g15.rg_chain size=M route=M with HB, hSB replaced by stepAverage; norm_dysonExp_sub_le
/-- **The evolution with an integrable bath Hamiltonian and coupling is a limit of evolutions of
Hamiltonian models** with the same schedule, the same terms of the system Hamiltonian, the same
locations of the coupling terms and the same bound `η` on the coupling terms. -/
theorem exists_tendsto_evolution {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → HamModel D H r,
      (∀ n, (M' n).steps = M.steps ∧ (M' n).time = M.time ∧ (M' n).k = M.k ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Filter.Tendsto (fun n => (M' n).evolution) Filter.atTop (nhds N.evolution) := by
  sorry

/-- **A closed condition on the evolution that holds for all Hamiltonian models with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel D H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := N.exists_tendsto_evolution hη
  exact hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n =>
    h (M' n) (h1 n).1 (h1 n).2.1 (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

end Noise

-- SKEL unit=g15.rg_chain size=S route=the fields of M; stepwise continuity gives integrability
/-- The bath Hamiltonian and the coupling of a Hamiltonian model are integrable: a model is its
own noise, with the same evolution. -/
theorem exists_noise_eq : ∃ N : M.Noise, N.HB = M.HB ∧ N.hSB = M.hSB ∧
    N.evolution = M.evolution := by
  sorry

end HamModel

variable [DecidableEq Out]

-- SKEL unit=g15.rg_chain size=M route=evolution_mem_of_isClosed, exists_level_polylog_of_hamModel
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 with no regularity in time of the
bath and of the coupling, for the Clifford tower** (Gottesman, Theorem 15.5, p. 309, with
Definition 15.2, p. 308). As `QHam.exists_level_polylog_of_hamModel`, for every integrable
Hamiltonian of the bath and every integrable coupling of norm at most `η` on the schedule of a
Hamiltonian model of the level-`L` simulation: the final state gives an outcome that the ideal
circuit never gives with probability at most `(δ ‖h₀‖) ^ 2`.

**Scope restriction (relative to Theorem 15.5):** those of
`QHam.exists_level_polylog_of_hamModel`, except that the Hamiltonian of the bath and the
coupling terms are strongly measurable and integrable in time instead of continuous during
each time step; the terms of the system Hamiltonian are continuous during each time step. -/
theorem exists_level_polylog_of_hamModel_noise (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r) (N : M.Noise),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  sorry

end QHam
