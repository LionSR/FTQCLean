/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCSkel.FT.Hamiltonian.RegularityChain

/-!
# Theorem 15.5 for words with a bath and a coupling with no regularity in time

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308) for words of Clifford
gates and `T`, with the statistical distance, for every Hamiltonian of the bath that is
integrable in time and every strongly measurable coupling of each qubit to the bath of norm at
most `η`: no continuity in time is assumed. The Hamiltonian model with feed-forward of the level
(its schedule, its system Hamiltonian, the locations of its coupling terms) is chosen before the
bath Hamiltonian and the coupling, and the evolution is the Dyson series
(`QHam.FFHamModel.Noise.evolution`). The bound is obtained from the models with a bath and a
coupling continuous during each time step, of which the evolution is a limit
(`QHam.FFHamModel.Noise.exists_tendsto_evolution`).

## Main definitions

* `QHam.FFHamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model
  with feed-forward; `QHam.FFHamModel.Noise.evolution`.
* `QHam.FFSimulatesReg`, `QHam.Thm155WordDistanceReg`: the statements.

## Main statements

* `QHam.FFHamModel.evolution_eq_dysonExp`, `QHam.FFHamModel.Noise.exists_tendsto_evolution`,
  `QHam.FFHamModel.Noise.evolution_mem_unitary`.
* `QHam.exists_ffHamModelW_noise`: the model of the scheduled tower, with every integrable bath
  Hamiltonian and measurable bounded coupling of the qubits.
* `QHam.thm155WordDistance_reg`: Theorem 15.5 for words.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Noise

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace FFHamModel

variable {A : FCircuit Out} {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

-- SKEL unit=g15.rg_univ size=S route=dysonExp_eq_tprod_timeOrderedExp with the stepwise fields
/-- **The evolution of a Hamiltonian model with feed-forward is the Dyson series** of
`H_S + H_B + H_SB` over the `steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps := by
  sorry

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model with feed-forward**
(Definition 15.2 with no regularity in time): the Hamiltonian of the bath and the coupling terms
of `M` are replaced by Bochner integrable ones, with the same locations of the coupling terms. -/
structure Noise (M : FFHamModel lv H r) where
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (M.steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (M.steps : ℝ))
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < M.steps, ∀ a l, M.cloc j a = some l →
    ∃ x ∈ lv.B.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < M.steps, ∀ a, M.cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace Noise

variable {M} (N : M.Noise)

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`: the
Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps

-- SKEL unit=g15.rg_univ size=S route=dysonExp_mem_unitary, HS_isSelfAdjoint
/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary (hg : IGood A lv) :
    N.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) := by
  sorry

-- SKEL unit=g15.rg_univ size=M route=M with HB, hSB replaced by stepAverage; norm_dysonExp_sub_le
/-- **The evolution with an integrable bath Hamiltonian and coupling is a limit of evolutions of
models with feed-forward** with the same schedule, the same terms of the system Hamiltonian, the
same locations of the coupling terms and the same bound `η` on the coupling terms. -/
theorem exists_tendsto_evolution {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → FFHamModel lv H r,
      (∀ n, (M' n).steps = M.steps ∧ (M' n).time = M.time ∧ (M' n).k = M.k ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Filter.Tendsto (fun n => (M' n).evolution) Filter.atTop (nhds N.evolution) := by
  sorry

/-- **A closed condition on the evolution that holds for all models with feed-forward with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : FFHamModel lv H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := N.exists_tendsto_evolution hη
  exact hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n =>
    h (M' n) (h1 n).1 (h1 n).2.1 (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

end Noise

end FFHamModel

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

open scoped Classical in
-- SKEL unit=g15.rg_univ size=L route=the record of exists_hamModel_wfill with explicit cloc
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states, with no
regularity in time of the bath and of the coupling.** There is a Hamiltonian model with
feed-forward of the level `n` with its constructed schedule, with at most two coupling terms at
every location, such that for every self-adjoint Hamiltonian `HB` of the bath, integrable over
the computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to
the bath of norm at most `η`, there are coupling terms on the locations of the model, of norm at
most `η`, whose sum at every time is the sum of the `g q` over the qubits that are alive during
the step. -/
theorem exists_ffHamModelW_noise (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) :
    ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (jlevelW M n).B.L H (∅ : Finset (jlevelW M n).B.Q)) →
        IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
        ∀ (g : (jlevelW M n).B.Q → ℝ →
            CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (jlevelW M n).B.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : Mh.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with Alive (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
  sorry

end Noise

section Simulates

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` in the Hamiltonian
model with coupling strength `η`, with no regularity in time** (Definition 15.2 with one coupling
term per qubit). There is a Hamiltonian model with feed-forward of the level with the schedule
`σt` such that, for every self-adjoint Hamiltonian `HB` of the bath, integrable over the
computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to the
bath with `‖g q s‖ ≤ η`, the coupling at every time being the sum of the `g q` over the qubits
alive during the time step: from the register state `φ₀` and every normalized state of the bath,
the distribution of the outcomes is within statistical distance `ε` of `ideal`. The system
Hamiltonian does not depend on the bath and on the coupling. -/
def FFSimulatesReg {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
              (N.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

end Simulates

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates with the statistical distance and no
regularity in time of the bath and of the coupling** (the statement). There is a threshold
`pT > 0` such that for every bath, every word `gl` on the register `|0…0⟩`, every coupling
strength `η < pT` and every `ε > 0`, some level of the scheduled tower of the word, of the size
stated, simulates the output distribution of the word within statistical distance `ε` in the
Hamiltonian model, for every integrable Hamiltonian of the bath and every measurable coupling of
norm at most `η`. -/
def Thm155WordDistanceReg : Prop :=
  ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε

-- SKEL unit=g15.rg_univ size=M route=proof of thm155WordDistance_rw; evolution_mem_of_isClosed
/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for words of Clifford and `T`
gates, with the statistical distance, with no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309). As `QHam.thm155WordDistance_rw`; the Hamiltonian of
the bath is any self-adjoint operator-valued function integrable over the computation and the
coupling of each qubit is strongly measurable of norm at most `η`. The restrictions of
`QHam.thm155WordDistance_rw` other than continuity in time remain; the Hamiltonian of the bath
is bounded at each time. -/
theorem thm155WordDistance_reg : Thm155WordDistanceReg.{u} := by
  sorry

end QHam
