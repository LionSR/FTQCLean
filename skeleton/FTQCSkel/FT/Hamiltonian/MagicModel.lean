/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# The Hamiltonian model on a circuit with classical feed-forward

A circuit with magic states applies Clifford corrections that depend on earlier measurement
outcomes. In the Hamiltonian model of Definition 15.2 the system Hamiltonian then depends on the
record: the term of a location is chosen by the decision of a noiseless controller, which reads
the cells of the record written in earlier time steps. This file states the model for a level
`lv : MTower.ILevel A` of a tower with feed-forward, on the state space of register, qubits and
bath, with a schedule given as data as in `QHam.HamModel`.

## Main definitions

* `QHam.FFHamModel lv H r`: a Hamiltonian model with feed-forward of the level `lv`, with bath
  `H` and `r + 1` coupling terms.
* `QHam.FFHamModel.slice`: the Hamiltonian model (`QHam.HamModel`) of the circuit of one logical
  record.
* `QHam.FFHamModel.HS`, `QHam.FFHamModel.evolution`, `QHam.FFHamModel.W`: the controlled system
  Hamiltonian, the evolution and the fault-path operators.

## Main statements

* `QHam.FFHamModel.sum_W`: the fault-path expansion (eq. (15.33)).
* `QHam.FFHamModel.isLocallyBounded_W`: the hypothesis of Lemma 15.6.
* `QHam.FFHamModel.evolution_mem_unitary`: the evolution is unitary.
* `QHam.exists_ffHamModel`: models exist, with one location per time step.

**Scope restriction (controller and schedule):** the controller is noiseless and instantaneous,
as the classical computer of Definition 15.2; a location is scheduled after every location of
smaller rank (`time_rank`), so that the outcomes read by its control are written in earlier time
steps. The other restrictions are those of `QHam.HamModel`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and Theorem 15.5 (p. 309); Section 13.2 for gates by
magic-state injection with corrections that depend on measurement outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model with feed-forward of a level of a tower** (Definition 15.2 for circuits
with classically controlled gates), with bath `H` and `r + 1` coupling terms. The term of the
system Hamiltonian of a location depends on the logical record; the model applies the term of
the record decoded from the register (`QHam.FFHamModel.HS`). -/
structure FFHamModel (lv : ILevel A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : lv.B.L → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ l, time l < steps
  /-- The schedule respects the order of the program. -/
  time_sorted : lv.B.prog.Pairwise fun x y => time x.1 ≤ time y.1
  /-- The locations of one time step act on disjoint qubits. -/
  disjoint : lv.B.prog.Pairwise fun x y =>
    time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)
  /-- A location is performed after the locations of smaller rank, whose outcomes its control
  may read. -/
  time_rank : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → time l < time l'
  /-- The term of the system Hamiltonian of every location on every logical record, a matrix on
  the cell of the location and the qubits, as a function of the time since the beginning of its
  step. -/
  k : (A.C.L → Bool) → lv.B.L → ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ κ l s, (k κ l s).IsHermitian
  /-- They are continuous during the step. -/
  k_continuousOn : ∀ κ l, ContinuousOn (k κ l) (Set.Icc 0 1)
  /-- The term of a location acts only on the qubits of the location (and its cell). -/
  k_local : ∀ κ, ∀ x ∈ lv.B.prog, ∀ s b b',
    IsLocalMat (opSupp x.2) (cellBlock (k κ x.1 s) b b')
  /-- **The system Hamiltonian performs the ideal circuit of every logical record**: on the
  states whose cell of the location is clear, the evolution of its term over the step is the
  ideal location of the circuit of the record, written coherently into the cell. -/
  k_ideal : ∀ κ, ∀ x ∈ lv.B.prog, ∀ Ψ : StateSp (Cfg lv.B.L lv.B.Q) H,
    (∀ p : Cfg lv.B.L lv.B.Q, p.1 x.1 = true → Ψ p = 0) →
      timeOrderedExp (fun s => (cellMat x.1 (k κ x.1 s) :
        CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) 1 Ψ =
          slotOp x.1 (idealK (lv.slice κ) x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ
  /-- **The control is causal**: the term of a location depends only on the outcomes of smaller
  rank than its owner. -/
  k_causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → k κ l = k κ' l
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)
  /-- It is continuous during each time step. -/
  HB_stepwise : IsStepwiseContinuous HB steps
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are continuous during each time step. -/
  hSB_stepwise : ∀ a, IsStepwiseContinuous (hSB a) steps
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option lv.B.L
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < steps, ∀ a l, cloc j a = some l →
    ∃ x ∈ lv.B.prog, x.1 = l ∧ time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **The model of one logical record**: the Hamiltonian model of the circuit of the record `κ`,
with the same schedule, bath and coupling. -/
def slice (κ : A.C.L → Bool) : HamModel (lv.slice κ) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  k := M.k κ
  k_isHermitian := M.k_isHermitian κ
  k_continuousOn := M.k_continuousOn κ
  k_local := M.k_local κ
  k_ideal := M.k_ideal κ
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  HB_mem := M.HB_mem
  HB_stepwise := M.HB_stepwise
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  hSB_stepwise := M.hSB_stepwise
  cloc := M.cloc
  cloc_some := M.cloc_some
  cloc_none := M.cloc_none

/-- **The system Hamiltonian with feed-forward**: at a time of the step `j`, the sum over the
locations of the step of their terms, each chosen by the decision of the controller read from
the register (`QFF.sel`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  ∑ l with M.time l = ⌊s⌋₊, selOp (sel lv l) fun κ => cellMat l (M.k κ l (Int.fract s))

/-- **The evolution of computer and bath**: the time-ordered product over the time steps of the
time-ordered exponentials of `H_S + H_B + H_SB`. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  tprod (fun j => timeOrderedExp
    (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) M.steps

/-- **The fault-path operators of the model** (eq. (15.34)): the coupling at the locations of
`Ω`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Ω : Finset lv.B.L) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  limitW M.HS M.HB M.hSB M.cloc M.steps (Ω.map Function.Embedding.some)

-- SKEL unit=g15.magic_model size=S route=each summand is block diagonal in the other cells
/-- The system Hamiltonian with feed-forward is self-adjoint: the decision at a location does
not read the cell of the location, so its controlled term is a direct sum, over the registers
of the other cells, of Hermitian terms. -/
theorem HS_isSelfAdjoint (hg : IGood A lv) (s : ℝ) : IsSelfAdjoint (M.HS s) := by
  sorry

-- SKEL unit=g15.magic_model size=S route=selOp is a finite sum of cell projections times X κ
/-- The system Hamiltonian with feed-forward is continuous during each time step. -/
theorem HS_stepwise : IsStepwiseContinuous M.HS M.steps := by
  sorry

-- SKEL unit=g15.magic_model size=S route=as QHam.HamModel.sum_W, from sum_limitW_of_stepwise
/-- **The fault-path expansion of the evolution** (eq. (15.33)): the fault-path operators sum to
the evolution of the model. -/
theorem sum_W : ∑ Ω, M.W Ω = M.evolution := by
  sorry

-- SKEL unit=g15.magic_model size=S route=as QHam.HamModel.isLocallyBounded_W
/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W (hg : IGood A lv) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η := by
  sorry

-- SKEL unit=g15.magic_model size=S route=as QHam.HamModel.evolution_mem_unitary
/-- **The evolution with feed-forward is unitary.** -/
theorem evolution_mem_unitary (hg : IGood A lv) :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) := by
  sorry

end FFHamModel

-- SKEL unit=g15.magic_model size=M route=generators of exists_ideal_generator at trunc lv l κ
/-- **Hamiltonian models with feed-forward exist** (non-vacuity of `QHam.FFHamModel`). For every
good level with a nonempty program, every bounded self-adjoint continuous Hamiltonian of the bath
and every family of couplings of the qubits to the bath of norm at most `η`, there is a model
with one location per time step, this bath Hamiltonian and two coupling terms of norm at most
`η`, at most two of them at each location. -/
theorem exists_ffHamModel {lv : ILevel A} (hg : IGood A lv) (hD : lv.B.prog ≠ [])
    (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) (hBc : Continuous HB)
    (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc lv.B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : FFHamModel lv H 1, M.steps = lv.B.prog.length ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      ∀ l, locCount M.cloc M.steps (some l) ≤ 2 := by
  sorry

end QHam
