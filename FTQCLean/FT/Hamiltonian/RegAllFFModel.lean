/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityUniv
import FTQCLean.FT.Hamiltonian.RegAllModel

/-!
# The Hamiltonian model with feed-forward and no regularity in time

The model of Definition 15.2 (p. 308) for a level of a tower with classically controlled gates
(`QHam.FFHamModel`), with the weakest hypothesis under which the evolution of bounded terms is
defined: the terms of the system Hamiltonian of every logical record have integrable entries
during their step, the Hamiltonian of the bath and the coupling terms are Bochner integrable
over the computation, and the evolution is the Dyson series.

## Main definitions

* `QHam.FFHamModelReg lv H r`, `QHam.FFHamModelReg.HS`, `QHam.FFHamModelReg.evolution`.
* `QHam.FFHamModel.toReg`, `QHam.FFHamModel.Noise.toReg`: the models continuous during each
  step, and those with an integrable bath Hamiltonian and coupling, as models with integrable
  terms.

## Main statements

* `QHam.FFHamModelReg.evolution_mem_unitary`: the evolution is unitary.
* `QHam.FFHamModelReg.evolution_mem_of_isClosed`: a closed condition on the evolution that
  holds for all models continuous during each step holds for all models with integrable terms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model with feed-forward of a level of a tower, with no regularity in time**
(Definition 15.2 for circuits with classically controlled gates), with bath `H` and `r + 1`
coupling terms: a model `HamNoise.HamModel` on the data of the level with integrable terms. As
`QHam.FFHamModel`, with the terms of the system Hamiltonian integrable during their time step and
the Hamiltonian of the bath and the coupling terms integrable over the computation, instead of
continuous during each step. -/
abbrev FFHamModelReg (lv : ILevel A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) : Type _ :=
  {M : HamNoise.HamModel (HamNoise.levelData lv) H r // M.IsRegular}

namespace FFHamModelReg

variable {lv : ILevel A} {r : ℕ} (M : FFHamModelReg lv H r)

/-- The number of time steps. -/
abbrev steps : ℕ := M.val.steps

/-- The time step of every location. -/
abbrev time : lv.B.L → ℕ := M.val.time

/-- The term of the system Hamiltonian of every location on every logical record, a matrix on
the cell of the location and the qubits, as a function of the time since the beginning of its
step. -/
abbrev k (κ : A.C.L → Bool) (l : lv.B.L) :
    ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ :=
  M.val.k l fun i => κ i.val

/-- The Hamiltonian of the bath, as an operator on register, qubits and bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.cfgHB

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.hSB

/-- The location to which a coupling term belongs during a time step, if any. -/
abbrev cloc : ℕ → Fin (r + 1) → Option lv.B.L := M.val.cloc

/-- **The system Hamiltonian with feed-forward** (`HamNoise.HamModel.HS`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.HS s

/-- The system Hamiltonian with feed-forward at a time of the step `j` is the sum over the
locations of the step of their terms, each chosen by the decision of the controller read from
the register (`QFF.sel`). -/
theorem HS_eq (hg : IGood A lv) (s : ℝ) : M.HS s =
    ∑ l with M.time l = ⌊s⌋₊, selOp (sel lv l) fun κ => cellMat l (M.k κ l (Int.fract s)) :=
  (M.val.HS_eq_sum_selOp s).trans (sum_congr rfl fun l _ => by rw [HamNoise.selClear_eq hg l])

/-- **The evolution of computer and bath** (`HamNoise.HamModel.evolution`): the Dyson series of
`H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.evolution

/-- The evolution is the Dyson series of `H_S + H_B + H_SB`. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps :=
  rfl

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :=
  M.property.evolution_mem_unitary

/-- **A closed condition on the evolution that holds for all Hamiltonian models with
feed-forward continuous during each time step, with the schedule and the locations of the
coupling terms of `M` and coupling terms of norm at most `η`, holds for `M`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : FFHamModel lv H r, M'.steps = M.steps → M'.time = M.time → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S :=
  M.property.evolution_mem_of_isClosed hη hS fun M' hM' => h ⟨M', hM'⟩

end FFHamModelReg

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **A model with feed-forward continuous during each step, with an integrable bath
Hamiltonian and coupling, is a model with integrable terms.** -/
def Noise.toReg {M : FFHamModel lv H r} (N : M.Noise) : FFHamModelReg lv H r :=
  ⟨N.val, N.property.1⟩

/-- The model with integrable terms of an integrable bath Hamiltonian and coupling has the same
evolution. -/
theorem Noise.evolution_toReg {M : FFHamModel lv H r} (N : M.Noise) :
    N.toReg.evolution = N.evolution :=
  rfl

/-- **A Hamiltonian model with feed-forward continuous during each time step is a model with
integrable terms.** -/
def toReg : FFHamModelReg lv H r :=
  ⟨M.val, M.property.isRegular⟩

/-- The model with integrable terms of a model continuous during each step has the same
evolution. -/
theorem evolution_toReg : M.toReg.evolution = M.evolution :=
  rfl

end FFHamModel

end QHam
