/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityChain

/-!
# The Hamiltonian model with no regularity in time

Definition 15.2 (p. 308) lets every term of the Hamiltonian `H = H_S + H_B + H_SB` vary in time
and states no regularity. `QHam.HamModel` asks every term to be continuous during each time step.
This file states the model with the weakest hypothesis under which the evolution of bounded
terms is defined (`HamNoise.HamModel.IsRegular`): the terms of the system Hamiltonian have
integrable entries during their step, the Hamiltonian of the bath and the coupling terms are
Bochner integrable over the computation, and the evolution is the Dyson series
(`NonMarkovianModel.dysonExp`).

## Main definitions

* `QHam.HamModelReg D H r`: a Hamiltonian model of the circuit `D` with integrable terms.
* `QHam.HamModelReg.HS`, `QHam.HamModelReg.evolution`.
* `QHam.HamModel.toReg`, `QHam.HamModel.Noise.toReg`: a model continuous during each step, and
  such a model with an integrable bath Hamiltonian and coupling, are models with integrable
  terms, with the same evolution.

## Main statements

* `QHam.HamModelReg.evolution_mem_unitary`: the evolution is unitary.
* `QHam.HamModelReg.evolution_mem_of_isClosed`: a closed condition on the evolution that holds
  for all models continuous during each step holds for all models with integrable terms.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model of a circuit with a schedule, with no regularity in time**
(Definition 15.2), with bath `H` and `r + 1` coupling terms: a model `HamNoise.HamModel` on the data
of the circuit with integrable terms. As `QHam.HamModel`, with the terms of the system Hamiltonian
integrable during their time step and the Hamiltonian of the bath and the coupling terms integrable
over the computation, instead of continuous during each step. -/
abbrev HamModelReg (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) : Type _ :=
  {M : HamNoise.HamModel (HamNoise.cliffordData D) H r // M.IsRegular}

namespace HamModelReg

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModelReg D H r)

/-- The number of time steps. -/
abbrev steps : ℕ := M.val.steps

/-- The time step of every location. -/
abbrev time : D.L → ℕ := M.val.time

/-- The term of the system Hamiltonian of every location, a matrix on the cell of the location
and the qubits, as a function of the time since the beginning of its step. -/
abbrev k (l : D.L) : ℝ → Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ := M.val.k l ()

/-- The Hamiltonian of the bath, as an operator on register, qubits and bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H := M.val.cfgHB

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H := M.val.hSB

/-- The location to which a coupling term belongs during a time step, if any. -/
abbrev cloc : ℕ → Fin (r + 1) → Option D.L := M.val.cloc

/-- **The system Hamiltonian** (`HamNoise.HamModel.HS`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg D.L D.Q) H := M.val.HS s

/-- The system Hamiltonian at a time of the step `j` is the sum of the terms of the locations of
the step. -/
theorem HS_eq (s : ℝ) :
    M.HS s = ∑ l with M.time l = ⌊s⌋₊, cellMat l (M.k l (Int.fract s)) :=
  sum_congr rfl fun l _ =>
    (HamNoise.cellMat_eq_matB (g := fun _ => ()) (fun _ _ => rfl) (M.k l (Int.fract s))).symm

/-- **The evolution of computer and bath** (`HamNoise.HamModel.evolution`): the Dyson series of
`H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H := M.val.evolution

/-- The evolution is the Dyson series of `H_S + H_B + H_SB`. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps :=
  rfl

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) :=
  M.property.evolution_mem_unitary

/-- **A closed condition on the evolution that holds for all Hamiltonian models continuous
during each time step, with the schedule and the locations of the coupling terms of `M` and
coupling terms of norm at most `η`, holds for `M`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel D H r, M'.steps = M.steps → M'.time = M.time → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S :=
  M.property.evolution_mem_of_isClosed hη hS fun M' hM' => h ⟨M', hM'⟩

end HamModelReg

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **A model continuous during each step with an integrable bath Hamiltonian and coupling is a
model with integrable terms.** -/
def Noise.toReg {M : HamModel D H r} (N : M.Noise) : HamModelReg D H r :=
  ⟨N.val, N.property.1⟩

/-- The model with integrable terms of an integrable bath Hamiltonian and coupling has the same
evolution. -/
theorem Noise.evolution_toReg {M : HamModel D H r} (N : M.Noise) :
    N.toReg.evolution = N.evolution :=
  rfl

/-- **A Hamiltonian model continuous during each time step is a model with integrable terms.** -/
def toReg : HamModelReg D H r :=
  ⟨M.val, M.property.isRegular⟩

/-- The model with integrable terms of a model continuous during each step has the same
evolution. -/
theorem evolution_toReg : M.toReg.evolution = M.evolution :=
  rfl

end HamModel

end QHam
