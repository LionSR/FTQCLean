/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Support
import FTQCLean.FT.Tower.CoherentInputGram

/-!
# The support of the fault paths of the Hamiltonian model from an input vector

`QHam.HamModel.bornLaw_pos_of_W` is the support form of Lemma 14.5 for the Hamiltonian model of
a circuit started on `|0…0⟩`. A tower with magic states starts on a register of magic states, so
this file states the same for an arbitrary vector `φ₀` of the qubits: the fault-path operator of
`Ω` maps `|0⟩ ⊗ φ₀ ⊗ h₀` into the span of the branch vectors, from the input `φ₀`, of the circuit
with Pauli faults confined to `Ω` (`QIn.gensI`).

## Main statements

* `QHam.HamModel.stepEvol_mem_spanI`, `QHam.HamModel.W_mem_spanI`: the spans.
* `QHam.HamModel.recDistI_pos_of_W`: a nonzero component of a fault path at a register gives the
  record of this register positive probability in the circuit with some Pauli fault pattern
  confined to `Ω`, on the input state `|φ₀⟩⟨φ₀|`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, Lemma 15.6 with eqs. (15.33)-(15.34) (p. 309), and Lemma 14.5.
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

-- SKEL unit=g15.magic_support size=M route=as stepEvol_mem_span with ideal_stepI and fault_stepI
/-- **One time step, from an input vector**: the evolution of the step `j` with the coupling
switched off outside `Ξ` maps the span of the branch vectors from `φ₀` of the locations before
`j` into that of the locations before `j + 1`. -/
theorem stepEvol_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ξ : Finset (Option D.L)) {j : ℕ}
    (hj : j < M.steps) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ Submodule.span ℂ
      (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone (M.before j))) :
    M.stepEvol Ξ j Ψ ∈ Submodule.span ℂ
      (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone (M.before (j + 1))) := by
  sorry

-- SKEL unit=g15.magic_support size=S route=induction on the steps, as switchedEvolution_mem_span
/-- **The evolution with the coupling switched off outside `Ξ`** sends `|0⟩ ⊗ φ₀ ⊗ h₀` into the
span of the branch vectors from `φ₀` of the circuit with Pauli faults in `Ξ`. -/
theorem switchedEvolution_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (vec 0 φ₀ h₀) ∈
      Submodule.span ℂ (gensI D.basis D.had D.ph D.dg φ₀ Ξ.eraseNone D.prog) := by
  sorry

-- SKEL unit=g15.magic_support size=S route=as W_mem_span, gensI is monotone in the fault set
/-- The fault-path operator of `Ω` sends `|0⟩ ⊗ φ₀ ⊗ h₀` into the span of the branch vectors from
`φ₀` with Pauli faults in `Ω`. -/
theorem W_mem_spanI (φ₀ : (D.Q → F2) → ℂ) (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (vec 0 φ₀ h₀) ∈ Submodule.span ℂ (gensI D.basis D.had D.ph D.dg φ₀ Ω D.prog) := by
  sorry

-- SKEL unit=g15.magic_support size=S route=exists_branch_of_mem_spanI and recDistI_pure
/-- **Lemma 14.5 in Hilbert space for the Hamiltonian model from an input vector, the support
form.** If the fault-path operator of `Ω` maps `|0⟩ ⊗ φ₀ ⊗ h₀` to a vector with a nonzero
component at the register `p.1`, then the circuit on the input `|φ₀⟩⟨φ₀|` with some Pauli fault
pattern confined to `Ω` gives the record read from `p.1` positive probability. -/
theorem recDistI_pos_of_W (φ₀ : (D.Q → F2) → ℂ) (Ω : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q)
    (hp : M.W Ω (vec 0 φ₀ h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Ω → F l = 0) ∧
      0 < recDistI D (vecMulVec φ₀ (star φ₀)) F (regRec D.prog p.1) := by
  sorry

end HamModel

end QHam
