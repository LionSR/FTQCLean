/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Support
import FTQCLean.FT.Tower.CoherentCliffordFrames

/-!
# The fault paths of the Hamiltonian model are fault runs

For the statistical distance of Theorem 15.5 the support of a fault path is needed in a stronger
form than the branch vectors of Pauli faults: the fault-path operator of `Ω` sends the initial
state to a combination of fault runs on `Ω` tensored with bath vectors (`QCoh.runSpan`), a fault
run being the circuit with the ideal instrument outside `Ω` and arbitrary operators on the qubits
of the location at `Ω`. In the Hamiltonian model the operators of one time step are sums of
products of a bath operator and operators of the locations of the step, and the bath operator
does not depend on the outcomes written into the cells; this is the independence that the
Gram form of Lemma 15.7 uses.

## Main statements

* `QCoh.frames_mono`, `QCoh.runSpan_mono`: fault runs on a fault path are fault runs on a larger
  one.
* `QHam.HamModel.stepEvol_mem_runSpan`, `QHam.HamModel.switchedEvolution_mem_runSpan`: one time
  step, and the evolution with the coupling switched off outside a set of locations.
* `QHam.HamModel.W_mem_runSpan`: the fault-path operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, proof of Theorem 15.5 (p. 309) and Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fault runs on a fault path are fault runs on a larger one: the ideal instrument acts on the
qubits of its location. -/
theorem frames_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ') :
    Frames D Φ ⊆ Frames D Φ' := fun M hM x hx =>
  ⟨fun hx' => (hM x hx).1 fun h' => hx' (h h'), fun _ b => by
    by_cases hxΦ : x.1 ∈ Φ
    · exact (hM x hx).2 hxΦ b
    · rw [(hM x hx).1 hxΦ]
      exact isLocalMat_skraus _ _ _ _ _ _⟩

/-- The span of the fault runs grows with the fault path. -/
theorem runSpan_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (P : List (D.L × CSSTower.Op D.Q)) : runSpan (H := H) D Φ P ≤ runSpan D Φ' P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨M, hM, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨M, frames_mono D h hM, hξ⟩, h₀, hw⟩

end QCoh

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

-- SKEL unit=g15.ham_runspan size=M route=stepEvol_apply_clear; update the frames on the layer
/-- **One time step keeps the fault runs**: the evolution of the step `j` with the coupling
switched off outside `Ξ` maps the combinations of fault runs of the locations before `j`, on the
fault path `Ξ`, tensored with bath vectors, to those of the locations before `j + 1`. -/
theorem stepEvol_mem_runSpan (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps)
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ runSpan D Ξ.eraseNone (M.before j)) :
    M.stepEvol Ξ j Ψ ∈ runSpan D Ξ.eraseNone (M.before (j + 1)) := by
  sorry

-- SKEL unit=g15.ham_runspan size=S route=induction on the steps, as switchedEvolution_mem_span
/-- **The evolution with the coupling switched off outside `Ξ`** sends the initial state to a
combination of fault runs of the circuit on `Ξ` tensored with bath vectors. -/
theorem switchedEvolution_mem_runSpan (Ξ : Finset (Option D.L)) (h₀ : H) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ (initVec D.L D.Q h₀) ∈
      runSpan D Ξ.eraseNone D.prog := by
  sorry

-- SKEL unit=g15.ham_runspan size=S route=W is a combination over Ξ ⊆ Ω; runSpan_mono
/-- **The fault-path operator of `Ω`** sends the initial state to a combination of fault runs of
the circuit on `Ω` tensored with bath vectors. -/
theorem W_mem_runSpan (Ω : Finset D.L) (h₀ : H) :
    M.W Ω (initVec D.L D.Q h₀) ∈ runSpan D Ω D.prog := by
  sorry

end HamModel

end QHam
