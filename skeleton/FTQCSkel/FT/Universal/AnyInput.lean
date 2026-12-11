/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.ResetFirst

/-!
# A circuit that resets every qubit first does not depend on its input

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (the
computation starts with preparations) and Definitions 10.2, 10.3 (faults with a persistent
environment).

For a circuit of the memory model that resets every qubit before using it, the noisy circuit run
on any pure input of the register is no stronger than the noisy circuit run on its own input:
every realization on the other input has the outcome distribution of a realization with the same
fault path on the original input, whose environment carries a copy of the other input and hands
it to the first location of every qubit. Adversarial noise transfers with the same rates.

## Main statements

* `QSpec.withInput`: the circuit on another input.
* `QSpec.exists_real_withInput`: realizations.
* `QSpec.exists_advNoise_withInput`: adversarial noise.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The circuit on another input**: the same locations and readout, started on the pure state
`ψ` of the register. -/
def QSpec.withInput (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    QSpec Q n Out :=
  { A with input := ψ, input_norm := hψ }

@[simp] theorem QSpec.withInput_kind (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : (A.withInput ψ hψ).kind = A.kind := rfl

@[simp] theorem QSpec.withInput_blk (A : QSpec Q n Out) (ψ : (Q → F2) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) : (A.withInput ψ hψ).blk = A.blk := rfl

variable [DecidableEq Out]

-- SKEL unit=g10.cp_any_input size=L route=env' = env ⊗ |ψ⟩⟨ψ|; first location of q reads copy q
/-- **Realizations do not depend on the input of a circuit that resets first**: a realization
with block-local faults of the circuit run on the pure input `ψ` has the outcome distribution of
a realization of the circuit on its own input, with the same fault path. -/
theorem QSpec.exists_real_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))}
    (r : (A.withInput ψ hψ).circuit.ViewLocalRealization (A.withInput ψ hψ).layout.blk Eb F) :
    ∃ r' : A.circuit.AnyViewRealization A.layout.blk F,
      r'.real.toViewRealization.out = r.toViewRealization.out := by
  sorry

variable [Fintype Out]

-- SKEL unit=g10.cp_any_input size=S route=same w, path, rate; real i from exists_real_withInput
/-- **Adversarial noise does not depend on the input of a circuit that resets first**: noise on
the circuit run on the pure input `ψ` has the outcome distribution of noise with the same rates
on the circuit run on its own input. -/
theorem QSpec.exists_advNoise_withInput {A : QSpec Q n Out} (h : A.ResetFirst)
    (ψ : (Q → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.withInput ψ hψ).circuit.noisyViewAny (A.withInput ψ hψ).layout.blk) I) :
    ∃ ν' : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I,
      ν'.out = ν.out ∧ ν'.rate = ν.rate := by
  sorry

end MemTower

end HilbertMB
