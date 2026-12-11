/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# The program of a circuit with feed-forward has its outcome distribution

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3.2 and 13.4: the
`π/8` gadget and the distillation rounds use measurements and Clifford gates chosen on earlier
outcomes, which the memory model provides as phase gates controlled by the classical memory.

The ideal run of the body of the program of a circuit with feed-forward (`FProg.bodyKs`), read
through the record in the memory, has the outcome distribution of the circuit
(`MTower.FCircuit.adaptLaw`). The proof follows the program location by location on vectors of
the form `FProg.liftR c ψ`: the record qubits in the configuration `c`, the qubits of the circuit
in `ψ`.

## Main statements

* `FProg.runK_trOp_prep`, `runK_trOp_cnot`, `runK_trOp_meas`, `runK_trOp_wait_had`,
  `runK_trOp_wait_ph`: one location.
* `FProg.lawK_runK_bodyKs`: the outcome distribution of the body.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

section Linear

variable {Q : Type} [Fintype Q] [DecidableEq Q]

-- SKEL unit=g10.cp_fcircuit_qspec size=S route=induction on ks; CKFam.step is additive in ρ
/-- The ideal run of a list of locations is additive. -/
theorem runK_sum {ι : Type*} (ks : List (QK Q)) (s : Finset ι)
    (ρ : ι → (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    runK ks (∑ i ∈ s, ρ i) = ∑ i ∈ s, runK ks (ρ i) := by
  sorry

end Linear

namespace FProg

open CSSTower MTower

variable {Out : Type} (A : FCircuit Out)

/-- **A vector of the circuit on the qubits of the program**, the record qubits and the spare
qubit in the configuration `c`. -/
def liftR (c : Option A.C.L → F2) (ψ : (A.C.Q → F2) → ℂ) (τ : UQ A → F2) : ℂ :=
  if τ ∘ Sum.inr = c then ψ (τ ∘ Sum.inl) else 0

theorem liftQ_eq_liftR (ψ : (A.C.Q → F2) → ℂ) : liftQ A ψ = liftR A 0 ψ := rfl

/-- The density matrix of a vector. -/
noncomputable abbrev pureM {X : Type} (φ : X → ℂ) : Matrix X X ℂ :=
  vecMulVec φ (star φ)

variable (l : A.C.L) (q : A.C.Q) (m : UQ A → F2) (c : Option A.C.L → F2)
  (ψ : (A.C.Q → F2) → ℂ)

-- SKEL unit=g10.cp_fcircuit_qspec size=M route=place1 (inl q) (ket0bra x) on liftR; bf b = x
/-- A preparation of the circuit is the preparation of the program: the two Kraus operators
`|0⟩⟨b|`. -/
theorem runK_trOp_prep :
    runK (trOp A (l, .prep q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (∑ b : Bool, pureM (liftR A c (baseKraus false (.prep q) b *ᵥ ψ))) := by
  sorry

-- SKEL unit=g10.cp_fcircuit_qspec size=S route=cxQ is the permutation matrix of Clifford.cnot
/-- A `CNOT` of the circuit is the `CNOT` of the program. -/
theorem runK_trOp_cnot (a b : A.C.Q) (h : a ≠ b) :
    runK (trOp A (l, .cnot a b h)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c (Clifford.cnot a b *ᵥ ψ))) := by
  sorry

-- SKEL unit=g10.cp_fcircuit_qspec size=M route=cx then hZ o on the record qubit, c (some l) = 0
/-- A measurement of the circuit, copied onto its record qubit in `|0⟩`: the outcome `o` is
written in the memory and in the record qubit, and the qubit is projected. -/
theorem runK_trOp_meas (hc : c (some l) = 0) :
    runK (trOp A (l, .meas q)) (Pi.single m (pureM (liftR A c ψ))) =
      ∑ o : F2, Pi.single (Function.update m (.inr (some l)) o)
        (pureM (liftR A (Function.update c (some l) o)
          (Pauli.measProj (Pauli.Z q) o *ᵥ ψ))) := by
  sorry

-- SKEL unit=g10.cp_fcircuit_qspec size=S route=place1 q hadM = Clifford.hadamard q entrywise
/-- A wait with the Hadamard flag is the Hadamard gate of the program. -/
theorem runK_trOp_wait_had (h : A.had (fun _ => false) l = true) :
    runK (trOp A (l, .wait q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c (Clifford.hadamard q *ᵥ ψ))) := by
  sorry

-- SKEL unit=g10.cp_fcircuit_qspec size=M route=phaseM 1, phaseM 3 are S, S† up to a unit scalar
/-- A wait without the Hadamard flag is the phase gate of the program, chosen on the record in
the memory: `S` or `S†` if the phase flag holds, the identity otherwise. The global phase of
`Clifford.phaseGate` disappears in the density matrix. -/
theorem runK_trOp_wait_ph (h : A.had (fun _ => false) l = false) :
    runK (trOp A (l, .wait q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c
        ((if A.ph (recOf A m) l then STower.sgate (A.C.dg l) q else 1) *ᵥ ψ))) := by
  sorry

-- SKEL unit=g10.cp_fcircuit_qspec size=L route=induction on a prefix of prog; adaptLaw_brK
/-- **The body of the program has the outcome distribution of the circuit** (Gottesman,
Sections 13.3.2, 13.4): started with the memory `0`, the record qubits in `|0⟩` and the qubits
of the circuit in `ψ`, the ideal run of the body, read through the record in the memory, has the
law `A.adaptLaw` of the circuit on `ψ`. The vector `ψ` need not be normalized. -/
theorem lawK_runK_bodyKs [DecidableEq Out] (hA : Plain A) (ψ : (A.C.Q → F2) → ℂ) :
    lawK (fun m _ => A.C.readout (recOf A m))
        (runK (bodyKs A) (Pi.single 0 (pureM (liftQ A ψ)))) =
      A.adaptLaw (pureM ψ) := by
  sorry

end FProg

end MemTower

end HilbertMB
