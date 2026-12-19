/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicTolerant
import FTQCLean.FT.Tower.BaconShor5InjectCompile
/-!
# Pauli faults on the input waits of a universal circuit

Gottesman, Sections 13.4 and 15.2.2. On the line every qubit of a universal circuit first
waits (`BS5Tower.UCirc.withWaits`), and the faults of the unprotected encoders of the raw
states reach these waits. This file reduces Pauli faults confined to the input waits to a
change of the input state, and shows that the change does not matter on the qubits that the
circuit prepares before using them.

## Main statements

* `BS5Fac.faultLaw_withWaits`: with Pauli faults `X^x Z^z` on the input waits only, the
  outcome distribution is the ideal one on the input `X^x Z^z ψ`.
* `BS5Fac.recDistI_pauli_firstPrep`: a Pauli operator on qubits that are prepared before
  being used does not change the distribution of the records.
* `BS5Fac.lineNN_withWaits`: the input waits keep the `CNOT`s on neighbours of the line.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2.
-/

open Finset Matrix
open CSSTower (Circuit Op Fault pmat toF)
open CSSInput (recDistI rebase)
open BS5Tower (UCirc)

namespace BS5Fac

variable {Out : Type}

/-- The `X` part of Pauli faults on the input waits. -/
def waitX (A : UCirc Out) (G : A.withWaits.C.L → Fault) (q : A.C.Q) : Bool :=
  (G (.inr q)).1.1.1

/-- The `Z` part of Pauli faults on the input waits. -/
def waitZ (A : UCirc Out) (G : A.withWaits.C.L → Fault) (q : A.C.Q) : Bool :=
  (G (.inr q)).2.1.1

-- SKEL unit=g15.lf_input size=M route=as recDistI_waitC: the faulty waits multiply to ± pmat x z
/-- **Pauli faults on the input waits change the input**: if the faults `G` vanish outside the
input waits, the outcome distribution of the circuit with input waits on the pure input `ψ` is
the ideal outcome distribution on `X^x Z^z ψ`, `x` and `z` the `X` and `Z` parts of the
faults. -/
theorem faultLaw_withWaits [DecidableEq Out] (A : UCirc Out) {ψ : (A.C.Q → F2) → ℂ}
    (hψ : A.ρ = vecMulVec ψ (star ψ)) (G : A.withWaits.C.L → Fault)
    (hG : ∀ l, G (.inl l) = 0) (x : Out) :
    A.withWaits.faultLaw G x = ∑ r, if A.C.readout r = x then
      recDistI (rebase A.C (A.bas r))
        (vecMulVec (pmat (toF (waitX A G)) (toF (waitZ A G)) *ᵥ ψ)
          (star (pmat (toF (waitX A G)) (toF (waitZ A G)) *ᵥ ψ))) 0 r else 0 := by
  sorry

-- SKEL unit=g15.lf_input size=M route=one qubit at a time; commute the Pauli to the preparation
/-- **A Pauli operator on prepared qubits is harmless**: if every qubit on which `X^x Z^z` acts
is prepared by its first location (or never used), the distribution of the records on the
input `X^x Z^z v` is that on `v`. -/
theorem recDistI_pauli_firstPrep (C : Circuit Out) (x z : C.Q → Bool)
    (h : ∀ q, x q = true ∨ z q = true → BS5Inj.FirstPrep C.prog q) (v : (C.Q → F2) → ℂ)
    (r : C.L → Bool) :
    recDistI C (vecMulVec (pmat (toF x) (toF z) *ᵥ v) (star (pmat (toF x) (toF z) *ᵥ v))) 0 r =
      recDistI C (vecMulVec v (star v)) 0 r := by
  sorry

-- SKEL unit=g15.lf_input size=S route=a CNOT of waitProg is a CNOT of the program
/-- The input waits keep the `CNOT`s on neighbours of the line. -/
theorem lineNN_withWaits (A : UCirc Out) {N : ℕ} (e : A.C.Q ≃ Fin N)
    (h : CSSLine.LineNN e A.C.prog) : CSSLine.LineNN e A.withWaits.C.prog := by
  sorry

end BS5Fac
