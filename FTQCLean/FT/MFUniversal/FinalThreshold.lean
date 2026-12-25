/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.KitAdaptive
import FTQCLean.FT.MFGeneral.SteaneKit
/-!
# The threshold for universal computation without measurement with the 7-qubit code (Section 15.3.1)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1
(pp. 286–291): there is a threshold for fault-tolerant universal quantum computation in
which the measurements and the classical processing of the protocol are replaced by quantum
circuits; nothing is measured before the end of the computation, and the classical data is
kept in repetition codes and processed by gates that fail like all other gates.

The threshold theorems hold for every kit of gadgets without measurement
(`FTQCLean.FT.MFGeneral.KitUniversal`, `FTQCLean.FT.MFGeneral.KitAdaptive`), in particular for every
stabilizer code (`FTQCLean.FT.MFGeneral.StabThreshold`). This file states them for the kit of the
7-qubit code (`HilbertMB.steaneKit`), whose gates `CNOT`, `H`, `S` are transversal.

The measurements at the end of the computation are noisy locations of the final circuit; for
adaptive circuits the threshold rate does not depend on the functions choosing the gates.

The classical processing is not assumed to be noiseless. Every location of the final circuit is one
of the measurement-free tower: preparations of `|0⟩`, `CNOT`, Hadamard and phase gates, bottom magic
states, resets of bits, copies, reversible gates on bits and Pauli and phase gates controlled by
bits; the magic states are distilled by factories without measurement (`MFGad.distN`), their
decisions taken on bits.

**Restrictions.** Distance 3 (the 7-qubit code); the accuracy is reached for some number `k` of
rounds of distillation and all large levels `l`, both depending on the index type of the noise, and
no bound on the size of the final circuit is stated; the threshold
`min (1 / (2 C), 1 / (420 (2 M + 3)))` is not optimized.

## Main statements

* `threshold_gateSet_steane`, `threshold_adaptive_steane`: the threshold theorems without
  measurement for circuits over a finite gate set and for ideal adaptive circuits, the final
  measurements being noisy locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 15.1.1, Theorems 10.4, 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad MFGen MagicRealize CRec MemTower.FProg

universe u

/-- **The threshold theorem for universal computation without measurement with the 7-qubit code,
the final measurements being noisy** (Gottesman, Section 15.3.1, pp. 286–291, with
Section 15.1.1 and Theorem 15.1): `MFKit.threshold_gateSet` for the kit `steaneKit`. Every
qubit of the computation is copied onto a bit at the end, and the outcome is decoded classically
from the bits. The code is the 7-qubit code of Figure 15.5 (L14506), which corrects one fault per
extended rectangle; every kit is `MFKit.threshold_gateSet`, every stabilizer code
`StabKit.threshold_gateSet_stabCode`. -/
theorem threshold_gateSet_steane {G : Type} [Finite G]
    {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ steaneKit.threshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound Ks 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (steaneKit.tower (distN (wordMF gl).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  steaneKit.threshold_gateSet le_rfl U

section Adaptive

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)]

-- The decidable equality of the wires is a nested sum over the qubits and the record slots; its
-- instance is larger than the default bound on the size of instances.
set_option synthInstance.maxSize 1024 in
/-- **The threshold theorem for universal computation without measurement with the 7-qubit code and
ideal adaptive circuits, the final measurements being noisy** (Gottesman, Section 15.3.1,
pp. 286–291, with Section 15.1.1 and Theorem 15.1): `MFKit.threshold_adaptive` for the kit
`steaneKit`. The circuit `c` may measure at any time and choose the parameter of a gate by any
function of the earlier outcomes; the threshold rate does not depend on these functions.
The code is the 7-qubit code of Figure 15.5 (L14506), which corrects one fault per extended
rectangle; every kit is `MFKit.threshold_adaptive`, every stabilizer code
`StabKit.threshold_adaptive_stabCode`. -/
theorem threshold_adaptive_steane (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ steaneKit.threshold 3 →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (steaneKit.tower (distN (awMFF (cword c w) cRd).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε :=
  steaneKit.threshold_adaptive le_rfl V

end Adaptive

end HilbertMB
