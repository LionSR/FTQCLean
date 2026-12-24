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

* With noisy measurements at the end of the computation, and for adaptive circuits a threshold rate
  that does not depend on the functions choosing the gates: `threshold_gateSet_steane`,
  `threshold_adaptive_steane`.
* With an ideal final readout of all wires: `MFGad.threshold_gateSet_mfT`,
  `MFGad.threshold_adaptive_mfT`. Here the function choosing a gate of an adaptive circuit is one
  reversible gate on the bits it reads, so the threshold rate depends on the number `d` of outcomes
  a choice may depend on.

These statements replace `HilbertMB.MemTower.FProg.threshold_gateSet_wait_mf` and
`CRec.threshold_adaptive_mf`, in which the classical processing is a noiseless register with
coherently controlled gates of unbounded size. Here every location of the final circuit is one of
the measurement-free tower: preparations of `|0⟩`, `CNOT`, Hadamard and phase gates, bottom magic
states, resets of bits, copies, reversible gates on bits and Pauli and phase gates controlled by
bits; the magic states are distilled by factories without measurement (`MFGad.distN`), their
decisions taken on bits.

**Restrictions.** Distance 3 (the 7-qubit code); the accuracy is reached for some number `k` of
rounds of distillation and all large levels `l`, both depending on the index type of the noise, and
no bound on the size of the final circuit is stated; the threshold
`min (1 / (2 C), 1 / (420 (2 M + 3)))` is not optimized.

## Main definitions

* `MFGad.mfThreshold`: the threshold rate for locations on at most `m` wires.

## Main statements

* `threshold_gateSet_steane`, `threshold_adaptive_steane`: the threshold theorems without
  measurement for circuits over a finite gate set and for ideal adaptive circuits, the final
  measurements being noisy locations.
* `MFGad.threshold_gateSet_mfT`, `MFGad.threshold_adaptive_mfT`: the same with an ideal final
  readout.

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
from the bits. **Scope restriction:** the 7-qubit code, one fault per extended rectangle. -/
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
**Scope restriction:** the 7-qubit code, one fault per extended rectangle. -/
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

namespace MFGad

/-- **The threshold rate of the measurement-free universal protocol** with the 7-qubit code for
circuits whose locations act on at most `m` wires: `min (1 / (2 C), 1 / (420 (2 M + 3)))`, for the
constant `C = C(2 max(m, 15) N + M + 1, 2)` of the level reduction and the number `M + 1` of
locations of a gadget (`le_steaneKit_threshold`). -/
noncomputable abbrev mfThreshold (m : ℕ) : ℝ :=
  steaneKit.threshold m

/-- The threshold rate is positive. -/
theorem mfThreshold_pos (m : ℕ) : 0 < mfThreshold m :=
  steaneKit.threshold_pos m

/-- **The threshold theorem for universal computation without measurement, circuits over a
finite gate set** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1 and
Theorem 15.1; restricted to distance 3 and an ideal final readout). For a finite family of
gates there is a constant `K` such that for every rate `p ≤ mfThreshold 2`, every circuit
`c` of gates of the family applied to `|0…0⟩` and followed by the measurement of every
qubit, and every `ε > 0`, there are a Clifford+`T` word `gl` of at most
`K n log (2 + 2 n / ε) ^ 4` gates and a number `k` of rounds of distillation such that for
all sufficiently high levels `l` of the measurement-free tower the final circuit (the word
compiled to magic state injections, its magic states distilled `k` times by factories
without measurement, concatenated `l` times), under every adversarial noise of rate at
most `p` at every location, gives an outcome distribution within `ε` of the outcome law of
`c`. Nothing is measured before the final readout, and all classical processing is done by
locations of the circuit on bits. -/
theorem threshold_gateSet_mfT {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ mfThreshold 2 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
        (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (gl : List (RGate ι)) (k l₀ : ℕ),
          (gl.length : ℝ) ≤ polyBound K 4 c.length (ε / 2) ∧
          ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (towerT (distN (wordCT gl).comp k) l).Ws.noisy I,
            (∀ x, ν.rate x ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε :=
  steaneKit.threshold_gateSet_read le_rfl steaneKit_read U

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)]

/-- **The threshold theorem for universal computation without measurement, ideal adaptive
circuits** (Gottesman, Section 15.3.1, pp. 286–291, with Section 15.1.1; restricted to
distance 3, an ideal final readout and choices depending on at most `d` outcomes). For
gates `V k a` chosen among finitely many kinds and parameters and every `d` there is a
constant `Kc` such that for every rate `p ≤ mfThreshold (max 2 (d + 1))`, every ideal
adaptive circuit `c` (measurements at any time, the parameter of every gate a function of
at most `d` earlier outcomes) and every `ε > 0`, there are words `w` of the controlled
unitaries, of total size at most `Kc T log (2 + 2 T / ε) ^ 4`, and a number `k` of rounds of
distillation such that for all sufficiently high levels `l` the final circuit (the compiled
adaptive word with its measurements replaced by copies onto bits and its choices computed by
reversible gates on bits, compiled to magic state injections, distilled `k` times,
concatenated `l` times), under every adversarial noise of rate at most `p` at every
location, gives the final outcomes and the records of `c` within `ε`. Nothing is measured
before the final readout. -/
theorem threshold_adaptive_mfT (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ)
    (d : ℕ) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ mfThreshold (max 2 (d + 1)) →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R), (∀ a ∈ c.layers.flatten, aiFan a ≤ d) →
        ∀ (I : Type u) [Fintype I] {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (k l₀ : ℕ),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound Kc 4 c.size (ε / 2) ∧
          ∀ l, l₀ ≤ l →
            ∀ ν : AdvNoise (towerT (distN (awCT (cword c w).get cRd).comp k) l).Ws.noisy I,
              (∀ x, ν.rate x ≤ p) → statDist ν.out (aLaw V c) ≤ ε :=
  steaneKit.threshold_adaptive_read le_rfl steaneKit_read V d

end MFGad

end HilbertMB
