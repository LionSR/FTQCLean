/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.PrepHam
import FTQCLean.FT.Universal.Schedule.ParMeasure

/-!
# Theorem 15.5 for a stabilizer code and ideal circuits with intermediate measurements

Gottesman, Theorem 15.5 with Definition 10.1 and Section 15.3.1: the ideal circuit may measure
qubits before its end, and the outcomes may decide which gates act later
(`MemTower.FProg.MCircuit`). The simulation is that of
`StabKit.threshold_hamiltonian_prep_gateSet` for the deferred circuit, on one more qubit for every
record slot: its measurement distribution is the outcome law of the ideal circuit, final
measurement and records (`MemTower.FProg.mLaw_eq_gateSetLaw`).

The threshold `StabKit.towThreshold S t` depends on the code only, so the family of gates may be
made for the circuit: a location whose gate is a function of earlier outcomes is a gate of its own
kind that reads the record slots written before it, and a preparation of `|0⟩` after the start is
a measurement followed by the `X` gate controlled by its outcome.

## Main statements

* `StabKit.threshold_hamiltonian_prep_meas`: **Theorem 15.5 for ideal circuits with intermediate
  measurements and classically controlled gates**, for every stabilizer code with a logical qubit
  and distance at least `2 t + 1`, with the input prepared by noisy gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Section 15.3.1, Definition 15.2 and Theorem 15.5.
-/

namespace HilbertMB

namespace StabKit

open HilbertStrip Kit KitMeas SteaneKit MemTower FProg MagicRealize

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **Theorem 15.5 for ideal circuits with intermediate measurements and classically controlled
gates** (Gottesman, Theorem 15.5 with Definition 10.1 and Section 15.3.1): under the hypotheses of
`StabKit.threshold_hamiltonian_prep_gateSet`, for every finite family of gates `V g b` chosen by
the contents `b` of record slots, every ideal circuit `c` on a register `Q` with record slots `R`
(gates of the family, measurements of qubits into the slots, started on `|0…0⟩`, every qubit
measured at the end) and every `ε > 0` there are a word over `H`, `T`, `T†` and `CNOT` on
`Q ⊕ R`, a number of rounds and a number of levels from which on the outcome distribution of the
simulation of the program of the word, with the preparation of its qubits, is within `ε` of the
outcome law of `c`, final measurement and records, for every Hamiltonian model and every mixed
initial state as in `StabKit.PrepClose`. -/
theorem threshold_hamiltonian_prep_meas (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hle : m * η ≤ towThreshold S t)
    {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
    [∀ g, Nonempty (κ g)] [∀ g, Finite (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) (c : MCircuit κ lam Q R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate (Q ⊕ R))) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (W : Type) [Fintype W]
      [DecidableEq W] (e : (magicSpec gl r).B ↪ W × Lam S.numLogical L),
        (magicSpec gl r).Alone e isInj →
          PrepClose.{w} hk t gl r L e η m (mLaw V c.instrs) ε := by
  classical
  have : ∀ g, Fintype (lam g) := fun g => Fintype.ofFinite (lam g)
  rw [mLaw_eq_gateSetLaw]
  exact threshold_hamiltonian_prep_gateSet.{w} hk hd ht hη0 hle (deferU V) (c.instrs.map defer) hε

end StabKit

end HilbertMB
