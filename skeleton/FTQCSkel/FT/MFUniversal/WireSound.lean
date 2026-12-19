/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.WireCoherent

/-!
# Phase errors on classical data do not change the outcome (Section 15.3.1)

Gottesman, Section 15.3.1, p. 287: "we don't care about phase errors on the classical data". For
a channel circuit with a classical record (`ChCircuit.IsClassical`), every realization without
faults whose locations are coherently ideal (`ChCircuit.CohRealization`: each Kraus operator is
a sum over the labels of the ideal Kraus operators times environment operators, which contains
every operator diagonal in the bits read by the location) has the ideal outcome distribution.

The state after `m` locations is `∑ |v α⟩⟨v β| ⊗ E α β` over the histories `α`, `β` of labels,
with `v α` the vector of the ideal history. Trace preservation makes `tr (E α α) = 1`, and for
`α ≠ β` either `tr (E α β) = 0` (the last labels that differ do not have orthogonal ranges:
`KFam.CohIdealOn.gram`) or `v α` and `v β` have different configurations everywhere (the record).
So the diagonal of the reduced state is the diagonal of the ideal state.

## Main statements

* `ChCircuit.CohRealization.diag_ptr_state`, `ChCircuit.CohRealization.out_eq_ideal`.
* `ChCircuit.ideal_eq_of_spanLE`: a circuit and the circuit with finer labels and a classical
  record have the same ideal outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace ChCircuit

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : ChCircuit n L Out}

namespace CohRealization

variable {R : Type} [Fintype R] [DecidableEq R]

-- SKEL unit=g15.mw_sound size=L route=induction on m over sums of |v α⟩⟨v β| ⊗ E α β (unit file)
/-- **Without faults, the diagonal of the reduced state of a realization with coherently ideal
locations is the diagonal of the ideal state**, for a circuit with a classical record. -/
theorem diag_ptr_state {S : Type} {cfg : L → S} {inv : ℕ → S → Prop}
    (hC : C.IsClassical cfg inv) (r : C.CohRealization R ∅) (m : ℕ) (x : L) :
    partialTraceRight (r.state m) x x = C.idealState m x x := by
  sorry

/-- **Without faults a realization with coherently ideal locations of a circuit with a classical
record has the ideal outcome distribution** (Gottesman, Section 15.3.1: phase errors on the
classical data do not matter). -/
theorem out_eq_ideal [DecidableEq Out] {S : Type} {cfg : L → S} {inv : ℕ → S → Prop}
    (hC : C.IsClassical cfg inv) (r : C.CohRealization R ∅) : r.out = C.ideal := by
  funext o
  rw [out, Realization.readout_eq, ideal]
  exact Finset.sum_congr rfl fun x _ => by rw [diag_ptr_state hC r]

end CohRealization

-- SKEL unit=g15.mw_sound size=M route=extOne of the gates of C is a CohRealization of C'; out
/-- **Finer labels with a classical record do not change the ideal outcome distribution**: if
every Kraus operator of every location of `C` is a combination of Kraus operators of the same
location of `C'`, the two circuits have the same input and readout, and `C'` has a classical
record, they have the same ideal outcome distribution. -/
theorem ideal_eq_of_spanLE [DecidableEq Out] {C' : ChCircuit n L Out}
    (hin : C.input = C'.input) (hread : C.read = C'.read)
    (hG : ∀ j, KFam.SpanLE (C.gate j) (C'.gate j)) {S : Type} {cfg : L → S}
    {inv : ℕ → S → Prop} (hC' : C'.IsClassical cfg inv) : C.ideal = C'.ideal := by
  sorry

end ChCircuit

end HilbertStrip
