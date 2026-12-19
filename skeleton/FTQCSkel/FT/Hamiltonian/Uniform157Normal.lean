/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157Exact

/-!
# Lemma 15.7: every spacetime stabilizer is an exact frame

A spacetime stabilizer of a Clifford circuit (`QCoh.Stab`) is given by an existential chain of
frame steps. Up to the choice of a phase at every step, which cancels between the phases of the
cells and the phase of the Pauli operator, every step through an ideal location is the exact
step of `QHam.xStep` for one value of the source bit, and a step that avoids a location is the
exact step without source. Hence the phase of a stabilizer is the phase of an exact frame, at
every configuration whose cells are `0` off the preparations and the measurements (the phase of
the value `1` of the cell of a gate is not determined, the gate has no outcome `1`).

## Main statements

* `QHam.exists_xfr_of_stab`: the normal form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755) and Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ls_normal size=L route=induction along the chain with the invariant: same flips, same bits, and cph-product times phase equal up to a power of i that is moved into the Pauli phase; steps by meas_unique, prep_unique, unit_unique against skraus_xpush; avoided locations are the exact step with source false on a trivial operator
/-- **The normal form of a spacetime stabilizer**: its flips and its bits are those of an exact
frame of the circuit, and so is its phase at every configuration whose cells are `0` off the
preparations and the measurements. -/
theorem exists_xfr_of_stab {D : STower.Circuit Out} {A : Finset D.L} {V : PFrame D.L D.Q}
    (hV : Stab D A V) :
    ∃ (g : D.L → Bool) (z₀ : D.Q → F2), V.flip = (xfr D g z₀).c ∧
      V.pauli.x = (xfr D g z₀).π.x ∧ V.pauli.z = (xfr D g z₀).π.z ∧
      ∀ p : Cfg D.L D.Q,
        (∀ l, (¬ ∃ x ∈ D.prog, x.1 = l ∧ ((∃ q, x.2 = Op.prep q) ∨ ∃ q, x.2 = Op.meas q)) →
          p.1 l = false) →
        V.mono p = (xfr D g z₀).toP.mono p := by
  sorry

end QHam
