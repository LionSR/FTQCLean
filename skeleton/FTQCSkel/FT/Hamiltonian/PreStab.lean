/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitStab
import FTQCSkel.FT.Hamiltonian.PreRecord

/-!
# Spacetime stabilizers of a circuit with its prewaits

Lemma 15.7 is proved in the library through spacetime stabilizers avoiding the fault paths
(`QCoh.Stab`) and their binary symplectic shadows (`QCoh.SPath`). This file carries them from a
scheduled circuit `D` whose locations act on prepared qubits to the circuit with its prewaits
`QHam.pfill D σ T`: a stabilizer of `D` avoiding a set `Ψ` of locations gives a stabilizer of
`QHam.pfill D σ T` avoiding every set of locations whose locations of `D` lie in `Ψ`, whatever
prewaits it contains, with the same register of the cells of `D`.

A stabilizer of `D` fixes the initial state `|0…0⟩`, so it has no `X` part at time `0`, but its
`Z` part may act on a qubit before the preparation of the qubit, where an avoided prewait would
require it to vanish. On a qubit that is not prepared initially the locations before the
preparation are plain waits, which carry `Z` unchanged, and the preparation absorbs it: removing
it changes only the flip of the record of the preparation (`QHam.spath_clear`), which the
register of the records does not read (`QHam.regRec_congr_meas`).

## Main statements

* `QHam.regRec_congr_meas`: the register reads only the cells of the measurements.
* `QHam.spath_clear`: the `Z` part on the qubits not prepared initially can be removed.
* `QHam.spath_pfill`, `QHam.stab_pfill`: paths and spacetime stabilizers of the circuit with its
  prewaits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), for the locations of Definition 15.2 (p. 308) before the preparations.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Clear

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

omit [DecidableEq Q] in
/-- **The register reads only the cells of the measurements.** -/
theorem regRec_congr_meas (P : List (L × Op Q)) {s s' : L → Bool}
    (h : ∀ y ∈ P, (∃ q, y.2 = Op.meas q) → s y.1 = s' y.1) : regRec P s = regRec P s' := by
  unfold regRec
  refine List.foldl_ext _ _ _ fun r y hy => ?_
  obtain ⟨l, op⟩ := y
  cases op with
  | meas q => simp only [qupd, h _ hy ⟨q, rfl⟩]
  | _ => rfl

-- SKEL unit=g15.ap_stab size=M route=induction on P; plain waits carry Z, sstep_local at the prep
/-- **The `Z` part on the qubits that are not prepared initially can be removed**: if the
Hadamard and phase gates, the `CNOT`s and the measurements act on qubits prepared initially (in
`S`) or by an earlier location, a path from `(0, z)` gives a path from `(0, z)` cut to `S`, with
the same flips at every location that is not a preparation. On a qubit outside `S` the
locations before its preparation are plain waits, and the preparation absorbs the `Z` part,
changing only the flip of its own record. -/
theorem spath_clear {β h p : L → Bool} {A : Finset L} {S : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirstH (fun l => h l || p l) S P) {z : Q → F2} {w' : (Q → F2) × (Q → F2)}
    {F : L → Bool} (hs : SPath β h p A P (0, z) w' F) :
    ∃ (w'' : (Q → F2) × (Q → F2)) (F' : L → Bool), SPath β h p A P (0, S.indicator z) w'' F' ∧
      ∀ y ∈ P, (∀ q, y.2 ≠ Op.prep q) → F' y.1 = F y.1 := by
  sorry

end Clear

variable {Out : Type}

-- SKEL unit=g15.ap_stab size=M route=spath_waits on pall, spath_map_inl, spath_perm
/-- **Binary symplectic paths of the circuit with its prewaits**: a path of `D` from `(0, 0)`
avoiding `Ψ` is, with no flip at the prewaits, a path of the circuit with its prewaits avoiding
every set of locations whose locations of `D` lie in `Ψ`. -/
theorem spath_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {Ψ : Finset D.L} {w' : (D.Q → F2) × (D.Q → F2)} {Fl : D.L → Bool}
    (h : SPath D.basis D.had D.ph Ψ D.prog (0, 0) w' Fl) (A : Finset (pfill D σ T).L)
    (hA : A.toLeft ⊆ Ψ) :
    SPath (pfill D σ T).basis (pfill D σ T).had (pfill D σ T).ph A (pfill D σ T).prog (0, 0) w'
      (Sum.elim Fl fun _ => false) := by
  sorry

-- SKEL unit=g15.ap_stab size=M route=copy stab_wfill; spath_clear (S = ∅), spath_pfill, regRec
/-- **Spacetime stabilizers of the circuit with its prewaits**: if the locations of `D` act on
prepared qubits, a spacetime stabilizer of `D` avoiding `Ψ` gives a spacetime stabilizer of the
circuit with its prewaits avoiding every set `A` of locations whose locations of `D` lie in
`Ψ`, with the same register of the cells of `D`. The prewaits of `A` are arbitrary: a fault
before the preparation of a qubit is never bad. -/
theorem stab_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) (hD : PrepFirstH D.gates ∅ D.prog) {Ψ : Finset D.L}
    {V : PFrame D.L D.Q} (hV : Stab D Ψ V) (A : Finset (pfill D σ T).L) (hA : A.toLeft ⊆ Ψ) :
    ∃ V' : PFrame (pfill D σ T).L (pfill D σ T).Q, Stab (pfill D σ T) A V' ∧
      ∀ l : D.L, regRec (pfill D σ T).prog V'.flip (Sum.inl l) = regRec D.prog V.flip l := by
  sorry

end QHam
