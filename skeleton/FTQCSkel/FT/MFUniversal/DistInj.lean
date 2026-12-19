/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistSlot
import FTQCSkel.FT.MFUniversal.PhaseInject

/-!
# Magic state injection without measurement from a faulty magic state (Section 15.3.1)

Gottesman, Sections 13.3, 13.5 and 15.3.1 (p. 288): a magic state injection without
measurement applies the gate `T` to the data qubit; if the magic state is wrong, the data
qubit undergoes `T` or `Z T`, since every state of a qubit is a combination of `T|+⟩` and
`Z T|+⟩` and a `Z` on the magic state before the injection is a `Z` on the data qubit after it.
This is what a distillation protocol built from the injection has to correct: phase errors
on the qubits of a code after a transversal `T`.

## Main definitions

* `MFGad.tInjL`: the preparation of the magic state followed by the injection.

## Main statements

* `MFGad.listProds_tInjL`: without fault, the injection is `T` on the data qubit.
* `MFGad.listProds_tInjL_fault`: with a faulty magic state it is a combination of `T` and
  `Z T`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Sections 13.3, 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [DecidableEq W]

/-- **The injection of the gate `T` on the qubit `q` with its magic state** (Gottesman,
Sections 13.3, 15.3.1): the preparation of `T|+⟩` on the qubit `a`, then the reset of the bit
`c`, the `CNOT` from `q` to `a`, the copy of `a` onto `c` and the phase gate on `q` controlled
by `c`. -/
noncomputable def tInjL (q a c : W) : List (WLoc W) :=
  prepT a :: injL q a c

omit [DecidableEq W] in
/-- The injection with its magic state has five locations. -/
theorem length_tInjL (q a c : W) : (tInjL q a c).length = 5 :=
  rfl

/-- The copy of the injection writes onto the bit reset before it. -/
theorem copyFresh_tInjL {q a c : W} (hqc : q ≠ c) (hac : a ≠ c) :
    CopyFresh (tInjL q a c) := by
  intro l q' c' h
  rcases l with _ | l
  · simp [tInjL, prepT] at h
  · obtain ⟨i, hi, h1, h2⟩ := copyFresh_injL hqc hac l q' c' (by simpa [tInjL] using h)
    refine ⟨i + 1, by omega, by simpa [tInjL] using h1, fun m hm hm' => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simpa [tInjL] using h2 m (by omega) (by omega)

variable [Fintype W]

-- SKEL unit=g15.md_inj size=S route=exists_injT_eq, one label per location
/-- **Magic state injection without measurement is the gate `T`** (Gottesman, Sections 13.3,
15.3.1), for products of one Kraus operator per location: for three different wires, each
product is the gate `T` on the data qubit `q` times an operator on the magic qubit `a` and the
bit `c`. -/
theorem listProds_tInjL {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (tInjL q a c) ∅) :
    ∃ R : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R {a, c} ∧ P = on1 q tM * R := by
  sorry

-- SKEL unit=g15.md_inj size=M route=|x⟩⟨y| on a is α|A⟩⟨y| + β Z|A⟩⟨y|; Z_a through CNOT is Z_q Z_a
/-- **Magic state injection without measurement from a faulty magic state** (Gottesman,
Sections 13.3, 13.5, 15.3.1): for three different wires, if the preparation of the magic state
is replaced by any operator on the qubit `a`, each product of one Kraus operator per location
of the injection is a combination of the gates `T` and `Z T` on the data qubit `q` with
operators on the magic qubit `a` and the bit `c`. -/
theorem listProds_tInjL_fault {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (tInjL q a c) {0}) :
    ∃ R₀ R₁ : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R₀ {a, c} ∧
        Matrix.IsSupportedOn (X := fun _ : W => F2) R₁ {a, c} ∧
        P = on1 q tM * R₀ + on1 q (pauli1 0 1 * tM) * R₁ := by
  sorry

-- SKEL unit=g15.md_inj size=S route=on1_eq_ctl1, conjTranspose_ctl1_mul_self; |e^{iπ/4}| = 1
/-- The gate `T` on a qubit is unitary. -/
theorem conjTranspose_on1_tM_mul_self (q : W) :
    (on1 q tM)ᴴ * on1 q tM = (1 : Matrix (W → F2) (W → F2) ℂ) := by
  sorry

end MFGad

end HilbertMB
