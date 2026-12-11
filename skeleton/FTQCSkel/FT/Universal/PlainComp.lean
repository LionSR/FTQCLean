/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# The circuits of Clifford + `T` words are covered by the translation, and their size

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3.2 (the `π/8`
gadget), 13.4 (the 15-qubit distillation) and 14.7.5 (the count of locations).

The circuit with feed-forward of a Clifford + `T` word with `r` rounds of distillation
(`FProg.wordCirc`) prepares and measures in the `Z` basis only, has Hadamard gates at fixed
locations, and chooses on the record only phase gates: it satisfies `FProg.Plain`. Its program
has at most `56 · 15 ^ r k + 7 m + 3` locations for a word of `k` gates on `m` qubits.

## Main statements

* `FProg.plain_circ`, `plain_ccirc`, `fac_excl_depth`, `plain_comp`, `plain_wordCirc`.
* `FProg.card_Q_depth`, `FProg.length_bodyKs_le`, `FProg.length_uProg_le`.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

-- SKEL unit=g10.cp_plain_comp size=S route=cases on the location: hadL needs j = 0, phL j = 2
/-- The circuit of a word with one `π/8` gadget per `T` gate is covered by the translation. -/
theorem plain_circ (g : Fin k → RGate ι) : Plain (circ g) := by
  sorry

-- SKEL unit=g10.cp_plain_comp size=S route=withWaits and withPre add locations without flags
/-- The circuit of a word preceded by its preparations and input waits is covered by the
translation. -/
theorem plain_ccirc (g : Fin k → RGate ι) : Plain (ccirc g) := by
  sorry

-- SKEL unit=g10.cp_plain_comp size=S route=induction on r; step: Sum.elim, hadF vs phF by cases
/-- In the factory of `r` rounds a location with the Hadamard flag has no phase flag. -/
theorem fac_excl_depth (r : ℕ) (κ : (Fac.depth r).L → Bool) (l : (Fac.depth r).L)
    (h : (Fac.depth r).had l = true) : (Fac.depth r).ph κ l = false := by
  sorry

-- SKEL unit=g10.cp_plain_comp size=S route=cases on Sum of labels; compHad, compPh are Sum.elim
/-- The composite of a consumer covered by the translation with factories whose Hadamard flags
exclude the phase flags is covered by the translation. -/
theorem plain_comp (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (hA : Plain A)
    (hF : ∀ κ l, F.had l = true → F.ph κ l = false) : Plain (comp A M F) := by
  sorry

/-- **The circuit of a Clifford + `T` word with `r` rounds of distillation is covered by the
translation.** -/
theorem plain_wordCirc (gl : List (RGate ι)) (r : ℕ) : Plain (wordCirc gl r) :=
  plain_comp _ _ _ (plain_ccirc gl.get) (fac_excl_depth r)

/-- The number of qubits of the program. -/
theorem card_UQ (A : FCircuit Out) :
    Fintype.card (UQ A) = Fintype.card A.C.Q + Fintype.card A.C.L + 1 := by
  rw [Fintype.card_sum, Fintype.card_option, add_assoc]

-- SKEL unit=g10.cp_plain_comp size=S route=each trOp has length ≤ 2; prog has card L entries
/-- The body of the program has at most two locations per location of the circuit. -/
theorem length_bodyKs_le (A : FCircuit Out) : (bodyKs A).length ≤ 2 * Fintype.card A.C.L := by
  sorry

-- SKEL unit=g10.cp_plain_comp size=S route=induction on r; card (DQ R) = 35 + card R
/-- The factory of `r` rounds has `(7 · 15 ^ r - 5) / 2` qubits. -/
theorem card_Q_depth (r : ℕ) : 2 * Fintype.card (Fac.depth r).Q + 5 = 7 * 15 ^ r := by
  sorry

/-- **The size of the program of a word** of `k` gates on `m` qubits with `r` rounds of
distillation, idle locations included. -/
def locU (r k m : ℕ) : ℕ := 56 * 15 ^ r * k + 7 * m + 3

-- SKEL unit=g10.cp_plain_comp size=M route=card_UQ, length_bodyKs_le, card_L_depth, card_ccirc_L
/-- **The program of a Clifford + `T` word has at most `56 · 15 ^ r k + 7 m + 3` locations**
(Gottesman, Section 14.7.5 at the logical level), `k` the length of the word and `m` the size of
the register. -/
theorem length_uProg_le (gl : List (RGate ι)) (r : ℕ) :
    (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 ≤
      locU r gl.length (Fintype.card ι) := by
  sorry

end FProg

end MemTower

end HilbertMB
