/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrModel

/-!
# The compiled word of an adaptive circuit in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Theorem 10.4 (L8775) with Section 15.1.1.

The compiled word of an ideal adaptive circuit in time steps (`CRec.cword`, `CRec.csched`) is an
adaptive word in time steps: within the window of a step of the circuit, the measurements come
first, then the loads, the words of the controlled unitaries and the unloads, every instruction
on its own qubits and the control qubits of its anchor, which lie in its qubits. Every record
slot is still written once, and the size of the word is linear in the number of locations of
the circuit, records free.

## Main statements

* `CRec.slotsInj_cword`, `CRec.awSched_csched`: the compiled word is an adaptive word in time
  steps writing every slot once.
* `CRec.awsize_csched_le`: its size.
-/

open Finset

namespace CRec

open HilbertMB.MemTower.FProg MagicRealize

variable {K : Type} {κ A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Nonempty (κ k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] {ι R : Type} [DecidableEq ι]

-- SKEL unit=g10.cr_csched size=S route=the measurement letters of cword are the measurements
--   of the circuit, in order (iword of a gate has no measurement letter): List.filterMap of
--   ALetter.slot over cword is the filterMap of AInstr.slot over c.layers.flatten, Nodup by
--   c.nodup; two indices with the same slot are equal by List.Nodup.getElem_inj_iff
/-- **Every record slot is written once by the compiled word.** -/
theorem slotsInj_cword (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    SlotsInj (cword c w).get := by
  sorry

-- SKEL unit=g10.cr_csched size=M route=as LinWord.wSched_layerSched (wSched_of_pairwise over
--   the zip of cword and csteps, a flatMap over the steps and the instructions): within an
--   instruction the loads of distinct parameters act on distinct control qubits, the word and
--   the unloads come later; instructions of one step act on disjoint qubits (c.disj) and
--   their control qubits are those of their anchors, distinct; steps of distinct windows are
--   ordered since every offset is below Lw w + 9. The second clause: a measurement is at the
--   offset 0 of its window, a controlled phase gate at an offset at least 1
/-- **The compiled word is an adaptive word in time steps.** -/
theorem awSched_csched [Fintype K] (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) :
    AWSched (cword c w).get (csched c w) := by
  sorry

-- SKEL unit=g10.cr_csched size=M route=as LinWord.wsize_layerSched_le: at most
--   N (8 M + L) letters, N = c.layers.flatten.length, M = card (Σ k, A k), L = Lw w; the
--   register has card ι (M + 1) qubits; a qubit q and its control qubits are used only in the
--   windows of the steps using q, so each has span at most (L + 9) (steps + waits of q) as in
--   LinWord.wspan_layerSched_le; sum_card_stepsOn_le with feet of at most Aκ + 1 qubits
/-- **The size of the compiled word in time steps**: at most `(L + 9) (M + 1) (A + 9) T`, `L` the
length of the longest word of a controlled unitary, `M` the number of parameters of all kinds,
`A` a bound on the number of qubits of a gate and `T = c.size` the number of locations of the
circuit, records free. -/
theorem awsize_csched_le [Fintype K] [DecidableEq K] [Fintype ι] (c : ACircuit κ A ι R)
    (w : ∀ k, List (RGate (κ k ⊕ A k))) {Aκ : ℕ}
    (hA : ∀ k, Fintype.card (κ k) ≤ Aκ) :
    awsize (cword c w).get (csched c w) ≤
      (Lw w + 9) * (Fintype.card (Σ k, A k) + 1) * (Aκ + 9) * c.size := by
  sorry

end CRec
