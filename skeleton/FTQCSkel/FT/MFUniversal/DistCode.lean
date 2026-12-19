/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistInj
import FTQCSkel.FT.MFUniversal.FragGad

/-!
# A magic state factory without measurement (Sections 13.5, 15.3.1)

Gottesman, Section 13.5 (magic state distillation) and Section 15.3.1 (pp. 288–291: without
measurement the decisions of a protocol are taken by a classical reversible circuit on the
records, and corrections are gates controlled by bits).

The factory of this file makes one magic state `T|+⟩` from fifteen, with the 15-qubit
punctured Reed–Muller code `[[15, 1, 3]]`, on which the transversal `T` is the logical `T†`:

* fifteen qubits are prepared in `|0⟩` and encoded in the logical `|+⟩` by Hadamard gates on
  five of them and `CNOT`s;
* the gate `T` is applied to each of the fifteen qubits by a magic state injection without
  measurement, each consuming one magic state;
* the encoding `CNOT`s are undone: the logical qubit is on the qubit `2`, the four generators
  of the `X` stabilizer on the qubits `0, 1, 3, 7`, which Hadamard gates turn into the syndrome
  of the phase errors, copied onto four bits;
* the decision is a `Z` on the output qubit controlled by the four bits (applied when the
  syndrome is not zero: every single phase error flips the logical qubit), and a phase gate
  turns `T†|+⟩` into `T|+⟩`.

Nothing is measured and nothing is discarded: one wrong magic state among the fifteen is
corrected (`MFGad.listProds_facL`, in `FTQCSkel.FT.MFUniversal.DistFac`).

## Main definitions

* `MFGad.FW`: the wires of a factory; `MFGad.FW.out`: its output qubit.
* `MFGad.facL`: the locations of the factory; `MFGad.facK = 193` their number.
* `MFGad.tSlots`: the positions of the fifteen preparations of magic states.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.5, Section 15.3.1 (pp. 286–291).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- **The wires of a magic state factory**: the fifteen qubits `q i` of the code, the
fifteen qubits `m i` of the magic states, the fifteen bits `c i` of the injections and the
four bits `s k` of the syndrome. -/
inductive FW
  /-- A qubit of the code. -/
  | q (i : Fin 15)
  /-- The qubit of a magic state. -/
  | m (i : Fin 15)
  /-- The bit of an injection. -/
  | c (i : Fin 15)
  /-- A bit of the syndrome. -/
  | s (k : Fin 4)
  deriving DecidableEq, Fintype

/-- The bits among the wires of a factory. -/
def FW.isBit : FW → Bool
  | FW.q _ => false
  | FW.m _ => false
  | FW.c _ => true
  | FW.s _ => true

/-- **The output qubit of a factory**: the qubit `2` of the code. -/
def FW.out : FW := FW.q 2

/-- **The columns of the check matrix**: the qubit `i` of the code has the column `i + 1` in
binary, so that the fifteen columns are the nonzero vectors of four bits. -/
def rmH (i : Fin 15) (k : Fin 4) : Bool := (i.val + 1).testBit k.val

/-- The qubit of the code that holds the generator `k` of the `X` stabilizer after decoding:
the qubits `0, 1, 3, 7`, whose columns are the unit vectors. -/
def synQ (k : Fin 4) : Fin 15 := ![0, 1, 3, 7] k

/-- The qubits of the code on which the encoder acts by Hadamard gates. -/
def infoQ : List (Fin 15) := [0, 1, 3, 7, 2]

/-- The `CNOT`s from the stabilizer qubits onto the ten other qubits of the code. -/
def rmStA : List (WLoc FW) :=
  (List.finRange 15).flatMap fun i =>
    if i ∈ infoQ then [] else
      (List.finRange 4).filterMap fun k =>
        if rmH i k then some (WLoc.cnot (FW.q (synQ k)) (FW.q i)) else none

/-- The `CNOT`s from the logical qubit onto the fourteen other qubits of the code. -/
def rmStB : List (WLoc FW) :=
  (List.finRange 15).filterMap fun i =>
    if i = 2 then none else some (WLoc.cnot (FW.q 2) (FW.q i))

/-- The `CNOT`s from the first two stabilizer qubits onto the logical qubit. -/
def rmStC : List (WLoc FW) :=
  [WLoc.cnot (FW.q 0) (FW.q 2), WLoc.cnot (FW.q 1) (FW.q 2)]

/-- **The encoder of the logical `|+⟩`** of the 15-qubit code. -/
noncomputable def rmEnc : List (WLoc FW) :=
  (List.finRange 15).map (fun i => prep0 (FW.q i)) ++ infoQ.map (fun i => WLoc.had (FW.q i)) ++
    rmStA ++ rmStB ++ rmStC

/-- **The transversal `T`**: an injection without measurement on each qubit of the code. -/
noncomputable def rmT : List (WLoc FW) :=
  (List.finRange 15).flatMap fun i => tInjL (FW.q i) (FW.m i) (FW.c i)

/-- **The decoder**: the `CNOT`s of the encoder in the reverse order of the stages. -/
def rmDec : List (WLoc FW) :=
  rmStC ++ rmStB ++ rmStA

/-- The syndrome bits. -/
def synS : Finset FW := univ.image FW.s

/-- **The reading of the syndrome and the decision**: Hadamard gates on the stabilizer
qubits, their copies onto the syndrome bits, the `Z` on the output qubit controlled by the
syndrome bits, applied when the syndrome is not zero, and the phase gate. -/
def rmSyn : List (WLoc FW) :=
  (List.finRange 4).map (fun k => WLoc.had (FW.q (synQ k))) ++
    (List.finRange 4).map (fun k => WLoc.reset (FW.s k)) ++
    (List.finRange 4).map (fun k => WLoc.copy (FW.q (synQ k)) (FW.s k)) ++
    [WLoc.cpauli synS FW.out (fun _ => 0) (fun l => if ∀ k, l.val (FW.s k) = 0 then 0 else 1),
      phaseL FW.out]

/-- **The locations of the magic state factory** (Gottesman, Sections 13.5, 15.3.1). -/
noncomputable def facL : List (WLoc FW) :=
  rmEnc ++ rmT ++ rmDec ++ rmSyn

/-- **The number of locations of the factory.** -/
def facK : ℕ := 193

instance : NeZero facK := ⟨by decide⟩

/-- **The positions of the preparations of the magic states** in the factory. -/
def tSlots : Finset (Fin facK) :=
  univ.filter fun s => ∃ i : Fin 15, s.val = 62 + 5 * i.val

theorem card_tSlots : #tSlots = 15 := by
  decide

/-- **The weights of the code words**: a word of the classical code spanned by the rows of
the check matrix and the all-ones word has a weight divisible by `8` if the all-ones word does
not occur in it, and congruent to `7` modulo `8` if it does. Hence the transversal `T` is the
logical `T†`. -/
theorem card_rmWord_mod (u₀ : Bool) (u : Fin 4 → Bool) :
    #(univ.filter fun i : Fin 15 =>
      (u₀ ^^ (univ.filter fun k => u k && rmH i k).card % 2 == 1) = true) % 8 =
      if u₀ then 7 else 0 := by
  revert u₀ u
  decide

/-- The factory has `193` locations: `62` of the encoder, `75` of the injections, `42` of
the decoder and `14` of the syndrome and the decision. -/
theorem length_facL : facL.length = facK := by
  have h1 : rmStA.length = 26 := by decide
  have h2 : rmStB.length = 14 := by decide
  simp only [facL, rmEnc, rmT, rmDec, rmSyn, List.length_append, List.length_map,
    List.length_finRange, infoQ, List.length_cons, List.length_nil, List.length_flatMap,
    length_tInjL, h1, h2, rmStC]
  simp [facK]

-- SKEL unit=g15.md_code size=S route=getD through the appends; the encoder has 62 locations
/-- The preparation of the magic state `i` is at the position `62 + 5 i` of the factory. -/
theorem facL_getD_tSlot (i : Fin 15) :
    facL.getD (62 + 5 * i.val) (WLoc.idle ∅) = prepT (FW.m i) := by
  sorry

-- SKEL unit=g15.md_code size=M route=case on the part of the list; not_isPrep0_prepT for the prep0
/-- The other locations of the factory are not preparations of magic states. -/
theorem facL_getD_notMem_tFr {l : ℕ} (hl : ∀ i : Fin 15, l ≠ 62 + 5 * i.val) :
    facL.getD l (WLoc.idle ∅) ∉ (tFr : Set (WLoc FW)) := by
  sorry

-- SKEL unit=g15.md_code size=M route=membership in the five parts; mem_mfDomT_of_mem_injT
/-- **The locations of the factory have gadgets in the table with magic states.** -/
theorem facL_mem_mfDomT {k : WLoc FW} (hk : k ∈ facL) : k ∈ mfDomT FW.isBit := by
  sorry

-- SKEL unit=g15.md_code size=M route=copyFresh_tInjL in the injections; the four resets in rmSyn
/-- **Every copy of the factory writes onto a bit reset before it** and not touched since. -/
theorem copyFresh_facL : CopyFresh facL := by
  sorry

-- SKEL unit=g15.md_code size=S route=the controlled Z acts on five wires, the others on at most two
/-- The locations of the factory act on at most five wires. -/
theorem card_supp_facL_le {k : WLoc FW} (hk : k ∈ facL) : k.supp.card ≤ 5 := by
  sorry

end MFGad

end HilbertMB
