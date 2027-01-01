/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Threshold
import FTQCLean.FT.Tower.Unencode.Criteria
import FTQCLean.FT.Tower.Gadgets.WellFormedTransversal

/-!
# A decoding gadget for the Steane code

The unencoding tower (`Gadgets.Unenc`) decodes every block of the concatenated code to one
physical qubit by a decoding gadget (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502
and Figure `fig:FTprep`: the decoding is the inverse `E⁻¹` of the encoding circuit `E`). This
file gives such a gadget for the Steane gadgets `Steane.steane`, on the block (qubits `0, …, 6`)
and one ancilla (qubit `7`), in this order (20 locations):

1. prepare the ancilla `7` in `|0⟩`;
2. apply the inverse of the encoder `E` of the Steane code whose logical input is qubit `4`: the
   `CNOT`s of the encoder of `|0̄⟩` (`Steane.encPairs`) in reverse order, then `CNOT(4 → 2)` and
   `CNOT(4 → 1)`. The encoder `E` runs `CNOT(4 → 1)`, `CNOT(4 → 2)` on `|w⟩` at `4` and `|0⟩`
   at `1`, `2`, then the encoder of `|0̄⟩` (`|+⟩` on `3`, `5`, `6`, `|0⟩` on `0`, `1`, `2`); it
   maps `|w⟩` to the encoded `|w̄⟩`, since the support `{1, 2, 4}` is a representative of the
   logical `X̄`;
3. move the logical qubit from `4` to the ancilla: `CNOT(4 → 7)`, `CNOT(7 → 4)`;
4. measure `0`, `1`, `2` in the `Z` basis and `3`, `5`, `6` in the `X` basis: without errors
   the outcomes are `0`, since `E` starts these qubits in `|0⟩` and `|+⟩`, and with errors they
   are the `X` and the `Z` syndromes of the input block.

The classical rule corrects the output qubit by the majority rule `Steane.decKap` on each
syndrome: a single error of the block that reaches the output qubit is the one whose syndrome has
exactly two bits set.

**Our choice.** Gottesman fixes the decoding only as `E⁻¹` and leaves the encoder `E` and the
handling of errors in the decoded block open; the encoder `E` (with input qubit `4`), the
transfer of the logical qubit to a fresh ancilla (the decoding gadget may not prepare a qubit of
its input block), and the syndrome measurements with the majority rule are our choices.

## Main definitions

* `FTQCLean.Tower.Steane.decOps`, `FTQCLean.Tower.Steane.decFrag`: the decoding fragment.
* `FTQCLean.Tower.Steane.steaneUnenc`: the decoding gadget for the Steane gadgets.

## Main statements

* `FTQCLean.Tower.Steane.steaneUnenc_isWellFormed`: it is well formed.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The instruction list -/

/-- The decoding fragment as a list of instructions (Gottesman `1310.2984v3`, Section 6,
lines 449–502; the circuit is our choice, see the module docstring). -/
def decOps : List RawOp :=
  [⟨.prep0, 7, 7⟩] ++ (encPairs.reverse.map fun p => ⟨.cnot, p.1, p.2⟩) ++
    [⟨.cnot, 4, 2⟩, ⟨.cnot, 4, 1⟩, ⟨.cnot, 4, 7⟩, ⟨.cnot, 7, 4⟩] ++
    [⟨.measZ, 0, 0⟩, ⟨.measZ, 1, 1⟩, ⟨.measZ, 2, 2⟩, ⟨.measX, 3, 3⟩, ⟨.measX, 5, 5⟩,
      ⟨.measX, 6, 6⟩]

theorem length_decOps : decOps.length = 20 := by decide +kernel

/-- The numbering of the qubits of the decoding fragment: the block, then the ancilla. -/
def numU : Num (Fin 7 ⊕ Unit) where
  ι q := match q with
    | .inl b => b.val
    | .inr _ => 7
  dq n := if h : n < 7 then .inl ⟨n, h⟩ else .inr ()
  dq_ι q := by
    rcases q with b | a
    · simp [b.isLt]
    · simp

theorem valid_decOps : ∀ o ∈ decOps, numU.Valid o := by
  have : decOps.all (fun o => decide (numU.Valid o)) = true := by decide +kernel
  simpa using this

/-- The decoding fragment. -/
def decFrag : Frag (Fin 7 ⊕ Unit) := numU.frag decOps valid_decOps

/-- **The decoding gadget for the Steane gadgets** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): the fragment `Steane.decFrag` on the block and one ancilla, the inverse of an
encoder followed by syndrome measurements, with the ancilla as output. -/
def steaneUnenc : steane.Unenc where
  UAnc := Unit
  frag := decFrag
  out := ()

/-! ### Well-formedness -/

theorem dec_anc : decFrag.QubitWF (.inr ()) := by
  rw [Frag.qubitWF_iff_touching]; unfold Kind.MayPrecede; decide +kernel

theorem dec_block_not_prep (y : decFrag.Loc) (b : Fin 7) :
    .inl b ∈ (decFrag.op y).support → ¬ (decFrag.op y).kind.IsPrep := by
  revert y b; decide +kernel

theorem dec_block_pairwise (b : Fin 7) : decFrag.order.Pairwise fun y y' =>
    .inl b ∈ (decFrag.op y).support → .inl b ∈ (decFrag.op y').support →
      Kind.MayPrecede (decFrag.op y).kind (decFrag.op y').kind := by
  rw [Frag.pairwise_iff_touching]; unfold Kind.MayPrecede; revert b; decide +kernel

theorem dec_out_mem : ∃ y, .inr () ∈ (decFrag.op y).support := by decide +kernel

theorem dec_out_not_meas (y : decFrag.Loc) : .inr () ∈ (decFrag.op y).support →
    ¬ (decFrag.op y).kind.IsMeas := by
  revert y; decide +kernel

/-- **The decoding gadget is well formed.** -/
theorem steaneUnenc_isWellFormed : steaneUnenc.IsWellFormed where
  anc _ := dec_anc
  block_not_prep := dec_block_not_prep
  block_pairwise := dec_block_pairwise
  out_mem := dec_out_mem
  out_not_meas := dec_out_not_meas

end FTQCLean.Tower.Steane
