/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.SoundEnd
import FTQCLean.FT.Tower.Unencode
import FTQCLean.FT.Tower.Unencode.ZInputFault

/-!
# One step of unencoding

The output qubit of a decoding gadget for one block (`Gadgets.Unenc`) is correct when its input
block is within the correction radius of a logical frame (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, the decoding of a
block to the physical level). This file states that property of the gadget as a certificate
(`Gadgets.Unenc.IsDecoding`), a finite statement about the fault-free gadget on the frames of
one block and its classical rule, and proves the step of unencoding it gives: the output error,
corrected by the frame-aware rule applied to the noisy and the ideal records, is the logical
frame of the effective input frame (`Gadgets.Unenc.IsDecoding.unencode_step`). The input of the
step is the block at the end of an encoded circuit, which `Gadgets.exists_decodes_effAfter_end`
controls.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.outX`, `outZ`: the error at the output qubit of the fault-free
  decoding gadget, from an input error on its block.
* `FTQCLean.Tower.Gadgets.Unenc.trackX`, `trackZ`: the frame-aware rule of the decoding gadget:
  the tracked frame of the input propagated to the output qubit, plus the rule from the record
  corrected by the flip of that frame.
* `FTQCLean.Tower.Gadgets.Unenc.IsDecoding`: the certificate of the decoding gadget.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.IsDecoding.unencode_step`: one step of unencoding.

**Scope restriction (unencoding semantics):** the decoding gadget enters through the certificate
`IsDecoding`, which is not derived from the gadget here. Recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc)

/-! ### The fault-free decoding gadget on frames -/

/-- The `X` part of the error at the output qubit of the fault-free decoding gadget, from the
error `f` on its block and error-free ancillas. -/
def outX (f : Symp G.B F2) : F2 := Symp.x (U.frag.outFrame (extendInl f) 0) (.inr U.out)

/-- The `Z` part of the error at the output qubit of the fault-free decoding gadget. -/
def outZ (f : Symp G.B F2) : F2 := Symp.z (U.frag.outFrame (extendInl f) 0) (.inr U.out)

theorem outX_add (f f' : Symp G.B F2) : U.outX (f + f') = U.outX f + U.outX f' := by
  rw [outX, outX, outX, extendInl_add, ← add_zero (0 : U.frag.Loc → Symp (G.B ⊕ U.UAnc) F2),
    U.frag.outFrame_add]
  rfl

theorem outZ_add (f f' : Symp G.B F2) : U.outZ (f + f') = U.outZ f + U.outZ f' := by
  rw [outZ, outZ, outZ, extendInl_add, ← add_zero (0 : U.frag.Loc → Symp (G.B ⊕ U.UAnc) F2),
    U.frag.outFrame_add]
  rfl

/-- **The frame-aware rule of the decoding gadget** (`X` part): from the tracked frame `f` of the
input block and the record `r` of the gadget, the frame `f` propagated to the output qubit plus
the rule `trX` on the record corrected by the flip of `f` (the shape of `Gadgets.IsTracked`). -/
def trackX (trX : (U.frag.Loc → F2) → F2) (f : Symp G.B F2) (r : U.frag.Loc → F2) : F2 :=
  U.outX f + trX (r + U.frag.flipIn (extendInl f) 0)

/-- The frame-aware rule of the decoding gadget, `Z` part. -/
def trackZ (trZ : (U.frag.Loc → F2) → F2) (f : Symp G.B F2) (r : U.frag.Loc → F2) : F2 :=
  U.outZ f + trZ (r + U.frag.flipIn (extendInl f) 0)

/-- **The certificate of a decoding gadget** for a code with stabilizer space `V` and logical
coordinates `lx`, `lz`, correcting `t` errors (Gottesman `1310.2984v3`, Section 6; AGP
`quant-ph/0504218`, the decoding of a block to the physical level). Without faults, on an input
error `e` within `t` errors of a logical frame `l`, the error at the output qubit corrected by the
rules `trX`, `trZ` on the flip is the logical frame `(lx l, lz l)`; the rules are additive at the
records of `RU` (for a rule that is linear up to a function of the syndrome, the records with
trivial syndrome, as in `Gadgets.IsTracked`); and a `Z` error on the input of an ancilla, a
no-op on the fresh `|0⟩` (Gottesman `1310.2984v3`, Section 6, lines 449–502), has no effect on the
corrected output. Every field is a statement about the fault-free
gadget on the finitely many frames of one block. -/
structure IsDecoding (V : Submodule F2 (Symp G.B F2)) (t : ℕ) (lx lz : Symp G.B F2 →ₗ[F2] F2)
    (trX trZ : (U.frag.Loc → F2) → F2) (RU : Set (U.frag.Loc → F2)) : Prop where
  /-- The `X` part of the corrected output is the logical `X` coordinate. -/
  correctX : ∀ e l, l ∈ Symp.dual V → Decodes V t e l →
    U.outX e + trX (U.frag.flipIn (extendInl e) 0) = lx l
  /-- The `Z` part of the corrected output is the logical `Z` coordinate. -/
  correctZ : ∀ e l, l ∈ Symp.dual V → Decodes V t e l →
    U.outZ e + trZ (U.frag.flipIn (extendInl e) 0) = lz l
  /-- The `X` rule is additive at the records of `RU`. -/
  trX_add : ∀ s₀ ∈ RU, ∀ δ, trX (s₀ + δ) = trX s₀ + trX δ
  /-- The `Z` rule is additive at the records of `RU`. -/
  trZ_add : ∀ s₀ ∈ RU, ∀ δ, trZ (s₀ + δ) = trZ s₀ + trZ δ
  /-- A `Z` error on the input of an ancilla is undone by the `X` rule: the ancilla starts in
  `|0⟩`, which `Z` fixes, so the `X` part of its propagated effect on the output qubit plus the
  `X` rule on the flip it causes is zero (Gottesman `1310.2984v3`, Section 6, lines 449–502). -/
  ancX : ∀ a : U.UAnc, Symp.x (U.frag.outFrame (Symp.eZ (.inr a)) 0) (.inr U.out) +
    trX (U.frag.flipIn (Symp.eZ (.inr a)) 0) = 0
  /-- A `Z` error on the input of an ancilla is undone by the `Z` rule. -/
  ancZ : ∀ a : U.UAnc, Symp.z (U.frag.outFrame (Symp.eZ (.inr a)) 0) (.inr U.out) +
    trZ (U.frag.flipIn (Symp.eZ (.inr a)) 0) = 0

variable {U}

/-- **One step of unencoding** (Gottesman `1310.2984v3`, Section 6, lines 449–502; AGP
`quant-ph/0504218`, the decoding of a block to the physical level). Let the fault-free decoding
gadget receive the physical error `p` on its block, in a run whose ideal record is `s` and whose
noisy record is therefore `s + flip p`; let `fN` and `fI` be the tracked frames of the block in
the noisy and the ideal run, with `s` corrected by the flip of `fI` in `RU`. If the effective
frame `fN + fI + p` is within `t` errors of the logical frame `l`, the output error corrected by
the frame-aware rule on the noisy record, relative to the frame-aware rule on the ideal record,
is `(lx l, lz l)`. -/
theorem IsDecoding.unencode_step {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)} (h : U.IsDecoding V t lx lz trX trZ RU)
    {fN fI p l : Symp G.B F2} (hl : l ∈ Symp.dual V) (hdec : Decodes V t (fN + fI + p) l)
    {s : U.frag.Loc → F2} (hs : s + U.frag.flipIn (extendInl fI) 0 ∈ RU) :
    U.outX p + U.trackX trX fN (s + U.frag.flipIn (extendInl p) 0) + U.trackX trX fI s = lx l ∧
      U.outZ p + U.trackZ trZ fN (s + U.frag.flipIn (extendInl p) 0) + U.trackZ trZ fI s =
        lz l := by
  have hX := U.frag.tau_add_tau trX s fN fI p 0 (h.trX_add _ hs)
  have hZ := U.frag.tau_add_tau trZ s fN fI p 0 (h.trZ_add _ hs)
  refine ⟨?_, ?_⟩
  · rw [← h.correctX _ _ hl hdec, ← hX, outX_add, outX_add, trackX, trackX]
    f2_abel
  · rw [← h.correctZ _ _ hl hdec, ← hZ, outZ_add, outZ_add, trackZ, trackZ]
    f2_abel

end Gadgets.Unenc

end FTQCLean.Tower
