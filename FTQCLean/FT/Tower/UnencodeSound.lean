/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSoundEnd
import FTQCLean.FT.Tower.UnencodeOutput

/-!
# One step of unencoding, and the soundness of unencoding up to the logical circuit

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

It also states the soundness of unencoding in the form that holds
(`Gadgets.Unenc.IsUnencodingSoundZ`). A good encoded preparation may leave a logical error of
`Z` type on a block that acts trivially on the prepared state, such as `Z̄` on `|0̄⟩`: the input
error `v` of the frame covariance (`Gadgets.hframe_of_isFT`). It reaches the unencoded output
qubit as the final error of the logical circuit with that input, which no classical rule can
read from the record. So outside the logical failure event the residual output error is not
zero but that of the logical circuit with a `Z`-type input error, which acts trivially on the
input `|0…0⟩` (`Circ.sum_recLaw_flipIn`). `Gadgets.Unenc.IsUnencodingSound` asks for a zero
residual and fails whenever a good preparation gadget leaves such an error on an output block.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.outX`, `outZ`: the error at the output qubit of the fault-free
  decoding gadget, from an input error on its block.
* `FTQCLean.Tower.Gadgets.Unenc.trackX`, `trackZ`: the frame-aware rule of the decoding gadget:
  the tracked frame of the input propagated to the output qubit, plus the rule from the record
  corrected by the flip of that frame.
* `FTQCLean.Tower.Gadgets.Unenc.IsDecoding`: the certificate of the decoding gadget.
* `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSoundZ`: soundness up to the logical circuit with a
  `Z`-type input error.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.IsDecoding.unencode_step`: one step of unencoding.
* `FTQCLean.Tower.Gadgets.Unenc.isUnencodingSound_of_soundZ`: the zero-residual form follows
  when the `Z`-type input errors of the logical circuit do not reach its designated outputs.

**Scope restriction (unencoding semantics):** the soundness of unencoding at every level is not
proved here; the step and the block at the end of an encoded circuit are, and the decoding
gadget enters through the certificate `IsDecoding`. Recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc)

/-! ### The fault-free decoding gadget on frames -/

/-- The `X` part of the error at the output qubit of the fault-free decoding gadget, from the
error `f` on its block and error-free ancillas. -/
def outX (f : Symp G.B F2) : F2 := Symp.x (U.frag.outFrame (extendInl f) 0) U.out

/-- The `Z` part of the error at the output qubit of the fault-free decoding gadget. -/
def outZ (f : Symp G.B F2) : F2 := Symp.z (U.frag.outFrame (extendInl f) 0) U.out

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
trivial syndrome, as in `Gadgets.IsTracked`). Every field is a statement about the fault-free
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

/-! ### Soundness up to the logical circuit -/

variable (t : ℕ) (U) {Out : Type} (C₀ : Circ Out) {O : Type} [Fintype O] [DecidableEq O]
  (oq : O ↪ C₀.Q) (n : ℕ)

/-- **Soundness of unencoding up to the logical circuit** (Gottesman `1310.2984v3`, Section 6,
lines 449–502; FGL `1808.03821`, Lemma 5): for every fault path `Φ` and faults `F` on it, if no
location of `C₀` is effectively faulty after `n` level reductions, there is an input error `v` of
`Z` type of `C₀` such that, for every ideal record `s` of positive probability and every output
qubit `o` outside the bad region of `Φ`, the residual relative to the tracking rule `fr` is the
final error of `C₀` with input `v` and no fault, on the designated qubit `oq o`. Since `v` acts
trivially on the input `|0…0⟩`, the corrected output is the ideal output of `C₀` up to a
Pauli error that `C₀` carries from a trivial one. -/
def IsUnencodingSoundZ (fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2) : Prop :=
  ∀ (Φ : Finset (U.prepUnenc C₀ oq n).Loc)
    (F : (U.prepUnenc C₀ oq n).Loc → Symp (U.PQ C₀ n O) F2),
    (U.prepUnenc C₀ oq n).Adm Φ F → ¬ (G.effFaults t n C₀ (U.prepFaults C₀ oq n Φ)).Nonempty →
    ∃ v : Symp C₀.Q F2, Symp.x v = 0 ∧
      ∀ s, (U.prepUnenc C₀ oq n).recLaw s ≠ 0 →
        ∀ o ∉ (U.unencodeGadget t C₀ oq n).region Φ,
          Symp.x (U.residual C₀ oq n fr F s) o = Symp.x (C₀.frag.outFrame v 0) (oq o) ∧
            Symp.z (U.residual C₀ oq n fr F s) o = Symp.z (C₀.frag.outFrame v 0) (oq o)

/-- **The zero-residual form** of soundness follows from soundness up to the logical circuit
when no `Z`-type input error of `C₀` reaches a designated output qubit. -/
theorem isUnencodingSound_of_soundZ {fr : ((U.prepUnenc C₀ oq n).Loc → F2) → Symp O F2}
    (h : U.IsUnencodingSoundZ t C₀ oq n fr)
    (hC₀ : ∀ v : Symp C₀.Q F2, Symp.x v = 0 → ∀ o,
      Symp.x (C₀.frag.outFrame v 0) (oq o) = 0 ∧ Symp.z (C₀.frag.outFrame v 0) (oq o) = 0) :
    U.IsUnencodingSound t C₀ oq n fr := by
  intro Φ F hF hfail s hs o ho
  obtain ⟨v, hv, hres⟩ := h Φ F hF hfail
  obtain ⟨h1, h2⟩ := hres s hs o ho
  rw [h1, h2]
  exact hC₀ v hv o

end Gadgets.Unenc

end FTQCLean.Tower
