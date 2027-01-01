/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.UnencodeTower
import FTQCLean.FT.Tower.Unencode.DecodeState

/-!
# The Steane decoding gadget on encoded states

The decoding gadget `Steane.steaneUnenc` has the certificate `Gadgets.Unenc.IsLogicalDecoding`
with the majority rules `Steane.decTrX`, `Steane.decTrZ` (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502): on the block encoded by the Steane encoder with a Pauli frame, every
branch of the gadget leaves the logical qubit on the output ancilla, with the Pauli operator of the
frame read from the record, and the block discarded in a junk state.

By `Gadgets.Unenc.IsLogicalDecoding.of_zero` it suffices to treat the frame `0`. There the
decoded output is fixed by `Z` on every qubit of the block and by `Z ⊗ Z` and `X ⊗ X` on the
output ancilla and the reference qubit (`Steane.decOutTm`); the last two are products of the
tableau run of the fragment from the stabilizer of its encoded input, without sign positions, and
the first are diagonal on the discarded qubits. A certificate of factorization through the decoded
output at every record (`Tableau.FactorCert`) is checked by the kernel on bit masks
(`Steane.decOut_checkCert`), and the records of a branch that does not annihilate the encoded
input have zero syndrome (`Steane.detRecords_dec_subset`), where the majority rules vanish.

## Main definitions

* `FTQCLean.Tower.Steane.decOutH`, `FTQCLean.Tower.Steane.decOutTm`: the checks and the
  stabilizer of the decoded output, as masks.

## Main statements

* `FTQCLean.Tower.Steane.vec_outEnc`: the decoded output is the indicator of the kernel of the
  checks.
* `FTQCLean.Tower.Steane.steaneUnenc_isLogicalDecoding`: the certificate of the gadget.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect _root_.FTQCLean.Tower.Tableau Gadgets.Unenc Noiseless

/-- The checks of the decoded output of the decoding fragment, with the reference qubit, as
masks: `Z` on every qubit of the block, and `Z` on the output ancilla times `Z` on the reference
qubit. -/
def decOutH : List ℕ :=
  (List.finRange 7).map (fun b => maskQ numUR [.inl (.inl b)]) ++
    [maskQ numUR [.inl (.inr ()), .inr ()]]

/-- The stabilizer of the decoded output, as masks: the checks `decOutH`, and `X` on the output
ancilla times `X` on the reference qubit. -/
def decOutTm : List MP :=
  decOutH.map (fun h => ⟨0, h, 0, []⟩) ++ [⟨maskQ numUR [.inl (.inr ()), .inr ()], 0, 0, []⟩]

theorem f2_eq_iff_add_eq_zero (a b : F2) : a = b ↔ a + b = 0 := by
  revert a b
  decide

/-- **The decoded output is the indicator of the kernel of the checks** `decOutH`. -/
theorem vec_outEnc : Tableau.vec steaneUnenc.outEnc = kerInd numUR decOutH 1 := by
  funext (u : (Fin 7 ⊕ Unit) ⊕ Unit → F2)
  have hb : ∀ b : Fin 7, decV numUR (maskQ numUR [.inl (.inl b)]) ⬝ᵥ u = u (.inl (.inl b)) :=
    fun b => (dotProduct_decV_maskQ numUR _ u).trans (by simp)
  have ho : decV numUR (maskQ numUR [.inl (.inr ()), .inr ()]) ⬝ᵥ u =
      u (.inl (.inr ())) + u (.inr ()) :=
    (dotProduct_decV_maskQ numUR _ u).trans (by simp)
  simp only [Tableau.vec, outEnc, kerInd, decOutH, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true, hb, ho]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun b _ => h1 (.inl b) Sum.inl_ne_inr,
    (f2_eq_iff_add_eq_zero _ _).1 h2⟩, fun ⟨h1, h2⟩ => ⟨fun q hq => ?_,
    (f2_eq_iff_add_eq_zero _ _).2 h2⟩⟩ rfl rfl
  rcases q with b | a
  · exact h1 b (List.mem_finRange b)
  · exact absurd rfl hq

/-- The operators of `decOutTm` fix the indicator of the kernel of `decOutH`. -/
theorem decOutTm_indOK :
    (decOutTm.all fun m => indCheck (List.range 9) decOutH m (indSearch decOutH m)) = true := by
  decide +kernel

/-- **The certificate of factorization through the decoded output**, checked on masks against
the tableau run of the decoding fragment from the stabilizer of its encoded input. -/
theorem decOut_checkCert :
    checkCert (List.range 9) (List.range 7) decRun decOutTm 0
      (search (List.range 9) (List.range 7) decRun decOutTm) = true := by
  decide +kernel

theorem junkEmb_mem_range (j : steaneUnenc.JunkQ) :
    numUR.ι (.inl (steaneUnenc.junkEmb j)) ∈ List.range 7 := by
  obtain ⟨q, hq⟩ := j
  rcases q with b | a
  · exact List.mem_range.2 b.isLt
  · exact absurd rfl hq

theorem exists_junkEmb_eq (n : ℕ) (hn : n ∈ List.range 7) :
    ∃ j : steaneUnenc.JunkQ, numUR.ι (.inl (steaneUnenc.junkEmb j)) = n :=
  ⟨⟨.inl ⟨n, List.mem_range.1 hn⟩, Sum.inl_ne_inr⟩, rfl⟩

/-- **Every branch of the decoding fragment on the encoded input of frame `0` factors through the
decoded output.** -/
theorem exists_junk_decIn0 : ∃ χ : (decFrag.Loc → F2) → (steaneUnenc.JunkQ → F2) → ℂ, ∀ t,
    decFrag.locOp t * decIn0 = junkMat steaneUnenc.junkEmb (χ t) steaneUnenc.outEnc := by
  refine exists_junk_of_cert decFrag steaneUnenc.junkEmb decIn0 (fun _ => steaneUnenc.outEnc)
    fun t _ => factorCert_of_checkCert numU numUR enum_numUR (fun _ => rfl) decOps valid_decOps
      steaneUnenc.junkEmb (List.range 7) junkEmb_mem_range exists_junkEmb_eq decS0 decOutTm
      decIn0 steaneUnenc.outEnc t (fun e he => fixes_decS0 e he _) ?_ 0 ?_ _ decOut_checkCert
  · exact fun g hg => vec_outEnc ▸ fixes_of_all numUR enum_numUR decOutH 1 decOutTm
      decOutTm_indOK g hg _
  · rw [decV_zero]
    simp [Tableau.vec, outEnc]

/-- **The Steane decoding gadget on encoded states** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): for logical gadgets whose encoder is the encoder of the Steane code with the Pauli
frame applied, `Gadgets.Unenc.IsLogicalDecoding` with the majority rules `decTrX`, `decTrZ`. -/
theorem steaneUnenc_isLogicalDecoding (H : steane.IsLogical)
    (henc : ∀ f, H.enc f = Pauli.toMatrix (GenPauli.ofSymp f) * H.enc 0)
    (h0 : H.enc 0 = CSS.enc Steane713.css 1 0) :
    steaneUnenc.IsLogicalDecoding H decTrX decTrZ := by
  obtain ⟨χ, hχ⟩ := exists_junk_decIn0
  refine IsLogicalDecoding.of_zero H henc χ (fun r => by rw [h0]; exact hχ r) fun r hr => ?_
  rw [h0] at hr
  have hR := detRecords_dec_subset
    (mem_detRecords_of_ne_zero decFrag _ decIn0 r (fun e he => fixes_decS0 e he _) hr)
  exact ⟨(congrArg decKap hR.1).trans decKap_zero, (congrArg decKap hR.2).trans decKap_zero⟩

/-- **The Steane decoding gadget on encoded states, for the logical gadgets of the certificate of
the Steane gadgets** (Gottesman `1310.2984v3`, Section 6, lines 449–502). -/
theorem steaneUnenc_isLogicalDecoding_steaneLogical :
    steaneUnenc.IsLogicalDecoding steaneLogical decTrX decTrZ :=
  steaneUnenc_isLogicalDecoding steaneLogical steaneCertificate.cert.enc_frame rfl

end FTQCLean.Tower.Steane
