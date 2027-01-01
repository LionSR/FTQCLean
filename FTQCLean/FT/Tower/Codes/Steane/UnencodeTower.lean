/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.UnencodeDecoding

/-!
# The unencoding tower of the Steane code

The decoding gadget `Steane.steaneUnenc` with the logical gadgets of the certificate of the
Steane gadgets satisfies the record certificate `Gadgets.Unenc.SupportedIn` for the records of
zero syndrome (`Steane.steaneUnenc_supportedIn`; Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 441–502; FGL `arXiv:1808.03821`, Lemma 5). With these logical gadgets
(`Steane.steaneLogical`) every certificate of the Steane tower of preparation and unencoding with
storage steps is discharged (`FT/Tower/Codes/Steane/WaitTower.lean`).

The record certificate is checked on a tableau: the stabilizer of the encoded input (the checks
of the block, the logical operators times the reference qubit, and `Z` on the ancilla) is run
through the fragment by the mirrored tableau simulation, and each of the six measured outcomes
is a detector (`Reflect.sgnBit_eq_zero_of_detCheck`), so the detector-consistent records have
zero syndrome; `Gadgets.Unenc.SupportedIn.of_detRecords` concludes.

## Main statements

* `FTQCLean.Tower.Steane.steaneUnenc_supportedIn`,
  `FTQCLean.Tower.Steane.steaneLogical_supportedIn`: the record certificate.
* `FTQCLean.Tower.Steane.card_steaneUnenc_loc`: the decoding gadget has `20` locations.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect _root_.FTQCLean.Tower.Tableau

/-! ### The tableau of the encoded input -/

/-- The numbering of the qubits of the decoding fragment and the reference qubit. -/
def numUR : Num ((Fin 7 ⊕ Unit) ⊕ Unit) :=
  Num.sum numU Num.unit 8 fun q => by rcases q with b | a <;> simp [numU]; omega

theorem enum_numUR : Enum numUR (List.range 9) :=
  enum_range numUR 9 (by decide +kernel) (by decide +kernel)

/-- The stabilizer of the encoded input of the decoding fragment, as masks: the stabilizer of the
encoded block with its reference qubit, and `Z` on the ancilla. -/
def decS0 : List MP :=
  CSS.Numbering.stabM (D := steaneData) stChecks stLg numUR (fun b => .inl (.inl b)) (.inr ()) ++
    [CSS.Numbering.zMq numUR (.inl (.inr ()))]

/-- The checks of the encoded input of the decoding fragment. -/
def decHIn : List ℕ :=
  encH numUR (fun (_ : Unit) (b : Fin 7) => (.inl b : Fin 7 ⊕ Unit)) Sum.inr stChecks stLg [()]
    [()]

theorem decS0_indOK : (decS0.all fun m => indCheck (List.range 9) decHIn m (indSearch decHIn m)) =
    true := by
  decide +kernel

/-- The mirrored run of the decoding fragment from the stabilizer of its encoded input. -/
def decRun : List MP := runM (List.range 9) decOps 0 decS0

/-- The check that the outcomes at the positions `14, …, 19` are detectors. -/
theorem decDet_check : ([14, 15, 16, 17, 18, 19] : List ℕ).all (fun m =>
    detCheck (List.range 9) decRun [m] (detSearch decRun [m])) = true := by
  decide +kernel

/-- The encoded input of the decoding fragment with frame `0`. -/
noncomputable abbrev decIn0 : Matrix (Fin 7 ⊕ Unit → F2) (Unit → F2) ℂ :=
  Noiseless.encLoc (fun (_ : Unit) (b : Fin 7) => (.inl b : Fin 7 ⊕ Unit)) Sum.inr
    (fun _ => CSS.enc Steane713.css 1 0)

theorem vec_inEnc :
    Tableau.vec decIn0 =
      kerInd numUR decHIn (CSS.encNorm Steane713.css) := by
  rw [decIn0, CSS.enc_zero]
  have h := vec_encLoc_eq_kerInd numUR (fun (_ : Unit) (b : Fin 7) => (.inl b : Fin 7 ⊕ Unit))
    Sum.inr (CSS.encV Steane713.css 1) stChecks stLg (CSS.encNorm Steane713.css)
    (CSS.encV_eq_ite stChecks stLg enc_checks) [()] (fun _ => List.mem_singleton_self _) [()]
    (fun _ => List.mem_singleton_self _)
  rw [Fintype.card_unit, pow_one] at h
  exact h

theorem fixes_decS0 : ∀ e ∈ decS0.map (decP numUR), ∀ τ,
    e.Fixes τ (Tableau.vec decIn0) := by
  rw [vec_inEnc]
  exact fixes_of_all numUR enum_numUR decHIn _ decS0 decS0_indOK

/-- **The detector-consistent records of the decoding fragment have zero syndrome.** -/
theorem detRecords_dec_subset : detRecords decFrag Unit (decS0.map (decP numUR)) ⊆ decRU := by
  intro t ht
  have hm : ∀ m ∈ ([14, 15, 16, 17, 18, 19] : List ℕ), decRead t m = 0 := by
    intro m hm
    have h := sgnBit_eq_zero_of_detCheck numU numUR enum_numUR (fun _ => rfl) decOps
      valid_decOps decS0 ht [m] _ (List.all_eq_true.1 decDet_check m hm)
    rw [sgnBit, List.map_singleton, List.sum_singleton] at h
    exact (posRec_frag numU decOps valid_decOps t m).symm.trans h
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i
    · exact hm 14 (by simp)
    · exact hm 15 (by simp)
    · exact hm 16 (by simp)
  · fin_cases i
    · exact hm 17 (by simp)
    · exact hm 18 (by simp)
    · exact hm 19 (by simp)

/-- **The record certificate of the Steane decoding gadget** (Gottesman `1310.2984v3`,
Section 6, lines 449–502): for logical gadgets whose encoder is the encoder of the Steane code
with the Pauli frame applied, the records of the decoding gadget on encoded inputs, corrected by
the flip of the frame, have zero syndrome. -/
theorem steaneUnenc_supportedIn (H : steane.IsLogical)
    (henc : ∀ f, H.enc f = Pauli.toMatrix (GenPauli.ofSymp f) * H.enc 0)
    (h0 : H.enc 0 = CSS.enc Steane713.css 1 0) : steaneUnenc.SupportedIn H decRU :=
  Gadgets.Unenc.SupportedIn.of_detRecords (U := steaneUnenc) H henc (decS0.map (decP numUR))
    (by rw [h0]; exact fixes_decS0) detRecords_dec_subset

/-! ### The unencoding tower -/

/-- The logical gadgets of the certificate of the Steane gadgets. -/
noncomputable def steaneLogical : steane.IsLogical :=
  steaneCertificate.cert.isLogical steaneCertificate.tracked

theorem steaneLogical_supportedIn : steaneUnenc.SupportedIn steaneLogical decRU :=
  steaneUnenc_supportedIn steaneLogical steaneCertificate.cert.enc_frame rfl

/-- The decoding gadget has `20` locations. -/
theorem card_steaneUnenc_loc : Fintype.card steaneUnenc.frag.Loc = 20 := by
  change Fintype.card (Fin decOps.length) = 20
  rw [Fintype.card_fin, length_decOps]

end FTQCLean.Tower.Steane
