/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.UnencodeDecoding

/-!
# The unencoding tower of the Steane code

The decoding gadget `Steane.steaneUnenc` with the logical gadgets of the certificate of the
Steane gadgets satisfies the record certificate `Gadgets.Unenc.SupportedIn` for the records of
zero syndrome (`Steane.steaneUnenc_supportedIn`), and the unencoding tower of the Steane gadgets
yields ancilla pairs satisfying `AncillaQuality` (Gottesman, `arXiv:1310.2984v3`, Section 6,
lines 441–502; FGL `arXiv:1808.03821`, Lemma 5): `Steane.steane_ancillaQuality_lev`, the
instance of `Gadgets.Unenc.ancillaQuality_lev_of_base` in which every certificate is
discharged, so that only the hypotheses on the logical circuit and the probabilistic hypotheses
remain.

The record certificate is checked on a tableau: the stabilizer of the encoded input (the checks
of the block, the logical operators times the reference qubit, and `Z` on the ancilla) is run
through the fragment by the mirrored tableau simulation, and each of the six measured outcomes
is a detector (`Reflect.sgnBit_eq_zero_of_detCheck`), so the detector-consistent records have
zero syndrome; `Gadgets.Unenc.SupportedIn.of_detRecords` concludes.

## Main statements

* `FTQCLean.Tower.Steane.steaneUnenc_supportedIn`: the record certificate.
* `FTQCLean.Tower.Steane.steane_ancillaQuality_lev`: `AncillaQuality` for the Steane tower.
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
    (fun _ => CSS.enc Steane713.css ones 0)

theorem vec_inEnc :
    Tableau.vec decIn0 =
      kerInd numUR decHIn (CSS.encNorm Steane713.css) := by
  rw [decIn0, CSS.enc_zero]
  have h := vec_encLoc_eq_kerInd numUR (fun (_ : Unit) (b : Fin 7) => (.inl b : Fin 7 ⊕ Unit))
    Sum.inr (CSS.encV Steane713.css ones) stChecks stLg (CSS.encNorm Steane713.css)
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
    (h0 : H.enc 0 = CSS.enc Steane713.css ones 0) : steaneUnenc.SupportedIn H decRU :=
  Gadgets.Unenc.SupportedIn.of_detRecords (U := steaneUnenc) H henc (decS0.map (decP numUR))
    (by rw [h0]; exact fixes_decS0) detRecords_dec_subset

/-! ### The unencoding tower -/

/-- The logical gadgets of the certificate of the Steane gadgets. -/
noncomputable def steaneLogical : steane.IsLogical :=
  steaneCertificate.cert.isLogical steaneCertificate.tracked

theorem steaneLogical_supportedIn : steaneUnenc.SupportedIn steaneLogical decRU :=
  steaneUnenc_supportedIn steaneLogical steaneCertificate.cert.enc_frame rfl

open Classical in
/-- **Ancilla pairs prepared and unencoded in the Steane tower satisfy `AncillaQuality`**
(link 7 of the constant-overhead chain; Gottesman `1310.2984v3`, Section 6, lines 441–502; FGL
`1808.03821`, Lemma 5): `Gadgets.Unenc.ancillaQuality_lev_of_base` for the Steane gadgets
(`t = 1`), the decoding gadget `Steane.steaneUnenc` with its majority rules, and the logical
gadgets of the certificate of the Steane gadgets. Every certificate is discharged; the remaining
hypotheses are those on the logical circuit `X` (well formed, every output qubit acted on and
never measured), the hypothesis `h0` on its `Z`-type input errors (full Pauli errors on the two
output blocks, read as a pair of Pauli errors by `CircuitMemory.pairSymp`), and the probabilistic
hypotheses. The ancilla error is supported on both sectors of the unencoded region, at rate
`√(2 · 20 · p)`. -/
theorem steane_ancillaQuality_lev {Out Q : Type} [Fintype Q] [DecidableEq Q]
    {X : OutCirc Out (Q ⊕ Q)} (hX : X.circ.frag.WellFormed)
    (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) {Sp : Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      CircuitMemory.pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (steaneUnenc.lev X n).circ.Loc}
    {F : Ω → (steaneUnenc.lev X n).circ.Loc → Symp (steaneUnenc.lev X n).circ.Q F2}
    {s : Ω → (steaneUnenc.lev X n).circ.Loc → F2}
    (hadm : ∀ ω, (steaneUnenc.lev X n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (steaneUnenc.lev X n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ}
    (hp : 0 ≤ p) (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) (hp1 : 2 * Fintype.card steaneUnenc.frag.Loc * p ≤ 1) :
    CircuitMemory.AncillaQuality μ Sp
      (fun ω => CircuitMemory.pairSymp ((steaneUnenc.lev X n).residual
        (steaneUnenc.frLev X decTrX decTrZ n) (F ω) (s ω)))
      (fun ω => CircuitMemory.pairRegion ((steaneUnenc.unencodeGadget 1 X n).region (Φ ω)))
      (Real.sqrt (2 * Fintype.card steaneUnenc.frag.Loc * p))
      (Fintype.card X.circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1))) :=
  steaneUnenc.ancillaQuality_lev_of_base 1 steaneCertificate.isFT steaneCertificate.dist
    steaneCertificate.frameLogical steaneCertificate.tracked steaneUnenc_isDecoding
    steaneCertificate.wellFormed steaneUnenc_isWellFormed hX hXout steaneLogical
    (steaneCertificate.cert.supportedIn_of steaneCertificate.tracked steaneCertificate.R
      steaneCertificate.Rec steaneCertificate.cert_R steaneCertificate.cert_Rec)
    steaneLogical_supportedIn hmeas n h0 hμ0 hadm hs0 hp hΦ le_rfl hc hp1

/-- The decoding gadget has `20` locations. -/
theorem card_steaneUnenc_loc : Fintype.card steaneUnenc.frag.Loc = 20 := by
  change Fintype.card (Fin decOps.length) = 20
  rw [Fintype.card_fin, length_decOps]

end FTQCLean.Tower.Steane
