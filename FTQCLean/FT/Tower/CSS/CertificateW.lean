/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.CertificateT
import FTQCLean.FT.Tower.CSS.NumCertW

/-!
# The certificate of the gadgets of a CSS code with wide fragments

`CSS.ChecksCoreW` and `CSS.ChecksTW` are `CSS.ChecksCore` and `CSS.ChecksT` with a wide numbering
(`CSS.WNumbering`, `FTQCLean/FT/Tower/CSS/NumCertW.lean`) in place of `CSS.Numbering`: the
finite checks `chk`, `chk_ec` run the searches for every width, so the preparation and
error-correction fragments may have any number of qubits. `CSS.certificateTW` builds
`(gadgets D).CertificateT t` from them with the proofs of `CSS.certificateT`; the `64`-bit
structures are untouched.

**Scope restriction:** self-dual CSS codes, as for `CSS.gadgets`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Definitions 10.8–10.18, Sections 5.1, 6.4 and 13.1;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9.

## Main definitions

* `FTQCLean.Tower.CSS.ChecksCoreW`, `FTQCLean.Tower.CSS.ChecksTW`.
* `FTQCLean.Tower.CSS.certificateTW`: the certificate for `t` errors of the gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The part of the code-specific checks of a CSS code `C` that does not depend on the number
of corrected errors, with a wide numbering** (`CSS.WNumbering`, no bound on the number of qubits):
well-formedness of the preparation and error-correction fragments, the
logical vector, the decoders' behaviour on stabilizers and logical strings, the syndrome rules,
and the certificate of the fault-free fragments. `CSS.Checks` (`t = 1`) and `CSS.ChecksT` (any
`t`) extend it. -/
structure ChecksCoreW (D : Data) (C : CSSCode D.B) where
  /-- Well-formedness of the preparation of `|0̄⟩`. -/
  prepZeroWF : D.prepZero.PrepWF
  /-- Well-formedness of the preparation of `|+̄⟩`. -/
  prepPlusWF : D.prepPlus.PrepWF
  /-- Well-formedness of error correction. -/
  ecWF : D.ec.ECWF
  /-- The vector of the logical operators `X̄ = X^L` and `Z̄ = Z^L`. -/
  L : D.B → F2
  /-- The logical operators commute with the stabilizers. -/
  L_mem : L ∈ C.C_X.dual
  /-- The exponent of the transversal phase gate is odd. -/
  sPow_odd : (D.sPow : F2) = 1
  /-- The decoder of `Z` ignores the `X`-stabilizers. -/
  decZ_V : ∀ c ∈ C.C_X, ∀ u, D.decZ (c + u) = D.decZ u
  /-- The decoder of `X` ignores the `Z`-stabilizers. -/
  decX_V : ∀ c ∈ C.C_Z, ∀ u, D.decX (c + u) = D.decX u
  /-- The decoder of `Z` reads the logical bit of a string of the normalizer. -/
  decZ_logical : ∀ l ∈ C.C_Z.dual, D.decZ l = dotL L l
  /-- The decoder of `X` reads the logical bit of a string of the normalizer. -/
  decX_logical : ∀ l ∈ C.C_X.dual, D.decX l = dotL L l
  /-- The syndromes of the rule of the preparation of `|0̄⟩`. -/
  SZero : Type
  [addCommGroupSZero : AddCommGroup SZero]
  /-- The syndromes of the rule of the preparation of `|+̄⟩`. -/
  SPlus : Type
  [addCommGroupSPlus : AddCommGroup SPlus]
  /-- The syndromes of the rule of error correction. -/
  SEC : Type
  [addCommGroupSEC : AddCommGroup SEC]
  /-- The syndromes of the decoder of `Z`. -/
  SDecZ : Type
  [addCommGroupSDecZ : AddCommGroup SDecZ]
  /-- The syndromes of the decoder of `X`. -/
  SDecX : Type
  [addCommGroupSDecX : AddCommGroup SDecX]
  /-- The rule of the preparation of `|0̄⟩`, read through syndromes. -/
  ruleZero : SynRule (D.prepZero.Loc → F2) SZero (Symp (Fin 1 × D.B) F2)
  /-- The rule of the preparation of `|+̄⟩`, read through syndromes. -/
  rulePlus : SynRule (D.prepPlus.Loc → F2) SPlus (Symp (Fin 1 × D.B) F2)
  /-- The rule of error correction, read through syndromes. -/
  ruleEC : SynRule (D.ec.Loc → F2) SEC (Symp D.B F2)
  /-- The decoder of `Z`, read through syndromes. -/
  ruleDecZ : SynRule (D.B → F2) SDecZ F2
  /-- The decoder of `X`, read through syndromes. -/
  ruleDecX : SynRule (D.B → F2) SDecX F2
  /-- The tracked frame of the preparation of `|0̄⟩`: the propagated frame plus its rule. -/
  trackZero_eq : ∀ f r, D.trackZero f r = restrictInl (D.prepZero.outFrame (extendInl f) 0) +
    ruleZero.eval (r + D.prepZero.flipIn (extendInl f) 0)
  /-- The tracked frame of the preparation of `|+̄⟩`: the propagated frame plus its rule. -/
  trackPlus_eq : ∀ f r, D.trackPlus f r = restrictInl (D.prepPlus.outFrame (extendInl f) 0) +
    rulePlus.eval (r + D.prepPlus.flipIn (extendInl f) 0)
  /-- The tracked frame of error correction: the propagated frame plus its rule. -/
  ecTrack_eq : ∀ f r, D.ecTrack f r = restrictInl (D.ec.outFrame (extendInl f) 0) +
    ruleEC.eval (r + D.ec.flipIn (extendInl f) 0)
  /-- The decoder of `Z` is its rule. -/
  decZ_eq : ∀ u, D.decZ u = ruleDecZ.eval u
  /-- The decoder of `X` is its rule. -/
  decX_eq : ∀ u, D.decX u = ruleDecX.eval u
  /-- The logical operator `X̄ = X^L` anticommutes with `Z̄ = Z^L`. -/
  L_dot : L ⬝ᵥ L = 1
  /-- The parity checks of `C_X`, as lists of qubits. -/
  checks : List (List D.B)
  /-- The qubits of the logical parity, read on the codewords of `C_X + ⟨L⟩`. -/
  lg : List D.B
  /-- The cosets `C_X` and `L + C_X` are cut out by the parity checks and the logical parity. -/
  enc_checks : ∀ y w, y + w • L ∈ C.C_X ↔
    (∀ ch ∈ checks, (ch.map y).sum = 0) ∧ (lg.map y).sum + w = 0
  /-- The numbering of the fragments read by the finite checks. -/
  N : WNumbering D
  /-- The parities of the record of the preparation of `|0̄⟩` that its rule reads. -/
  dZero : List (List ℕ)
  /-- The parities of the record of the preparation of `|+̄⟩` that its rule reads. -/
  dPlus : List (List ℕ)
  /-- The parities of the record of error correction that its rule reads. -/
  dEC : List (List ℕ)
  /-- The syndrome of the preparation of `|0̄⟩` vanishes when the parities `dZero` do. -/
  zero_syn : ∀ t, (∀ d ∈ dZero, Tableau.sgnBit d (Tableau.posRec D.prepZero t) = 0) →
    ruleZero.syn t = 0
  /-- The additive part of the rule of `|0̄⟩` vanishes when the parities `dZero` do. -/
  zero_lin : ∀ t, (∀ d ∈ dZero, Tableau.sgnBit d (Tableau.posRec D.prepZero t) = 0) →
    ruleZero.lin t = 0
  /-- The syndrome of the preparation of `|+̄⟩` vanishes when the parities `dPlus` do. -/
  plus_syn : ∀ t, (∀ d ∈ dPlus, Tableau.sgnBit d (Tableau.posRec D.prepPlus t) = 0) →
    rulePlus.syn t = 0
  /-- The additive part of the rule of `|+̄⟩` vanishes when the parities `dPlus` do. -/
  plus_lin : ∀ t, (∀ d ∈ dPlus, Tableau.sgnBit d (Tableau.posRec D.prepPlus t) = 0) →
    rulePlus.lin t = 0
  /-- The syndrome of error correction vanishes when the parities `dEC` do. -/
  ec_syn : ∀ t, (∀ d ∈ dEC, Tableau.sgnBit d (Tableau.posRec D.ec t) = 0) →
    ruleEC.syn t = 0
  /-- The additive part of the rule of error correction vanishes when the parities `dEC` do. -/
  ec_lin : ∀ t, (∀ d ∈ dEC, Tableau.sgnBit d (Tableau.posRec D.ec t) = 0) →
    ruleEC.lin t = 0
  /-- The syndrome of the decoder of `Z` vanishes on a word passing the parity checks. -/
  decZ_syn : ∀ u, (∀ ch ∈ checks, (ch.map u).sum = 0) → ruleDecZ.syn u = 0
  /-- The syndrome of the decoder of `X` vanishes on a word passing the parity checks. -/
  decX_syn : ∀ u, (∀ ch ∈ checks, (ch.map u).sum = 0) → ruleDecX.syn u = 0
  /-- The finite check of the gate fragment of every kind (`WNumbering.kindOK`). -/
  chk : ∀ k, N.kindOK checks lg dZero dPlus k = true
  /-- The finite check of error correction (`WNumbering.ecOK`). -/
  chk_ec : N.ecOK checks lg dEC = true

namespace ChecksCoreW

attribute [instance] addCommGroupSZero addCommGroupSPlus addCommGroupSEC addCommGroupSDecZ
  addCommGroupSDecX

variable {D : Data} {C : CSSCode D.B} (X : ChecksCoreW D C)

/-! ### Tracking -/

/-- The rule of a gate fragment: the rules of the preparations, and no rule for the transversal
gates. -/
def gateRule : (k : Kind) →
    SynRule (((gadgets D).gate k).Loc → F2) (X.SZero × X.SPlus)
      (Symp (Fin k.arity × (gadgets D).B) F2)
  | .prep0 => X.ruleZero.inl X.SPlus
  | .prepPlus => X.rulePlus.inr X.SZero
  | .wait => 0
  | .H => 0
  | .S => 0
  | .cnot => 0
  | .measZ => 0
  | .measX => 0

/-- The readout rule of a measurement fragment: the decoder read through syndromes, after the
string of outcomes. -/
def measRule : (k : Kind) → SynRule (((gadgets D).gate k).Loc → F2) (X.SDecZ × X.SDecX) F2
  | .measZ => (X.ruleDecZ.comp (D.str .measZ)).inl X.SDecX
  | .measX => (X.ruleDecX.comp (D.str .measX)).inr X.SDecZ
  | .prep0 => 0
  | .prepPlus => 0
  | .wait => 0
  | .H => 0
  | .S => 0
  | .cnot => 0

/-- The records of the gate fragments with trivial syndromes. -/
abbrev R : (k : Kind) → Set (((gadgets D).gate k).Loc → F2) :=
  (gadgets D).synRecords (S := fun _ => X.SZero × X.SPlus) (S' := fun _ => X.SDecZ × X.SDecX)
    X.gateRule X.measRule

/-- The records of error correction with trivial syndromes. -/
abbrev Rec : Set ((gadgets D).ec.Loc → F2) := (gadgets D).synRecordsEC X.ruleEC

theorem track_eq (k : Kind) (f : Symp (Fin k.arity × (gadgets D).B) F2)
    (r : ((gadgets D).gate k).Loc → F2) :
    (gadgets D).track k f r = restrictInl (((gadgets D).gate k).outFrame (extendInl f) 0) +
      (X.gateRule k).eval (r + ((gadgets D).gate k).flipIn (extendInl f) 0) := by
  cases k
  case prep0 => exact X.trackZero_eq f r
  case prepPlus => exact X.trackPlus_eq f r
  all_goals
    rw [show (X.gateRule _).eval _ = 0 from SynRule.eval_zero_rule _, add_zero]
    exact (Frag.restrictInl_columnwise_outFrame (hnd := D.nodup) (hmem := D.mem) f).symm

theorem readout_eq (k : Kind) (hk : k.IsMeas) (f : Symp (Fin k.arity × (gadgets D).B) F2)
    (r : ((gadgets D).gate k).Loc → F2) :
    (gadgets D).readout k f r =
      (X.measRule k).eval (r + ((gadgets D).gate k).flipIn (extendInl f) 0) := by
  rw [(gadgets D).readout_frame_of_decoder k (D.str k) (D.part k) (D.dec k) (meas_read D k hk)
    (meas_flip D k hk) f r]
  change D.dec k (D.str k _ + D.part k (blockFrame 0 _)) = _
  rw [blockFrame_zero, map_zero, add_zero]
  cases k <;> try exact absurd hk id
  · exact X.decZ_eq _
  · exact X.decX_eq _

/-- **The rules of the gadgets of a CSS code track Pauli frames** on the records with trivial
syndromes (`Gadgets.isTracked_synRecords`). -/
theorem tracked : (gadgets D).IsTracked X.R X.Rec :=
  (gadgets D).isTracked_synRecords (S := fun _ => X.SZero × X.SPlus)
    (S' := fun _ => X.SDecZ × X.SDecX) X.gateRule X.measRule X.ruleEC X.track_eq X.ecTrack_eq
    X.readout_eq

/-! ### The certificate of the fault-free fragments -/

theorem L_notMem : X.L ∉ C.C_X := notMem_of_dotProduct X.L_mem X.L_dot

theorem eval_eq_zero {M S N : Type*} [AddCommGroup M] [AddCommGroup S] [AddCommGroup N]
    (ρ : SynRule M S N) {m : M} (hs : ρ.syn m = 0) (hl : ρ.lin m = 0) : ρ.eval m = 0 := by
  rw [ρ.eval_of_syn_eq_zero hs, hl]

/-- The tracked frame of a preparation is `0` at a record whose listed parities vanish. -/
theorem trackPrep_zero (k : Kind) (hk : k.IsPrep) (t : (D.gate k).Loc → F2)
    (h : ∀ d ∈ Numbering.dPrep X.dZero X.dPlus k,
      Tableau.sgnBit d (Tableau.posRec (D.gate k) t) = 0) :
    (gadgets D).track k 0 t = 0 := by
  cases k <;> try exact absurd hk id
  · refine (X.trackZero_eq 0 t).trans ?_
    rw [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero]
    refine (zero_add _).trans
      ((congrArg X.ruleZero.eval (add_zero (M := D.prepZero.Loc → F2) t)).trans ?_)
    exact eval_eq_zero _ (X.zero_syn t h) (X.zero_lin t h)
  · refine (X.trackPlus_eq 0 t).trans ?_
    rw [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero]
    refine (zero_add _).trans
      ((congrArg X.rulePlus.eval (add_zero (M := D.prepPlus.Loc → F2) t)).trans ?_)
    exact eval_eq_zero _ (X.plus_syn t h) (X.plus_lin t h)

/-- The tracked frame of error correction is `0` at a record whose listed parities vanish. -/
theorem ecTrack_zero (t : D.ec.Loc → F2)
    (h : ∀ d ∈ X.dEC, Tableau.sgnBit d (Tableau.posRec D.ec t) = 0) : D.ecTrack 0 t = 0 := by
  rw [X.ecTrack_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, zero_add]
  exact eval_eq_zero _ (X.ec_syn t h) (X.ec_lin t h)

/-- The decoders read `x ⬝ L` on the normalizer. -/
theorem dec_eq (hC : C.IsSelfDual) (k : Kind) (hk : k.IsMeas) (u : D.B → F2)
    (hu : u ∈ C.C_X.dual) : D.dec k u = dotL X.L u := by
  cases k <;> try exact absurd hk id
  · exact X.decZ_logical u (hC ▸ hu)
  · exact X.decX_logical u hu

/-- **The certificate of the fault-free fragments** (`Numbering.tableauCert0`), read from the
finite checks `chk` and `chk_ec`. -/
noncomputable def cert (hC : C.IsSelfDual) : (gadgets D).TableauCert0 :=
  X.N.tableauCert0 X.enc_checks X.L_notMem hC X.L_mem X.L_dot (X.dec_eq hC) X.chk
    X.trackPrep_zero X.chk_ec X.ecTrack_zero

theorem cert_R (hC : C.IsSelfDual) (k : Kind) : (X.cert hC).R k ⊆ X.R k := by
  intro t ht
  have hp (hk : k.IsPrep) := X.N.sgnBit_eq_zero_of_detOK X.checks X.lg k _
    (X.N.kindOK_prep (X.chk k) hk).2.1 ht
  have hm (hk : k.IsMeas) := X.N.checks_str X.checks X.lg k hk (X.N.kindOK_meas (X.chk k) hk).1 ht
  cases k
  case prep0 => exact ⟨Prod.ext (X.zero_syn t (hp trivial)) rfl, fun h => absurd h id⟩
  case prepPlus => exact ⟨Prod.ext rfl (X.plus_syn t (hp trivial)), fun h => absurd h id⟩
  case measZ => exact ⟨rfl, fun _ => Prod.ext (X.decZ_syn _ (hm trivial)) rfl⟩
  case measX => exact ⟨rfl, fun _ => Prod.ext rfl (X.decX_syn _ (hm trivial))⟩
  all_goals exact ⟨rfl, fun h => absurd h id⟩

theorem cert_Rec (hC : C.IsSelfDual) : (X.cert hC).Rec ⊆ X.Rec := by
  intro t ht
  exact X.ec_syn t (X.N.sgnBit_eq_zero_of_ecDetOK X.checks X.lg _ (X.N.ecOK_parts X.chk_ec).2.1 ht)

include X in
theorem track_zero_zero (k : Kind) : (gadgets D).track k 0 0 = 0 := by
  rw [X.track_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, SynRule.eval_zero, add_zero]

end ChecksCoreW

/-- **The code-specific part of a certificate for `t` errors of the gadgets of a CSS code `C`**:
the checks of `CSS.ChecksCoreW`, the distance `2 t + 1`, the decoders correcting `t` errors, error
correction for `t` errors, and the fault sets of at most `t` locations of the preparations. -/
structure ChecksTW (D : Data) (C : CSSCode D.B) (t : ℕ) extends ChecksCoreW D C where
  /-- The code has distance at least `2 t + 1`. -/
  dist : C.toStabCode.DistGE (2 * t + 1)
  /-- The decoder of `Z` corrects `t` errors on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects `t` errors on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ t → D.decX (l + d) = D.decX l
  /-- ECRP and ECCP of error correction for `t` errors (`Frag.isFTEC_of_faultSets`,
  `Frag.isFTEC_of_sigs`). -/
  ec : (gadgets D).ecGadget.IsFTEC C.toStabCode.hat t
  /-- A set `S` of at most `t` faults of the preparation of `|0̄⟩` leaves an output that passes the
  `#S`-filter and decodes with `t` errors to the stabilizer space of `|0̄⟩`. -/
  prepZero_faultSets : ∀ S : Finset ((gadgets D).gate .prep0).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prep0).IsFaultSet S p →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) ∧
        Decodes (blockHat 1 (zeroSpace C)) t
          ((gadgets D).faultOut .prep0 (((gadgets D).gate .prep0).faultSet S p)) 0
  /-- A set `S` of at most `t` faults of the preparation of `|+̄⟩` leaves an output that passes the
  `#S`-filter and decodes with `t` errors to the stabilizer space of `|+̄⟩`. -/
  prepPlus_faultSets : ∀ S : Finset ((gadgets D).gate .prepPlus).Loc, #S ≤ t →
    ∀ p, ((gadgets D).gate .prepPlus).IsFaultSet S p →
      PassesFilter (blockHat 1 C.toStabCode.hat) #S
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) ∧
        Decodes (blockHat 1 (plusSpace C)) t
          ((gadgets D).faultOut .prepPlus (((gadgets D).gate .prepPlus).faultSet S p)) 0

namespace ChecksTW

variable {D : Data} {C : CSSCode D.B} {t : ℕ} (X : ChecksTW D C t)

include X in
/-- **PPP and PCP of the preparations for `t` errors** with the targets `CSS.prepT C`, from their
fault sets (`Gadgets.isPPP_PCP_of_faultSets`). -/
theorem prep (k : Kind) (hk : k.IsPrep) :
    ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) t ∧
      ((gadgets D).prepGadget k).IsPCP (prepT C k) t := by
  cases k
  case prep0 => exact (gadgets D).isPPP_PCP_of_faultSets _ _ _ t X.prepZero_faultSets
  case prepPlus => exact (gadgets D).isPPP_PCP_of_faultSets _ _ _ t X.prepPlus_faultSets
  all_goals exact absurd hk id

end ChecksTW

/-- **The certificate for `t` errors of the gadgets of a self-dual CSS code** (Gottesman,
Theorem 10.4 with Sections 5.1, 6.4 and 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§9): every field on the transversal gates, the measurements, the logical action, tracking and the
preparations is proved generically, for every `t`; the rest comes from the code-specific checks.

**Scope restriction:** self-dual CSS codes. -/
noncomputable def certificateTW {D : Data} {C : CSSCode D.B} {t : ℕ} (hC : C.IsSelfDual)
    (X : ChecksTW D C t) : (gadgets D).CertificateT t where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := prepT C
  lx := lxOf X.L
  lz := lzOf X.L
  R := X.R
  Rec := X.Rec
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  iso := C.toStabCode.hat_le_dual
  dist := StabCode.distGE_iff_frame.1 X.dist
  ec := X.ec
  gate_transversal := gate_transversal D
  gate_track := gate_track D
  gate_action := gate_action D
  w_V k _ _ e he j := colAct_mem_hat C hC D.sPow k e he j
  w_dual k _ _ e he j := colAct_mem_dual_hat C hC D.sPow k e he j
  prep := X.prep
  str := D.str
  part := D.part
  dec := D.dec
  meas_read := meas_read D
  meas_flip := meas_flip D
  part_le k _ := part_le D k
  dec_V k hk := dec_V D C k hk X.decZ_V X.decX_V
  dec_dual k hk := dec_dualT k hk X.decZ_dual X.decX_dual
  meas_single := meas_single D
  frameLogical := isFrameLogical hC X.L X.L_mem X.sPow_odd X.decZ_logical X.decX_logical
  tracked := X.tracked
  cert := X.cert hC
  cert_R := X.cert_R hC
  cert_Rec := X.cert_Rec hC

end CSS

end FTQCLean.Tower
