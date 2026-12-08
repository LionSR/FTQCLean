/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Logical
import FTQCLean.FT.Tower.CSS.NumCert
import FTQCLean.FT.Tower.SingleFault
import FTQCLean.FT.Tower.Tracking

/-!
# The certificate of the gadgets of a self-dual CSS code

A certificate of the gadgets of a self-dual CSS code `C` (`CSS.certificate`) from the
code-specific checks `CSS.Checks`. Everything that does not depend on the preparation and
error-correction fragments is proved once:

* the transversal gates and measurements (`FTQCLean.FT.Tower.CSS.Gadgets`), and well-formedness
  from the well-formedness of the preparation and error-correction fragments;
* the logical action (`CSS.isFrameLogical`), from the vector `L` of the logical operators, the
  distance, the oddness of the exponent of the phase gate and the decoders reading `x ⬝ L`;
* tracking (`CSS.Checks.tracked`): the rules of the preparations, of error correction and the
  decoders are rules read through syndromes (`SynRule`), supplied by the instance; the rules of
  the transversal gates read no record; the records with trivial syndromes are tracked
  (`Gadgets.isTracked_synRecords`);
* PPP and PCP of the preparations, from the single faults of the preparation fragments
  (`Gadgets.isPPP_PCP_of_single`), with the targets `CSS.prepT C`.

What an instance supplies (`CSS.Checks`): well-formedness of the preparation and
error-correction fragments; the vector `L` with `L ∈ C_X^⊥`, the distance, the oddness of the
exponent of `S`; the decoders (they ignore the stabilizers, correct one error and read `x ⬝ L`
on the normalizer) with their syndrome rules; the syndrome rules of the preparations and of error
correction; the single-fault checks of the preparations and of error correction; and the
certificate of the fault-free fragments (`Gadgets.TableauCert0`) with the vanishing of the
syndromes on its detector-consistent records.

**Scope restriction:** self-dual CSS codes, `t = 1`, as for `CSS.gadgets` and
`Gadgets.Certificate`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3, Definitions 10.8–10.18, Sections 5.1, 6.4 and 13.1.

## Main definitions

* `FTQCLean.Tower.CSS.Checks`: the code-specific part of a certificate.
* `FTQCLean.Tower.CSS.certificate`: the certificate of the gadgets.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The code-specific part of a certificate of the gadgets of a CSS code `C`**: finite checks
on the code, on the preparation and error-correction fragments, on the decoders, and the
certificate of the fault-free fragments.

**Scope restriction:** `t = 1`, as for `Gadgets.Certificate`. -/
structure Checks (D : Data) (C : CSSCode D.B) where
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
  /-- The code has distance at least three. -/
  dist : C.toStabCode.DistGE 3
  /-- The exponent of the transversal phase gate is odd. -/
  sPow_odd : (D.sPow : F2) = 1
  /-- The decoder of `Z` ignores the `X`-stabilizers. -/
  decZ_V : ∀ c ∈ C.C_X, ∀ u, D.decZ (c + u) = D.decZ u
  /-- The decoder of `X` ignores the `Z`-stabilizers. -/
  decX_V : ∀ c ∈ C.C_Z, ∀ u, D.decX (c + u) = D.decX u
  /-- The decoder of `Z` corrects one error on a logical string. -/
  decZ_dual : ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decZ (l + d) = D.decZ l
  /-- The decoder of `X` corrects one error on a logical string. -/
  decX_dual : ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 → D.decX (l + d) = D.decX l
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
  /-- Error correction leaves its input unchanged without faults. -/
  ec_in : ∀ e, restrictInl ((gadgets D).ec.outFrame (extendInl e) 0) = e
  /-- The rule of error correction does not see the flip of an element of the normalizer. -/
  ec_shift : ∀ n ∈ Symp.dual C.toStabCode.hat, ∀ ρ,
    (gadgets D).ecTrack 0 ((gadgets D).ec.flipIn (extendInl n) 0 + ρ) = (gadgets D).ecTrack 0 ρ
  /-- The index type of the syndrome representatives. -/
  S : Type
  /-- The syndrome representatives. -/
  rep : S → Symp D.B F2
  /-- Every error is a representative up to the normalizer. -/
  rep_spec : ∀ e, ∃ s, e + rep s ∈ Symp.dual C.toStabCode.hat
  /-- ECRP without fault, on the representatives. -/
  ec_rp0 : ∀ s, PassesFilter C.toStabCode.hat 0
    ((gadgets D).ec.ecOut ((gadgets D).ecTrack 0) (rep s) 0)
  /-- ECRP with one fault, on the representatives. -/
  ec_rp1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ ((gadgets D).ec.op l).support →
    PassesFilter C.toStabCode.hat 1
      ((gadgets D).ec.ecOut ((gadgets D).ecTrack 0) (rep s) (Pi.single l p))
  /-- ECCP without fault, on the errors of weight at most one. -/
  ec_cp0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧
    (gadgets D).ec.ecOut ((gadgets D).ecTrack 0) f 0 + g ∈ C.toStabCode.hat
  /-- ECCP with one fault and no input error. -/
  ec_cp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((gadgets D).ec.op l).support → ∃ g,
    Symp.weight g ≤ 1 ∧
      (gadgets D).ec.ecOut ((gadgets D).ecTrack 0) 0 (Pi.single l p) + g ∈ C.toStabCode.hat
  /-- A single fault of the preparation of `|0̄⟩` leaves an output that passes the `1`-filter and
  decodes with one error to the stabilizer space of `|0̄⟩`. -/
  prepZero_single : ∀ (l : ((gadgets D).gate .prep0).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets D).gate .prep0).op l).support →
    PassesFilter (blockHat 1 C.toStabCode.hat) 1 ((gadgets D).faultOut .prep0 (Pi.single l p)) ∧
      Decodes (blockHat 1 (zeroSpace C)) 1 ((gadgets D).faultOut .prep0 (Pi.single l p)) 0
  /-- A single fault of the preparation of `|+̄⟩` leaves an output that passes the `1`-filter and
  decodes with one error to the stabilizer space of `|+̄⟩`. -/
  prepPlus_single : ∀ (l : ((gadgets D).gate .prepPlus).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets D).gate .prepPlus).op l).support →
    PassesFilter (blockHat 1 C.toStabCode.hat) 1
        ((gadgets D).faultOut .prepPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (plusSpace C)) 1 ((gadgets D).faultOut .prepPlus (Pi.single l p)) 0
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
  N : Numbering D
  /-- The parities of the record of the preparation of `|0̄⟩` that its rule reads. -/
  dZero : List (List ℕ)
  /-- The parities of the record of the preparation of `|+̄⟩` that its rule reads. -/
  dPlus : List (List ℕ)
  /-- The parities of the record of error correction that its rule reads. -/
  dEC : List (List ℕ)
  /-- The syndrome of the preparation of `|0̄⟩` vanishes when the parities `dZero` do. -/
  zero_syn : ∀ t, (∀ d ∈ dZero, sgnBit d (posRec D.prepZero t) = 0) → ruleZero.syn t = 0
  /-- The additive part of the rule of `|0̄⟩` vanishes when the parities `dZero` do. -/
  zero_lin : ∀ t, (∀ d ∈ dZero, sgnBit d (posRec D.prepZero t) = 0) → ruleZero.lin t = 0
  /-- The syndrome of the preparation of `|+̄⟩` vanishes when the parities `dPlus` do. -/
  plus_syn : ∀ t, (∀ d ∈ dPlus, sgnBit d (posRec D.prepPlus t) = 0) → rulePlus.syn t = 0
  /-- The additive part of the rule of `|+̄⟩` vanishes when the parities `dPlus` do. -/
  plus_lin : ∀ t, (∀ d ∈ dPlus, sgnBit d (posRec D.prepPlus t) = 0) → rulePlus.lin t = 0
  /-- The syndrome of error correction vanishes when the parities `dEC` do. -/
  ec_syn : ∀ t, (∀ d ∈ dEC, sgnBit d (posRec D.ec t) = 0) → ruleEC.syn t = 0
  /-- The additive part of the rule of error correction vanishes when the parities `dEC` do. -/
  ec_lin : ∀ t, (∀ d ∈ dEC, sgnBit d (posRec D.ec t) = 0) → ruleEC.lin t = 0
  /-- The syndrome of the decoder of `Z` vanishes on a word passing the parity checks. -/
  decZ_syn : ∀ u, (∀ ch ∈ checks, (ch.map u).sum = 0) → ruleDecZ.syn u = 0
  /-- The syndrome of the decoder of `X` vanishes on a word passing the parity checks. -/
  decX_syn : ∀ u, (∀ ch ∈ checks, (ch.map u).sum = 0) → ruleDecX.syn u = 0
  /-- The finite check of the gate fragment of every kind (`Numbering.kindOK`). -/
  chk : ∀ k, N.kindOK checks lg dZero dPlus k = true
  /-- The finite check of error correction (`Numbering.ecOK`). -/
  chk_ec : N.ecOK checks lg dEC = true

namespace Checks

attribute [instance] addCommGroupSZero addCommGroupSPlus addCommGroupSEC addCommGroupSDecZ
  addCommGroupSDecX

variable {D : Data} {C : CSSCode D.B} (X : Checks D C)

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

theorem cert_R (k : Kind) : X.cert.R k ⊆ X.R k := by
  intro t ht
  cases k
  case prep0 => exact ⟨Prod.ext (X.cert_prepZero t ht) rfl, fun h => absurd h id⟩
  case prepPlus => exact ⟨Prod.ext rfl (X.cert_prepPlus t ht), fun h => absurd h id⟩
  case measZ => exact ⟨rfl, fun _ => Prod.ext (X.cert_measZ t ht) rfl⟩
  case measX => exact ⟨rfl, fun _ => Prod.ext rfl (X.cert_measX t ht)⟩
  all_goals exact ⟨rfl, fun h => absurd h id⟩

/-! ### Preparations -/

include X in
theorem track_zero_zero (k : Kind) : (gadgets D).track k 0 0 = 0 := by
  rw [X.track_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, SynRule.eval_zero, add_zero]

include X in
/-- **PPP and PCP of the preparations** with the targets `CSS.prepT C`, from their single
faults (`Gadgets.isPPP_PCP_of_single`). -/
theorem prep (k : Kind) (hk : k.IsPrep) :
    ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) 1 ∧
      ((gadgets D).prepGadget k).IsPCP (prepT C k) 1 := by
  cases k
  case prep0 =>
    exact (gadgets D).isPPP_PCP_of_single _ _ _ (X.track_zero_zero _) X.prepZero_single
  case prepPlus =>
    exact (gadgets D).isPPP_PCP_of_single _ _ _ (X.track_zero_zero _) X.prepPlus_single
  all_goals exact absurd hk id

end Checks

/-- **The certificate of the gadgets of a self-dual CSS code** (Gottesman, Theorem 10.4 with
Sections 5.1, 6.4 and 13.1): every field on the transversal gates, the measurements, the logical
action, tracking and the preparations is proved generically; the rest comes from the
code-specific checks.

**Scope restriction:** self-dual CSS codes, `t = 1`. -/
def certificate {D : Data} {C : CSSCode D.B} (hC : C.IsSelfDual) (X : Checks D C) :
    (gadgets D).Certificate where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := prepT C
  lx := lxOf X.L
  lz := lzOf X.L
  R := X.R
  Rec := X.Rec
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  iso := C.toStabCode.hat_le_dual
  ec_in := X.ec_in
  ec_shift := X.ec_shift
  S := X.S
  rep := X.rep
  rep_spec := X.rep_spec
  ec_rp0 := X.ec_rp0
  ec_rp1 := X.ec_rp1
  ec_cp0 := X.ec_cp0
  ec_cp1 := X.ec_cp1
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
  dec_dual k hk := dec_dual D C k hk X.decZ_dual X.decX_dual
  meas_single := meas_single D
  frameLogical := isFrameLogical hC X.dist X.L X.L_mem X.sPow_odd X.decZ_logical X.decX_logical
  tracked := X.tracked
  cert := X.cert
  cert_R := X.cert_R
  cert_Rec := X.cert_ec

end CSS

end FTQCLean.Tower
