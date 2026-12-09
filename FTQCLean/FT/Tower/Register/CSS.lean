/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.TableauCertificate
import FTQCLean.FT.Tower.CSS.Certificate

/-!
# Register gadgets of a self-dual CSS code with several logical qubits

The gadgets of a self-dual CSS code `C` on a block `B` (`CSS.gadgets`: the columnwise transversal
fragments of the wait, `H`, `S ^ m`, `CNOT` and the measurements of `Z` and `X`, and the
code-specific preparation and error-correction fragments of an instance `CSS.Data`) act on all
the logical qubits of a block at once. With one decoder of the string of outcomes for every
logical qubit `a ∈ μ` they are register gadgets (`CSS.rgadgets`): the fragments and frame rules
of `CSS.gadgets D`, and the readout of the logical qubit `a` given by the decoders of `a`. The
gadgets of the lane `a` are the gadgets of the CSS data with the decoders of `a`
(`CSS.lane_rgadgets`, by definition).

Every frame field of a tableau certificate of register gadgets (`RGadgets.RTableauCertT`) is
proved here once, for every self-dual CSS code and every number of logical qubits, lane by lane
from the one-logical-qubit statements of `FTQCLean.FT.Tower.CSS.Gadgets`,
`FTQCLean.FT.Tower.CSS.Logical` and `FTQCLean.FT.Tower.CSS.Certificate`:

* transversality, the fault-free action and its preservation of the stabilizer space and the
  normalizer, the measurements read by decoders, and well-formedness (from well-formedness of the
  preparation and error-correction fragments);
* the logical action on the lane `a` (`CSS.isFrameLogical`), read through the logical vector
  `L a` (`X̄_a = X^{L a}`, `Z̄_a = Z^{L a}`, as for the logical basis of `Q_r` with
  `lx = lz`, `BinaryHamming.basis`): it needs `L a ∈ C_X^⊥`, the oddness of the exponent of the
  phase gate and decoders of `a` reading `x ⬝ L a` on the normalizer;
* tracking, with one set of records for all lanes: the decoders of all lanes are read through
  one syndrome (`CSS.RChecks.synDecZ`, `CSS.RChecks.synDecX`), as for decoders that compute the
  syndrome of the string and then read every logical qubit;
* error correction for one error (`Frag.isFTEC_of_single`), and PPP and PCP of the preparations of
  `|0̄…0̄⟩` and `|+̄…+̄⟩` (`Gadgets.isPPP_PCP_of_single`) with the targets `CSS.prepT C`, from
  single-fault checks.

What remains code-specific (`CSS.RChecks`): the preparation and error-correction fragments with
their rules, their single-fault checks, the decoders, and the certificate of the fault-free
fragments on `μ` logical qubits (`RGadgets.RTableauCert0`) with its detector-consistent records
inside the records of trivial syndrome. With them, `CSS.rcertificate` is a tableau certificate of
the register gadgets for `t = 1`, and `CSS.exists_level_reg` the threshold of the register tower
(`RGadgets.RTableauCertT.exists_level`).

**Scope restriction (Yamasaki–Koashi, register gadgets of CSS codes):** self-dual CSS codes,
`t = 1`; every gadget acts on all logical qubits of its blocks. The noiseless action of the
transversal `S ^ m` on all lanes at once (part of the certificate of the fault-free fragments)
holds only for a logical basis whose vectors `L a` have one common weight modulo `4`; gates on
single logical qubits (gate teleportation in the source) are not expressible. No instance with
more than one logical qubit is constructed. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` (transversal gates acting
on all `K_{r_l}` logical qubits of a block, Steane-type error correction, measurements decoded
logical qubit by logical qubit), Lemma `lem:threshold`; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Theorem 10.4, Sections 5.1, 6.4 and 13.1.

## Main definitions

* `FTQCLean.Tower.CSS.Data.withDec`: the CSS data with other decoders.
* `FTQCLean.Tower.CSS.rgadgets`: the register gadgets of a CSS code.
* `FTQCLean.Tower.CSS.RChecks`: the code-specific checks of the register gadgets.
* `FTQCLean.Tower.CSS.rcertificate`: the tableau certificate of the register gadgets.

## Main statements

* `FTQCLean.Tower.CSS.lane_rgadgets`: the gadgets of a lane.
* `FTQCLean.Tower.CSS.RChecks.tracked`: tracking on every lane, with records shared by the lanes.
* `FTQCLean.Tower.CSS.exists_level_reg`: the threshold of the register tower.
-/

open Finset PauliFrame

set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

namespace FTQCLean.Tower

namespace CSS

open Frag

/-- **The CSS data with the decoders `dZ` and `dX`** (the decoders of one logical qubit of a
block; Gottesman, Section 13.1). -/
def Data.withDec (D : Data) (dZ dX : (D.B → F2) → F2) : Data :=
  { D with decZ := dZ, decX := dX }

variable {μ : Type}

/-- **The register gadgets of a CSS code** (Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of
`Q_{r_l}` acting on all `K_{r_l}` logical qubits of a block): the fragments and frame rules of
`CSS.gadgets D`, and the readout of the logical qubit `a` decoded by `decZ a` and `decX a`. -/
def rgadgets (D : Data) (decZ decX : μ → (D.B → F2) → F2) : RGadgets μ where
  toGadgets := gadgets D
  lread k f ρ a := (D.withDec (decZ a) (decX a)).readout k f ρ

/-- **The gadgets of the lane `a`** are the gadgets of the CSS data with the decoders of `a`. -/
theorem lane_rgadgets (D : Data) (decZ decX : μ → (D.B → F2) → F2) (a : μ) :
    (rgadgets D decZ decX).lane a = gadgets (D.withDec (decZ a) (decX a)) := rfl

/-- **The code-specific checks of the register gadgets of a CSS code `C`** with logical qubits
`μ` (Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}`; the register form of the
frame part of `CSS.Checks`): well-formedness of the preparation and error-correction fragments;
a logical vector `L a ∈ C_X^⊥` and decoders for every logical qubit `a`, reading `x ⬝ L a` on the
normalizer, ignoring the stabilizers and correcting one error; the rules of the preparations, of
error correction and of the decoders read through syndromes, the decoders of all lanes through
one syndrome; and the single-fault checks of error correction and of the preparations of
`|0̄…0̄⟩` and `|+̄…+̄⟩`. -/
structure RChecks (D : Data) (C : CSSCode D.B) (μ : Type) where
  /-- Well-formedness of the preparation of `|0̄…0̄⟩`. -/
  prepZeroWF : D.prepZero.PrepWF
  /-- Well-formedness of the preparation of `|+̄…+̄⟩`. -/
  prepPlusWF : D.prepPlus.PrepWF
  /-- Well-formedness of error correction. -/
  ecWF : D.ec.ECWF
  /-- The vector of the logical operators `X̄_a = X^{L a}` and `Z̄_a = Z^{L a}`. -/
  L : μ → D.B → F2
  /-- The logical operators commute with the stabilizers. -/
  L_mem : ∀ a, L a ∈ C.C_X.dual
  /-- The exponent of the transversal phase gate is odd. -/
  sPow_odd : (D.sPow : F2) = 1
  /-- The decoder of `Z` of every logical qubit. -/
  decZ : μ → (D.B → F2) → F2
  /-- The decoder of `X` of every logical qubit. -/
  decX : μ → (D.B → F2) → F2
  /-- The decoders of `Z` ignore the `X`-stabilizers. -/
  decZ_V : ∀ a, ∀ c ∈ C.C_X, ∀ u, decZ a (c + u) = decZ a u
  /-- The decoders of `X` ignore the `Z`-stabilizers. -/
  decX_V : ∀ a, ∀ c ∈ C.C_Z, ∀ u, decX a (c + u) = decX a u
  /-- The decoders of `Z` read the logical bits of a string of the normalizer. -/
  decZ_logical : ∀ a, ∀ l ∈ C.C_Z.dual, decZ a l = dotL (L a) l
  /-- The decoders of `X` read the logical bits of a string of the normalizer. -/
  decX_logical : ∀ a, ∀ l ∈ C.C_X.dual, decX a l = dotL (L a) l
  /-- The decoders of `Z` correct one error on a logical string. -/
  decZ_dual : ∀ a, ∀ l ∈ C.C_Z.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 →
    decZ a (l + d) = decZ a l
  /-- The decoders of `X` correct one error on a logical string. -/
  decX_dual : ∀ a, ∀ l ∈ C.C_X.dual, ∀ d : D.B → F2, hammingNorm d ≤ 1 →
    decX a (l + d) = decX a l
  /-- The syndromes of the rule of the preparation of `|0̄…0̄⟩`. -/
  SZero : Type
  [addCommGroupSZero : AddCommGroup SZero]
  /-- The syndromes of the rule of the preparation of `|+̄…+̄⟩`. -/
  SPlus : Type
  [addCommGroupSPlus : AddCommGroup SPlus]
  /-- The syndromes of the rule of error correction. -/
  SEC : Type
  [addCommGroupSEC : AddCommGroup SEC]
  /-- The syndromes of the decoders of `Z`. -/
  SDecZ : Type
  [addCommGroupSDecZ : AddCommGroup SDecZ]
  /-- The syndromes of the decoders of `X`. -/
  SDecX : Type
  [addCommGroupSDecX : AddCommGroup SDecX]
  /-- The rule of the preparation of `|0̄…0̄⟩`, read through syndromes. -/
  ruleZero : SynRule (D.prepZero.Loc → F2) SZero (Symp (Fin 1 × D.B) F2)
  /-- The rule of the preparation of `|+̄…+̄⟩`, read through syndromes. -/
  rulePlus : SynRule (D.prepPlus.Loc → F2) SPlus (Symp (Fin 1 × D.B) F2)
  /-- The rule of error correction, read through syndromes. -/
  ruleEC : SynRule (D.ec.Loc → F2) SEC (Symp D.B F2)
  /-- The decoders of `Z`, read through syndromes. -/
  ruleDecZ : μ → SynRule (D.B → F2) SDecZ F2
  /-- The decoders of `X`, read through syndromes. -/
  ruleDecX : μ → SynRule (D.B → F2) SDecX F2
  /-- The syndrome read by the decoders of `Z`, shared by the logical qubits. -/
  synDecZ : (D.B → F2) →+ SDecZ
  /-- The syndrome read by the decoders of `X`, shared by the logical qubits. -/
  synDecX : (D.B → F2) →+ SDecX
  /-- The decoders of `Z` read the shared syndrome. -/
  ruleDecZ_syn : ∀ a, (ruleDecZ a).syn = synDecZ
  /-- The decoders of `X` read the shared syndrome. -/
  ruleDecX_syn : ∀ a, (ruleDecX a).syn = synDecX
  /-- The tracked frame of the preparation of `|0̄…0̄⟩`: the propagated frame plus its rule. -/
  trackZero_eq : ∀ f r, D.trackZero f r = restrictInl (D.prepZero.outFrame (extendInl f) 0) +
    ruleZero.eval (r + D.prepZero.flipIn (extendInl f) 0)
  /-- The tracked frame of the preparation of `|+̄…+̄⟩`: the propagated frame plus its rule. -/
  trackPlus_eq : ∀ f r, D.trackPlus f r = restrictInl (D.prepPlus.outFrame (extendInl f) 0) +
    rulePlus.eval (r + D.prepPlus.flipIn (extendInl f) 0)
  /-- The tracked frame of error correction: the propagated frame plus its rule. -/
  ecTrack_eq : ∀ f r, D.ecTrack f r = restrictInl (D.ec.outFrame (extendInl f) 0) +
    ruleEC.eval (r + D.ec.flipIn (extendInl f) 0)
  /-- The decoders of `Z` are their rules. -/
  decZ_eq : ∀ a u, decZ a u = (ruleDecZ a).eval u
  /-- The decoders of `X` are their rules. -/
  decX_eq : ∀ a u, decX a u = (ruleDecX a).eval u
  /-- The code has distance at least three. -/
  dist : C.toStabCode.DistGE 3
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
  /-- A single fault of the preparation of `|0̄…0̄⟩` leaves an output that passes the `1`-filter
  and decodes with one error to the stabilizer space of `|0̄…0̄⟩`. -/
  prepZero_single : ∀ (l : ((gadgets D).gate .prep0).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets D).gate .prep0).op l).support →
    PassesFilter (blockHat 1 C.toStabCode.hat) 1 ((gadgets D).faultOut .prep0 (Pi.single l p)) ∧
      Decodes (blockHat 1 (zeroSpace C)) 1 ((gadgets D).faultOut .prep0 (Pi.single l p)) 0
  /-- A single fault of the preparation of `|+̄…+̄⟩` leaves an output that passes the `1`-filter
  and decodes with one error to the stabilizer space of `|+̄…+̄⟩`. -/
  prepPlus_single : ∀ (l : ((gadgets D).gate .prepPlus).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets D).gate .prepPlus).op l).support →
    PassesFilter (blockHat 1 C.toStabCode.hat) 1
        ((gadgets D).faultOut .prepPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (plusSpace C)) 1 ((gadgets D).faultOut .prepPlus (Pi.single l p)) 0

namespace RChecks

attribute [instance] addCommGroupSZero addCommGroupSPlus addCommGroupSEC addCommGroupSDecZ
  addCommGroupSDecX

variable {D : Data} {C : CSSCode D.B} (X : RChecks D C μ)

/-- The register gadgets of the checks. -/
abbrev G : RGadgets μ := rgadgets D X.decZ X.decX

/-- The CSS data of the lane `a`: the decoders of the logical qubit `a`. -/
abbrev laneData (a : μ) : Data := D.withDec (X.decZ a) (X.decX a)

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

/-- The readout rule of a measurement fragment on the lane `a`: the decoders of `a` read through
syndromes, after the string of outcomes. -/
def measRule (a : μ) : (k : Kind) →
    SynRule (((gadgets D).gate k).Loc → F2) (X.SDecZ × X.SDecX) F2
  | .measZ => ((X.ruleDecZ a).comp (D.str .measZ)).inl X.SDecX
  | .measX => ((X.ruleDecX a).comp (D.str .measX)).inr X.SDecZ
  | .prep0 => 0
  | .prepPlus => 0
  | .wait => 0
  | .H => 0
  | .S => 0
  | .cnot => 0

/-- The syndrome of the readout of a measurement fragment, shared by the lanes. -/
def measSyn : (k : Kind) → (((gadgets D).gate k).Loc → F2) →+ (X.SDecZ × X.SDecX)
  | .measZ => (AddMonoidHom.inl X.SDecZ X.SDecX).comp (X.synDecZ.comp (D.str .measZ))
  | .measX => (AddMonoidHom.inr X.SDecZ X.SDecX).comp (X.synDecX.comp (D.str .measX))
  | .prep0 => 0
  | .prepPlus => 0
  | .wait => 0
  | .H => 0
  | .S => 0
  | .cnot => 0

theorem measRule_syn (a : μ) (k : Kind) : (X.measRule a k).syn = X.measSyn k := by
  cases k
  case measZ =>
    change (AddMonoidHom.inl _ _).comp ((X.ruleDecZ a).syn.comp _) = _
    rw [X.ruleDecZ_syn a]
    rfl
  case measX =>
    change (AddMonoidHom.inr _ _).comp ((X.ruleDecX a).syn.comp _) = _
    rw [X.ruleDecX_syn a]
    rfl
  all_goals rfl

/-- **The records of the gate fragments with trivial syndromes**, shared by the lanes: trivial
syndrome of the rule, and of the readout for a measurement. -/
def R (k : Kind) : Set (((gadgets D).gate k).Loc → F2) :=
  {s | (X.gateRule k).syn s = 0 ∧ (k.IsMeas → X.measSyn k s = 0)}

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

theorem readout_eq (a : μ) (k : Kind) (hk : k.IsMeas)
    (f : Symp (Fin k.arity × (gadgets D).B) F2) (r : ((gadgets D).gate k).Loc → F2) :
    (gadgets (X.laneData a)).readout k f r =
      (X.measRule a k).eval (r + ((gadgets D).gate k).flipIn (extendInl f) 0) := by
  rw [(gadgets (X.laneData a)).readout_frame_of_decoder k ((X.laneData a).str k)
    ((X.laneData a).part k) ((X.laneData a).dec k) (meas_read (X.laneData a) k hk)
    (meas_flip (X.laneData a) k hk) f r]
  change (X.laneData a).dec k ((X.laneData a).str k _ +
    (X.laneData a).part k (blockFrame 0 _)) = _
  rw [blockFrame_zero, map_zero, add_zero]
  cases k <;> try exact absurd hk id
  · exact X.decZ_eq a _
  · exact X.decX_eq a _

/-- **The rules track Pauli frames on every lane**, on the records with trivial syndromes shared
by the lanes (`Gadgets.isTracked_of_synRule`; Gottesman, Section 10.1.3). -/
theorem tracked (a : μ) : (X.G.lane a).IsTracked X.R X.Rec :=
  (gadgets (X.laneData a)).isTracked_of_synRule (S := fun _ => X.SZero × X.SPlus)
    (S' := fun _ => X.SDecZ × X.SDecX) (SE := X.SEC) X.gateRule (X.measRule a) X.ruleEC
    X.track_eq X.ecTrack_eq (X.readout_eq a)
    (fun k _ hs => ⟨hs.1, fun hk => (X.measRule_syn a k).symm ▸ hs.2 hk⟩) le_rfl

include X in
theorem track_zero_zero (k : Kind) : (gadgets D).track k 0 0 = 0 := by
  rw [X.track_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, add_zero, SynRule.eval_zero, add_zero]

include X in
/-- **PPP and PCP of the preparations** of `|0̄…0̄⟩` and `|+̄…+̄⟩` with the targets `CSS.prepT C`,
from their single faults (`Gadgets.isPPP_PCP_of_single`). -/
theorem prep (k : Kind) (hk : k.IsPrep) :
    ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) 1 ∧
      ((gadgets D).prepGadget k).IsPCP (prepT C k) 1 := by
  cases k
  case prep0 =>
    exact (gadgets D).isPPP_PCP_of_single _ _ _ (X.track_zero_zero _) X.prepZero_single
  case prepPlus =>
    exact (gadgets D).isPPP_PCP_of_single _ _ _ (X.track_zero_zero _) X.prepPlus_single
  all_goals exact absurd hk id

end RChecks

/-- **The tableau certificate of the register gadgets of a self-dual CSS code**
(Yamasaki–Koashi, arXiv:2207.08826v3, Lemma `lem:threshold` for the gadgets of `Q_{r_l}` on
registers; Gottesman, Theorem 10.4 with Sections 5.1, 6.4 and 13.1): every frame field is proved
generically, lane by lane, from the code-specific checks `X`; the certificate of the fault-free
fragments on the logical qubits `μ` is `Θ`, with its detector-consistent records inside the
records of trivial syndrome.

**Scope restriction:** self-dual CSS codes, `t = 1`, as for `CSS.certificate`. -/
noncomputable def rcertificate [Fintype μ] [DecidableEq μ] {D : Data} {C : CSSCode D.B}
    (hC : C.IsSelfDual) (X : RChecks D C μ) (Θ : X.G.RTableauCert0) (hR : ∀ k, Θ.R k ⊆ X.R k)
    (hRec : Θ.Rec ⊆ X.Rec) : X.G.RTableauCertT 1 where
  V := C.toStabCode.hat
  w k := colAct (colCircuit D.sPow k)
  T := prepT C
  lx a := lxOf (X.L a)
  lz a := lzOf (X.L a)
  R := X.R
  Rec := X.Rec
  wellFormed := isWellFormed D X.prepZeroWF X.prepPlusWF X.ecWF
  dist := StabCode.distGE_iff_frame.1 X.dist
  ec := Frag.isFTEC_of_single C.toStabCode.hat_le_dual X.ec_in X.ec_shift X.rep X.rep_spec
    X.ec_rp0 X.ec_rp1 X.ec_cp0 X.ec_cp1
  gate_transversal := gate_transversal D
  gate_track := gate_track D
  gate_action := gate_action D
  w_V k _ _ e he j := colAct_mem_hat C hC D.sPow k e he j
  w_dual k _ _ e he j := colAct_mem_dual_hat C hC D.sPow k e he j
  prep := X.prep
  str := D.str
  part := D.part
  dec a := (X.laneData a).dec
  meas_read a := meas_read (X.laneData a)
  meas_flip := meas_flip D
  part_le k _ := part_le D k
  dec_V a k hk := dec_V (X.laneData a) C k hk (X.decZ_V a) (X.decX_V a)
  dec_dual a k hk := dec_dual (X.laneData a) C k hk (X.decZ_dual a) (X.decX_dual a)
  meas_single := meas_single D
  frameLogical a := isFrameLogical (D := X.laneData a) hC (X.L a) (X.L_mem a) X.sPow_odd
    (X.decZ_logical a) (X.decX_logical a)
  tracked := X.tracked
  cert := Θ
  cert_R := hR
  cert_Rec := hRec

/-! ### The size of the extended rectangles -/

/-- **The gate fragments of a CSS code have at most `|B| max(m, 1) + |P₀| + |P₊|` locations**,
for the exponent `m` of the transversal phase gate and the preparation fragments `P₀`, `P₊`
(Gottesman, Section 13.1: the transversal fragments have one column per position of the block).
-/
theorem card_gate_loc_le (D : Data) (k : Kind) :
    Fintype.card (D.gate k).Loc ≤ Fintype.card D.B * max D.sPow 1 +
      Fintype.card D.prepZero.Loc + Fintype.card D.prepPlus.Loc := by
  have hcol : ∀ k', Fintype.card (D.colFrag k').Loc ≤ Fintype.card D.B * max D.sPow 1 := by
    intro k'
    rw [Fintype.card_eq_nat_card]
    change Nat.card (D.B × Fin (colCircuit D.sPow k').length) ≤ _
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine Nat.mul_le_mul_left _ ?_
    cases k' <;> simp [colCircuit]
  cases k
  case prep0 =>
    change Fintype.card D.prepZero.Loc ≤ _
    omega
  case prepPlus =>
    change Fintype.card D.prepPlus.Loc ≤ _
    omega
  all_goals exact (hcol _).trans (by omega)

/-- **The extended rectangles of the gadgets of a CSS code have at most
`|B| max(m, 1) + |P₀| + |P₊| + 4 |E|` locations**, for the error-correction fragment `E`
(Gottesman, Definition 10.6: a rectangle and two error corrections, with at most two blocks per
gate). The same bound holds for the register gadgets (`CSS.rgadgets`), whose fragments are those
of `CSS.gadgets D`. -/
theorem exRecBound_le (D : Data) :
    (gadgets D).exRecBound ≤ Fintype.card D.B * max D.sPow 1 + Fintype.card D.prepZero.Loc +
      Fintype.card D.prepPlus.Loc + 4 * Fintype.card D.ec.Loc := by
  unfold Gadgets.exRecBound
  have h : (univ.sup fun k => Fintype.card ((gadgets D).RectLoc k)) ≤
      Fintype.card D.B * max D.sPow 1 + Fintype.card D.prepZero.Loc +
        Fintype.card D.prepPlus.Loc + 2 * Fintype.card D.ec.Loc := by
    refine Finset.sup_le fun k _ => ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 := card_gate_loc_le D k
    have h2 : k.outArity ≤ 2 := (Kind.outArity_le_arity k).trans (Kind.arity_le_two k)
    have h3 : k.outArity * Fintype.card D.ec.Loc ≤ 2 * Fintype.card D.ec.Loc :=
      Nat.mul_le_mul_right _ h2
    change Fintype.card (D.gate k).Loc + k.outArity * Fintype.card D.ec.Loc ≤ _
    omega
  change _ + 2 * Fintype.card D.ec.Loc ≤ _
  omega

/-- **Exponential sizes of the extended rectangles of CSS gadgets** (Yamasaki–Koashi,
arXiv:2207.08826v3, `A(l) ≤ 2^{α l}` from gadgets of `Q_{r}` of size polynomial in `N_r`): if the
block has at most `2^r` qubits, the exponent of the phase gate is at most `s`, and the
preparation and error-correction fragments have at most `c 2^{b r}` locations with `1 ≤ b`, the
extended rectangles have at most `(s + 1 + 6 c) 2^{b r}` locations. -/
theorem exRecBound_le_mul_two_pow (D : Data) {r b s c : ℕ} (hb : 1 ≤ b)
    (hB : Fintype.card D.B ≤ 2 ^ r) (hs : D.sPow ≤ s)
    (h0 : Fintype.card D.prepZero.Loc ≤ c * 2 ^ (b * r))
    (hP : Fintype.card D.prepPlus.Loc ≤ c * 2 ^ (b * r))
    (hE : Fintype.card D.ec.Loc ≤ c * 2 ^ (b * r)) :
    (gadgets D).exRecBound ≤ (s + 1 + 6 * c) * 2 ^ (b * r) := by
  have hr : 2 ^ r ≤ 2 ^ (b * r) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left r hb)
  have hm : max D.sPow 1 ≤ s + 1 := max_le (by omega) (by omega)
  have h1 : Fintype.card D.B * max D.sPow 1 ≤ (s + 1) * 2 ^ (b * r) := by
    rw [mul_comm]
    exact Nat.mul_le_mul hm (hB.trans hr)
  refine (exRecBound_le D).trans ?_
  nlinarith

/-- **The threshold of the register tower of self-dual CSS codes** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` and the threshold `p_th = 2^{-2 α}`):
for codes `C l` with logical qubits `μ (l + 1)` at the levels `l + 1`, from their code-specific
checks, certificates of the fault-free fragments at frame `0` with detector-consistent records
of trivial syndrome, and exRec constants `C(A(l), 2) ≤ 2^{α l}`, every target accuracy is reached
at a finite level below `2^{-2 α}`, uniformly in the well-formed register circuits of bounded
size.

**Scope restriction:** self-dual CSS codes, `t = 1`; the checks, the certificates of the
fault-free fragments and the exRec bound are hypotheses. -/
theorem exists_level_reg {μ : ℕ → Type} [∀ l, Fintype (μ l)] [∀ l, DecidableEq (μ l)]
    [∀ l, Nonempty (μ l)] {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
    {D : ℕ → Data} {C : ∀ l, CSSCode (D l).B} (hC : ∀ l, (C l).IsSelfDual)
    (X : ∀ l, RChecks (D (l + 1)) (C (l + 1)) (μ (l + 1)))
    (Θ : ∀ l, (X l).G.RTableauCert0) (hR : ∀ l k, (Θ l).R k ⊆ (X l).R k)
    (hRec : ∀ l, (Θ l).Rec ⊆ (X l).Rec) (G : ∀ l, RGadgets (μ l))
    (hG : ∀ l, G (l + 1) = (X l).G) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε :=
  RGadgets.RTableauCertT.exists_level
    (fun l => (hG l) ▸ rcertificate (hC (l + 1)) (X l) (Θ l) (hR l) (hRec l)) hα0 hα hp hpth T hε

end CSS

end FTQCLean.Tower
