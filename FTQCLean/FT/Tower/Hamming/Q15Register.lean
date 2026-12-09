/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15Checks
import FTQCLean.FT.Tower.Hamming.Q15Parities
import FTQCLean.FT.Tower.Hamming.Q15WellFormed

/-!
# The register gadgets of the `[[15, 7, 3]]` quantum Hamming code

The one-level register statement of Yamasaki–Koashi (arXiv:2207.08826v3, Lemma `lem:threshold`
for the gadgets of `Q_{r_l}` on its `K_{r_l}` logical qubits) for the `[[15, 7, 3]]` code
`Q_4`, with numbers:

* the certificate of the fault-free register fragments `Q15.cert0` is
  `CSS.WNumbering.tableauCert0R` on the wide numbering `Q15.wnum`, from the kernel checks of
  `FTQCLean.FT.Tower.Hamming.Q15Checks` and the facts of
  `FTQCLean.FT.Tower.Hamming.Q15Parities`;
* the code-specific checks `Q15.rchecks` (`CSS.RChecks`) prove the logical operators, the
  decoders, the rules, the distance and the syndrome representatives here; the single-fault
  sweeps of the code-specific fragments are the hypothesis `Q15.SingleFault`, their
  well-formedness is checked by the kernel (`FTQCLean.FT.Tower.Hamming.Q15WellFormed`);
* the register certificate `Q15.rcert` (`CSS.rcertificate`), the lane hypotheses of fault
  tolerance `Q15.isLaneFT`, the bound `2145` on the size of the exRecs `Q15.exRecBound_le`, and
  the level reduction `Q15.levelReduces`: one level of encoding in `Q_4` reduces a rate `q` per
  location to `2299440 q²` per register location.

**Scope restriction (Yamasaki–Koashi, single-fault sweeps of `Q_4`):** the single-fault
properties of the preparations and of error correction of `Q_4` (`Q15.SingleFault`) are a
hypothesis: they are checked only by the design scripts of `tools/hamming_design/`, not by the
kernel. Documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.SingleFault`: the hypothesis.
* `FTQCLean.Tower.Hamming.Q15.rcert`, `FTQCLean.Tower.Hamming.Q15.isLaneFT`: the register
  certificate and the lane hypotheses of fault tolerance.
* `FTQCLean.Tower.Hamming.Q15.exRecBound_le`, `FTQCLean.Tower.Hamming.Q15.levelReduces`: the
  one-level register statement.
-/

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect _root_.FTQCLean.Tower.Tableau FTQCLean.Tower.CSS
  _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The syndrome representatives -/

/-- **The syndrome representative** of a pair of Hamming syndromes: the `X` and `Z` errors of
weight at most one with these syndromes (Gottesman, Section 12.4). -/
def repS (s : (Fin 4 → F2) × (Fin 4 → F2)) : Symp (Fin 15) F2 := Symp.mk (rep1 s.1) (rep1 s.2)

/-- A string with trivial Hamming syndrome commutes with the stabilizers of `Q_4`. -/
theorem mem_dual_of_hmat_mulVec {v : Fin 15 → F2} (h : hmat *ᵥ v = 0) : v ∈ code.C_X.dual := by
  rw [LinearCode.mem_dual]
  intro x hx
  obtain ⟨c, rfl⟩ := (mem_C_X x).1 hx
  rw [← dotProduct_mulVec, h, dotProduct_zero]

/-- A string plus the representative of its syndrome commutes with the stabilizers. -/
theorem add_rep1_mem_dual (v : Fin 15 → F2) : v + rep1 (hmat *ᵥ v) ∈ code.C_X.dual := by
  refine mem_dual_of_hmat_mulVec ?_
  rw [mulVec_add, hmat_mulVec_rep1]
  ext i
  rw [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

/-- **Every error is a syndrome representative up to the normalizer** of `Q_4`. -/
theorem exists_repS (e : Symp (Fin 15) F2) :
    ∃ s, e + repS s ∈ Symp.dual code.toStabCode.hat := by
  refine ⟨(hmat *ᵥ Symp.x e, hmat *ᵥ Symp.z e), CSSCode.mem_dual_hat_toStabCode.2 ⟨?_, ?_⟩⟩
  · rw [C_Z_eq, map_add, repS, Symp.x_mk]
    exact add_rep1_mem_dual _
  · rw [map_add, repS, Symp.z_mk]
    exact add_rep1_mem_dual _

/-! ### The hypothesis -/

/-- **The single-fault checks of the gadgets of `Q_4`** (Gottesman, Definitions 10.1 and
10.10–10.18 for one fault; Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"): the
fault-free action of error correction on the frame and on the normalizer, its behaviour under one
fault (ECRP and ECCP on the syndrome representatives `Q15.repS`), and the behaviour of the
preparations under one fault — the fields of `CSS.RChecks` that sweep the faults of the
code-specific fragments. They are checked by `tools/hamming_design/design.py`, not by the
kernel.

**Scope restriction (Yamasaki–Koashi, single-fault sweeps of `Q_4`):** a hypothesis of the
instance; documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
structure SingleFault : Prop where
  /-- Error correction leaves its input unchanged without faults. -/
  ec_in : ∀ e, restrictInl ((gadgets data).ec.outFrame (extendInl e) 0) = e
  /-- The rule of error correction does not see the flip of an element of the normalizer. -/
  ec_shift : ∀ n ∈ Symp.dual code.toStabCode.hat, ∀ ρ,
    (gadgets data).ecTrack 0 ((gadgets data).ec.flipIn (extendInl n) 0 + ρ) =
      (gadgets data).ecTrack 0 ρ
  /-- ECRP without fault, on the representatives. -/
  ec_rp0 : ∀ s, PassesFilter code.toStabCode.hat 0
    ((gadgets data).ec.ecOut ((gadgets data).ecTrack 0) (repS s) 0)
  /-- ECRP with one fault, on the representatives. -/
  ec_rp1 : ∀ s l p, p ≠ 0 → Symp.support p ⊆ ((gadgets data).ec.op l).support →
    PassesFilter code.toStabCode.hat 1
      ((gadgets data).ec.ecOut ((gadgets data).ecTrack 0) (repS s) (Pi.single l p))
  /-- ECCP without fault, on the errors of weight at most one. -/
  ec_cp0 : ∀ f, Symp.weight f ≤ 1 → ∃ g, Symp.weight g ≤ 1 ∧
    (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) f 0 + g ∈ code.toStabCode.hat
  /-- ECCP with one fault and no input error. -/
  ec_cp1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((gadgets data).ec.op l).support → ∃ g,
    Symp.weight g ≤ 1 ∧
      (gadgets data).ec.ecOut ((gadgets data).ecTrack 0) 0 (Pi.single l p) + g ∈
        code.toStabCode.hat
  /-- One fault of the preparation of `|0̄…0̄⟩`. -/
  prepZero_single : ∀ (l : ((gadgets data).gate .prep0).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets data).gate .prep0).op l).support →
    PassesFilter (blockHat 1 code.toStabCode.hat) 1
        ((gadgets data).faultOut .prep0 (Pi.single l p)) ∧
      Decodes (blockHat 1 (zeroSpace code)) 1 ((gadgets data).faultOut .prep0 (Pi.single l p)) 0
  /-- One fault of the preparation of `|+̄…+̄⟩`. -/
  prepPlus_single : ∀ (l : ((gadgets data).gate .prepPlus).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets data).gate .prepPlus).op l).support →
    PassesFilter (blockHat 1 code.toStabCode.hat) 1
        ((gadgets data).faultOut .prepPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (plusSpace code)) 1
        ((gadgets data).faultOut .prepPlus (Pi.single l p)) 0

/-! ### The code-specific checks -/

/-- **The code-specific checks of the register gadgets of `Q_4`** (`CSS.RChecks`) on its seven
logical qubits: the well-formedness `Q15.prepWF_zero`, `Q15.prepWF_plus`, `Q15.ecWF`, the
logical masks `Q15.lvec`, the decoders `Q15.dec a` read through the Hamming
syndrome, the rules `Q15.ruleZero`, `Q15.rulePlus`, `Q15.ruleEC`, the distance three, the
syndrome representatives `Q15.repS`, and the single-fault checks `hF`. -/
noncomputable def rchecks (hF : SingleFault) : RChecks data code (Fin 7) where
  prepZeroWF := prepWF_zero
  prepPlusWF := prepWF_plus
  ecWF := Q15.ecWF
  L := lvec
  L_mem := lvec_mem_dual
  sPow_odd := by rw [sPow_data, Nat.cast_one]
  decZ := dec
  decX := dec
  decZ_V a _ hc u := dec_add_mem a hc u
  decX_V a _ hc u := dec_add_mem a hc u
  decZ_logical a _ hl := dec_logical a hl
  decX_logical a _ hl := dec_logical a hl
  decZ_dual a _ hl _ hd := dec_add_of_le_one a hl hd
  decX_dual a _ hl _ hd := dec_add_of_le_one a hl hd
  SZero := (Fin 11 → F2) × (Fin 11 → F2)
  SPlus := (Fin 11 → F2) × (Fin 11 → F2)
  SEC := ECSyn
  SDecZ := Fin 4 → F2
  SDecX := Fin 4 → F2
  ruleZero := Q15.ruleZero
  rulePlus := Q15.rulePlus
  ruleEC := Q15.ruleEC
  ruleDecZ := ruleDec
  ruleDecX := ruleDec
  synDecZ := (mulVecLin hmat).toAddMonoidHom
  synDecX := (mulVecLin hmat).toAddMonoidHom
  ruleDecZ_syn := ruleDec_syn
  ruleDecX_syn := ruleDec_syn
  trackZero_eq _ _ := rfl
  trackPlus_eq _ _ := rfl
  ecTrack_eq _ _ := rfl
  decZ_eq := dec_eq_eval
  decX_eq := dec_eq_eval
  dist := distGE_code
  ec_in := hF.ec_in
  ec_shift := hF.ec_shift
  S := (Fin 4 → F2) × (Fin 4 → F2)
  rep := repS
  rep_spec := exists_repS
  ec_rp0 := hF.ec_rp0
  ec_rp1 := hF.ec_rp1
  ec_cp0 := hF.ec_cp0
  ec_cp1 := hF.ec_cp1
  prepZero_single := hF.prepZero_single
  prepPlus_single := hF.prepPlus_single

/-! ### The certificate of the fault-free register fragments -/

/-- **The certificate of the fault-free register fragments of `Q_4`** (Gottesman, Section 13.1,
on the seven logical qubits of a block; Yamasaki–Koashi, arXiv:2207.08826v3):
`CSS.WNumbering.tableauCert0R` on the wide numbering `Q15.wnum`, with the kernel checks
`Q15.kindOKR_q15`, `Q15.ecOKR_q15`. -/
noncomputable def cert0 : (rgadgets data dec dec).RTableauCert0 :=
  wnum.tableauCert0R hK hc C_Z_eq.symm lvec_mem_dual hLL dec dec hdec kindOKR_q15 htr ecOKR_q15
    hecT

/-- The listed parities of a gate fragment vanish on the detector-consistent records of
`Q15.cert0`. -/
theorem cert0_R_sgnBit (k : Kind) (ds : List (List ℕ))
    (h : wnum.detOKR hK chk lgl k ds = true) :
    ∀ t ∈ cert0.R k, ∀ d ∈ ds, sgnBit d (posRec (data.gate k) t) = 0 :=
  wnum.tableauCert0R_R hK hc hc C_Z_eq.symm lvec_mem_dual hLL dec dec hdec kindOKR_q15 htr
    ecOKR_q15 hecT k ds h

/-- The listed parities of error correction vanish on the detector-consistent records of
`Q15.cert0`. -/
theorem cert0_Rec_sgnBit (ds : List (List ℕ)) (h : wnum.ecDetOKR hK chk lgl ds = true) :
    ∀ t ∈ cert0.Rec, ∀ d ∈ ds, sgnBit d (posRec data.ec t) = 0 :=
  wnum.tableauCert0R_Rec hK hc hc C_Z_eq.symm lvec_mem_dual hLL dec dec hdec kindOKR_q15 htr
    ecOKR_q15 hecT ds h

/-- **The detector-consistent records of the gate fragments have trivial syndromes**: the rules
of the preparations (the parities `Q15.dZero`) and the readouts of the measurements (the checks
of the string of outcomes). -/
theorem cert0_R (hF : SingleFault) (k : Kind) : cert0.R k ⊆ (rchecks hF).R k := by
  intro t ht
  cases k
  case prep0 =>
    refine ⟨?_, fun h => absurd h id⟩
    have hs : Q15.ruleZero.syn t = 0 :=
      prepSyn_eq_zero (prepNum 4 hn) (prepZero 4) (valid_prepZero 4 hn) t
        (cert0_R_sgnBit .prep0 dZero (wnum.kindOKR_prep hK (kindOKR_q15 .prep0) trivial).2.1 t ht)
    change AddMonoidHom.inl ((Fin 11 → F2) × (Fin 11 → F2)) ((Fin 11 → F2) × (Fin 11 → F2))
      (Q15.ruleZero.syn t) = 0
    rw [hs, map_zero]
  case prepPlus =>
    refine ⟨?_, fun h => absurd h id⟩
    have hs : Q15.rulePlus.syn t = 0 :=
      prepSyn_eq_zero (prepNum 4 hn) (prepPlus 4) (valid_prepPlus 4 hn) t
        (cert0_R_sgnBit .prepPlus dZero
          (wnum.kindOKR_prep hK (kindOKR_q15 .prepPlus) trivial).2.1 t ht)
    change AddMonoidHom.inr ((Fin 11 → F2) × (Fin 11 → F2)) ((Fin 11 → F2) × (Fin 11 → F2))
      (Q15.rulePlus.syn t) = 0
    rw [hs, map_zero]
  case measZ =>
    refine ⟨rfl, fun _ => ?_⟩
    have hs : hmat *ᵥ data.str .measZ t = 0 := (hmat_mulVec_eq_zero_iff _).2
      (wnum.checks_strR hK chk lgl .measZ trivial
        (wnum.kindOKR_meas hK (kindOKR_q15 .measZ) trivial).1 ht)
    exact (congrArg (AddMonoidHom.inl (Fin 4 → F2) (Fin 4 → F2)) hs).trans (map_zero _)
  case measX =>
    refine ⟨rfl, fun _ => ?_⟩
    have hs : hmat *ᵥ data.str .measX t = 0 := (hmat_mulVec_eq_zero_iff _).2
      (wnum.checks_strR hK chk lgl .measX trivial
        (wnum.kindOKR_meas hK (kindOKR_q15 .measX) trivial).1 ht)
    exact (congrArg (AddMonoidHom.inr (Fin 4 → F2) (Fin 4 → F2)) hs).trans (map_zero _)
  all_goals exact ⟨rfl, fun h => absurd h id⟩

/-- **The detector-consistent records of error correction have trivial syndrome** for the rule
`Q15.ruleEC` (the parities `Q15.dEC`). -/
theorem cert0_Rec (hF : SingleFault) : cert0.Rec ⊆ (rchecks hF).Rec := fun t ht =>
  ecSyn_eq_zero t (cert0_Rec_sgnBit dEC (wnum.ecOKR_parts hK ecOKR_q15).2.1 t ht)

/-! ### The register certificate and the level reduction -/

/-- **The register certificate of the gadgets of `Q_4`** for one error (`CSS.rcertificate`;
Yamasaki–Koashi, arXiv:2207.08826v3, Lemma `lem:threshold` for `Q_4` on its seven logical
qubits).

**Scope restriction (Yamasaki–Koashi, single-fault sweeps of `Q_4`):** from the hypothesis
`Q15.SingleFault`; documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
noncomputable def rcert (hF : SingleFault) : (rchecks hF).G.RTableauCertT 1 :=
  rcertificate (D := data) (C := code) C_Z_eq.symm (rchecks hF) cert0 (cert0_R hF) (cert0_Rec hF)

/-- **The lane hypotheses of fault tolerance of the register gadgets of `Q_4`** for one error
(`RGadgets.IsLaneFT`), from the hypothesis `Q15.SingleFault`. -/
theorem isLaneFT (hF : SingleFault) : (rchecks hF).G.IsLaneFT 1 :=
  (rcert hF).isLaneFT

/-- **The exRecs of the gadgets of `Q_4` have at most `2145` locations**: `15` for the phase
gate, `189` for each preparation and `4 · 438` for the error corrections around a gate
(`CSS.exRecBound_le`, `Hamming.card_loc_four`). -/
theorem exRecBound_le : (gadgets data).exRecBound ≤ 2145 := by
  refine (CSS.exRecBound_le data).trans ?_
  obtain ⟨h0, hP, hE⟩ := card_loc_four rules
  have hB : Fintype.card data.B = 15 := Fintype.card_fin _
  rw [h0, hP, hE, hB, sPow_data]
  norm_num

/-- **The one-level register statement for `Q_4`** (Yamasaki–Koashi, arXiv:2207.08826v3, the
reduction `p_l ≤ A(l) p_{l-1}^{t+1}` on registers of `K_{r_l} = 7` logical qubits, with
`t = 1`): for every well-formed register circuit on blocks of seven logical qubits, one level of
encoding in `Q_4` reduces the rate `q` per location to `2299440 q²` per register location
(`2299440 = C(2145, 2)`).

**Scope restriction (Yamasaki–Koashi, single-fault sweeps of `Q_4`):** from the hypothesis
`Q15.SingleFault`; documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
theorem levelReduces (hF : SingleFault) {κ Out : Type} [Fintype κ] [DecidableEq κ] [Fintype Out]
    [DecidableEq Out] {I : Type*} [Fintype I] (C : RCirc (Fin 7 × κ) Out)
    (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel ((rchecks hF).G.compile C)) (RCirc.regModel C) q
      (2299440 * q ^ 2) := by
  have h : (gadgets data).exRecBound.choose 2 ≤ 2299440 :=
    (Nat.choose_le_choose 2 exRecBound_le).trans (by norm_num [Nat.choose_two_right])
  intro ν hν
  obtain ⟨ν', hout, hrate⟩ := (isLaneFT hF).levelReduces (I := I) hC hq ν hν
  refine ⟨ν', hout, fun L => (hrate L).trans ?_⟩
  gcongr
  exact_mod_cast h

end FTQCLean.Tower.Hamming.Q15
