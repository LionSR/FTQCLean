/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.CertificateEC
import FTQCLean.FT.Tower.Codes.D5.WCheckG
import FTQCLean.FT.Tower.Codes.D5.WellFormed

/-!
# The wide checks of the `[[17, 1, 5]]` gadgets, and one level without hypotheses

The value `D5.core : CSS.ChecksCoreW (D5.data D5.ecFrag D5.ecTrack) tri17.toCSSCode`, the last
hypothesis of `D5.levelReducesEC`:

* well-formedness of the preparations and of error correction
  (`FTQCLean.FT.Tower.Codes.D5.WellFormed`);
* the logical operator `L = 1̄` on all seventeen qubits, the decoder `D5.dec` read through the
  face syndromes (`D5.decRule`), and the parity checks of `C_X` (the faces, `D5.enc_checks`);
* the rules: the preparations track the propagated frame only (the zero rule, no parity of the
  record read), error correction reads the face syndromes `D5.dEC` of its two strings of
  outcomes (`D5.ruleEC`, `D5.ec_syn`);
* the wide numbering `D5.wNum` and its finite checks `D5.kindOK_wNum`, `D5.ecOK_wNum`, decided
  by the kernel in `FTQCLean.FT.Tower.Codes.D5.WCheckG` and `FTQCLean.FT.Tower.Codes.D5.WCheckE`.

With it, one level of the threshold theorem for `[[17, 1, 5]]` with Steane error correction by
verified ancillas holds with no hypothesis on the gadgets (`D5.levelReduces_three`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3.1, 13.1,
14.5.2, Theorem 14.6; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9.

## Main definitions

* `FTQCLean.Tower.D5.decRule`, `FTQCLean.Tower.D5.core`.

## Main statements

* `FTQCLean.Tower.D5.levelReduces_three`: one level at the rate `92231275465 q ^ 3`.
* `FTQCLean.Tower.D5.levelReduces_three_lt`: the rate is below `q` for `0 < q ≤ 1 / 350000`.
-/

open Finset Matrix

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

/-! ### The code -/

/-- **The decoder `D5.dec`, read through the face syndromes**: the logical parity of the word
plus the parity of the coset leader of its syndrome. -/
def decRule : SynRule (Fin 17 → F2) (Fin 8 → F2) F2 where
  lin := (dotL (1 : Fin 17 → F2)).toAddMonoidHom
  syn := (mulVecLin H).toAddMonoidHom
  corr s := dotL 1 (synDec s)
  corr_zero := by rw [synDec_zero, map_zero]

theorem dec_eq_decRule (u : Fin 17 → F2) : dec u = decRule.eval u := by
  rw [SynRule.eval, dec, map_add]
  rfl

theorem mulVec_eq_zero_of_faces (u : Fin 17 → F2)
    (h : ∀ ch ∈ faceChecks, (ch.map u).sum = 0) : H *ᵥ u = 0 := by
  funext f
  rw [mulVec_apply_eq]
  exact h _ (List.mem_map.2 ⟨f, List.mem_finRange f, rfl⟩)

theorem sum_map_add_smul_one (l : List (Fin 17)) (y : Fin 17 → F2) (w : F2) :
    (l.map (y + w • (1 : Fin 17 → F2))).sum = (l.map y).sum + (l.length : F2) * w := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_succ, Pi.add_apply,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    ring

theorem length_faceL_cast (f : Fin 8) : ((faceL f).length : F2) = 0 := by
  revert f
  decide +kernel

/-- **The cosets `C_X` and `1̄ + C_X` are cut out by the faces and the logical parity.** -/
theorem enc_checks (y : Fin 17 → F2) (w : F2) :
    y + w • (1 : Fin 17 → F2) ∈ tri17.toCSSCode.C_X ↔
      (∀ ch ∈ faceChecks, (ch.map y).sum = 0) ∧ (allL.map y).sum + w = 0 := by
  rw [mem_C_iff]
  have h17 : ((List.finRange 17).length : F2) = 1 := by decide
  simp only [sum_map_add_smul_one, length_faceL_cast, zero_mul, add_zero, h17, one_mul,
    faceChecks, List.forall_mem_map, List.mem_finRange, forall_const, allL]

/-! ### The rule of error correction -/

theorem order_getElem?_tl : ∀ i : Fin 17, ∀ k : Fin 4,
    ecFrag.order[612 + 4 * i.val + k.val]? = some (tl i k) := by
  decide +kernel

theorem posRec_tl (t : ecFrag.Loc → F2) (i : Fin 17) (k : Fin 4) :
    Frag.posOfLoc ecFrag t (612 + 4 * i.val + k.val) = t (tl i k) := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 (order_getElem?_tl i k)
  simp only [Frag.posOfLoc, h, ↓reduceDIte, e]

theorem posRec_strX (t : ecFrag.Loc → F2) (i : Fin 17) :
    Frag.posOfLoc ecFrag t (612 + 4 * i.val + 1) = strX t i :=
  posRec_tl t i 1

theorem posRec_strZ (t : ecFrag.Loc → F2) (i : Fin 17) :
    Frag.posOfLoc ecFrag t (612 + 4 * i.val + 3) = strZ t i :=
  posRec_tl t i 3

/-- **The syndrome of the rule of error correction vanishes when the parities `D5.dEC` do.** -/
theorem ec_syn (t : ecFrag.Loc → F2)
    (h : ∀ d ∈ dEC, Tableau.sgnBit d (Frag.posOfLoc ecFrag t) = 0) : ruleEC.syn t = 0 := by
  have hX : ∀ f, (H *ᵥ strX t) f = 0 := fun f => by
    rw [mulVec_apply_eq,
      ← h (dX f) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange f)))]
    simp only [Tableau.sgnBit, dX, List.map_map, Function.comp_def, posRec_strX]
  have hZ : ∀ f, (H *ᵥ strZ t) f = 0 := fun f => by
    rw [mulVec_apply_eq,
      ← h (dZ f) (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange f)))]
    simp only [Tableau.sgnBit, dZ, List.map_map, Function.comp_def, posRec_strZ]
  exact Prod.ext (funext hX) (funext hZ)

/-! ### The wide checks -/

/-- **The wide checks of the `[[17, 1, 5]]` gadgets** with Steane error correction by verified
ancillas (`CSS.ChecksCoreW`): every field is proved, the finite checks by kernel decisions. -/
def core : ChecksCoreW (data ecFrag ecTrack) tri17.toCSSCode where
  prepZeroWF := prepWF_zero
  prepPlusWF := prepWF_plus
  ecWF := ecWF
  L := 1
  L_mem := tri17.one_mem_dual_C_X
  sPow_odd := Nat.cast_one
  decZ_V := dec_V
  decX_V := dec_V
  decZ_logical := dec_logical
  decX_logical := dec_logical
  SZero := Unit
  SPlus := Unit
  SEC := (Fin 8 → F2) × (Fin 8 → F2)
  SDecZ := Fin 8 → F2
  SDecX := Fin 8 → F2
  ruleZero := 0
  rulePlus := 0
  ruleEC := ruleEC
  ruleDecZ := decRule
  ruleDecX := decRule
  trackZero_eq f r := by
    rw [SynRule.eval_zero_rule, add_zero]
    rfl
  trackPlus_eq f r := by
    rw [SynRule.eval_zero_rule, add_zero]
    rfl
  ecTrack_eq _ _ := rfl
  decZ_eq := dec_eq_decRule
  decX_eq := dec_eq_decRule
  L_dot := by decide
  checks := faceChecks
  lg := allL
  enc_checks := enc_checks
  N := wNum
  dZero := []
  dPlus := []
  dEC := dEC
  zero_syn _ _ := rfl
  zero_lin _ _ := rfl
  plus_syn _ _ := rfl
  plus_lin _ _ := rfl
  ec_syn := ec_syn
  ec_lin _ _ := rfl
  decZ_syn u h := mulVec_eq_zero_of_faces u h
  decX_syn u h := mulVec_eq_zero_of_faces u h
  chk := kindOK_wNum
  chk_ec := ecOK_wNum

/-! ### One level -/

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **One level of the threshold theorem for `[[17, 1, 5]]` with Steane error correction by
verified ancillas, without hypotheses on the gadgets** (Gottesman, Theorem 14.6 with
Sections 13.1 and 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9): with
three attempts of every verified ancilla, adversarial noise of rate `q` on the compiled circuit
with repeat-until-success ancillas is simulated by adversarial noise of rate
`92231275465 q ^ 3 = C(3 · 2737, 3) q ^ 3` on `C`.

**Scope restriction (deterministic acceptance; one level):** acceptance is a deterministic
function of the record flip of the faults, and only one level is composed; see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReduces_three (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((gadgets (data ecFrag ecTrack)).selModelE C 2 ecSelG (acc ecFrag ecTrack)
      ecAcc) (pauliModel C) q (92231275465 * q ^ 3) :=
  levelReducesEC_three core C hC hq

/-- **The pseudo-threshold of one level for `[[17, 1, 5]]`** (Gottesman, Section 14.5.2): for
`0 < q ≤ 1 / 350000`, one level maps noise of rate `q` to noise of a rate `92231275465 q ^ 3`
below `q`.

**Scope restriction (deterministic acceptance; one level):** see `D5.levelReduces_three`. -/
theorem levelReduces_three_lt (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 < q)
    (hq' : q ≤ 1 / 350000) :
    LevelReduces I ((gadgets (data ecFrag ecTrack)).selModelE C 2 ecSelG (acc ecFrag ecTrack)
      ecAcc) (pauliModel C) q (92231275465 * q ^ 3) ∧ 92231275465 * q ^ 3 < q :=
  ⟨levelReduces_three C hC hq.le, oneLevelRate_lt hq hq'⟩

end FTQCLean.Tower.D5
