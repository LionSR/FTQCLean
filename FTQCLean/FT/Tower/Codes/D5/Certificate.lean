/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.PostCheck
import FTQCLean.FT.Tower.Post.CertificatePW
import FTQCLean.FT.Tower.Post.Select

/-!
# A postselected certificate for the `[[17, 1, 5]]` color code, given its error correction

The data of the gadgets of the `[[17, 1, 5]]` color code `tri17` with the verified preparations
`D5.zeroFrag` and `D5.plusFrag` (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7), accepted when every detector of the verification is trivial
(`D5.acc`), and the postselected certificate for `2` errors built from them.

* `D5.data`: the gadget data, for an error-correction fragment `ec` with its rule `ecTrack`
  (any fragment on the block and some ancillas), the transversal gates of `CSS.gadgets`, the
  decoder `D5.dec` of both measurements, and the preparations `D5.zeroFrag`, `D5.plusFrag` with
  the rule that tracks the propagated frame (an accepted branch has trivial detectors, so no
  correction is read from the record).
* `D5.prepZero_faultSetsPost`, `D5.prepPlus_faultSetsPost`: the postselected fault-set conditions
  of `CSS.ChecksPW`, from the kernel checks of `FTQCLean.FT.Tower.Codes.D5.PostCheck`.
* `D5.checksPW`: the checks of a postselected certificate for `2` errors, from the wide checks
  `CSS.ChecksCoreW` of the data and fault tolerance of its error correction.
* `D5.certificateP`: the postselected certificate for `2` errors.
* `D5.levelReduces`: one level of the threshold theorem with repeat-until-success preparations
  for `[[17, 1, 5]]`, with the constant `C(exRecBound + m · gateBound, 3)`.

**Scope restriction (error correction and wide checks not instantiated):** the wide checks
`CSS.ChecksCoreW (D5.data ec ecTrack) tri17.toCSSCode` (well-formedness, the rules read through
syndromes, the tableau certificates of all fragments) and fault tolerance of the error-correction
fragment are hypotheses of `D5.checksPW`; no error-correction fragment with verified ancillas
is written down here. The postselected preparation conditions, the distance and the decoders are
proved. Documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2, Theorem 14.6, Definitions 10.13 and 10.14; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

variable {E : Type} [Fintype E] [DecidableEq E]

/-- **The gadget data of the `[[17, 1, 5]]` color code with verified preparations** (Gottesman,
Section 13.1): the preparations `zeroFrag`, `plusFrag` with the rule that tracks the propagated
frame, the error-correction fragment `ec` with its rule `ecTrack`, and the decoder `dec` of both
measurements. -/
def data (ec : Frag (Fin 17 ⊕ E)) (ecTrack : Symp (Fin 17) F2 → (ec.Loc → F2) → Symp (Fin 17) F2) :
    Data where
  B := Fin 17
  bs := List.finRange 17
  nodup := List.nodup_finRange 17
  mem := List.mem_finRange
  GAnc := Fin 51
  EAnc := E
  sPow := 1
  prepZero := zeroFrag
  prepPlus := plusFrag
  trackZero f _ := restrictInl (zeroFrag.outFrame (extendInl f) 0)
  trackPlus f _ := restrictInl (plusFrag.outFrame (extendInl f) 0)
  ec := ec
  ecTrack := ecTrack
  decZ := dec
  decX := dec

variable (ec : Frag (Fin 17 ⊕ E)) (ecTrack : Symp (Fin 17) F2 → (ec.Loc → F2) → Symp (Fin 17) F2)

/-- **The acceptance rule of the verified preparations** (Gottesman, Section 13.1): a branch of
a preparation is accepted when every detector of its verification is trivial; the other
fragments accept every branch. -/
def acc : (k : Kind) → (((gadgets (data ec ecTrack)).gate k).Loc → F2) → Bool
  | .prep0 => accRule zeroDets
  | .prepPlus => accRule plusDets
  | _ => fun _ => true

/-- The fault-free preparations are accepted (Gottesman, Section 14.5.2). -/
theorem acc_zero (k : Kind) (_ : k.IsPrep) : acc ec ecTrack k 0 = true := by
  cases k
  case prep0 => exact accRule_zero _ _
  case prepPlus => exact accRule_zero _ _
  all_goals rfl

/-- The output of a branch of the preparation of `|0̄⟩` is its residual error on the block. -/
theorem faultOut_prep0 (F : ((gadgets (data ec ecTrack)).gate .prep0).Loc →
    Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) :
    (gadgets (data ec ecTrack)).faultOut .prep0 F = restrictInl (zeroFrag.outFrame 0 F) := by
  change restrictInl (zeroFrag.outFrame 0 F) +
    restrictInl (zeroFrag.outFrame (extendInl 0) 0) = _
  rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero, add_zero]

/-- The output of a branch of the preparation of `|+̄⟩` is its residual error on the block. -/
theorem faultOut_prepPlus (F : ((gadgets (data ec ecTrack)).gate .prepPlus).Loc →
    Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2) :
    (gadgets (data ec ecTrack)).faultOut .prepPlus F = restrictInl (plusFrag.outFrame 0 F) := by
  change restrictInl (plusFrag.outFrame 0 F) +
    restrictInl (plusFrag.outFrame (extendInl 0) 0) = _
  rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero, add_zero]

/-- **The postselected fault-set condition of the preparation of `|0̄⟩`** for `2` errors
(Gottesman, Definitions 10.13 and 10.14 with Section 13.1), in the form of `CSS.ChecksPW`. -/
theorem prepZero_faultSetsPost :
    ∀ S : Finset ((gadgets (data ec ecTrack)).gate .prep0).Loc, #S ≤ 2 →
    ∀ p, ((gadgets (data ec ecTrack)).gate .prep0).IsFaultSet S p →
      acc ec ecTrack .prep0 (((gadgets (data ec ecTrack)).gate .prep0).flipIn 0
          (((gadgets (data ec ecTrack)).gate .prep0).faultSet S p)) = true →
      PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) #S
          ((gadgets (data ec ecTrack)).faultOut .prep0
            (((gadgets (data ec ecTrack)).gate .prep0).faultSet S p)) ∧
        Decodes (blockHat 1 (zeroSpace tri17.toCSSCode)) 2
          ((gadgets (data ec ecTrack)).faultOut .prep0
            (((gadgets (data ec ecTrack)).gate .prep0).faultSet S p)) 0 := by
  intro S hS p hp ha
  erw [faultOut_prep0]
  exact zero_faultSetsPost S hS p hp ha

/-- **The postselected fault-set condition of the preparation of `|+̄⟩`** for `2` errors
(Gottesman, Definitions 10.13 and 10.14 with Section 13.1), in the form of `CSS.ChecksPW`. -/
theorem prepPlus_faultSetsPost :
    ∀ S : Finset ((gadgets (data ec ecTrack)).gate .prepPlus).Loc, #S ≤ 2 →
    ∀ p, ((gadgets (data ec ecTrack)).gate .prepPlus).IsFaultSet S p →
      acc ec ecTrack .prepPlus (((gadgets (data ec ecTrack)).gate .prepPlus).flipIn 0
          (((gadgets (data ec ecTrack)).gate .prepPlus).faultSet S p)) = true →
      PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) #S
          ((gadgets (data ec ecTrack)).faultOut .prepPlus
            (((gadgets (data ec ecTrack)).gate .prepPlus).faultSet S p)) ∧
        Decodes (blockHat 1 (plusSpace tri17.toCSSCode)) 2
          ((gadgets (data ec ecTrack)).faultOut .prepPlus
            (((gadgets (data ec ecTrack)).gate .prepPlus).faultSet S p)) 0 := by
  intro S hS p hp ha
  erw [faultOut_prepPlus]
  exact plus_faultSetsPost S hS p hp ha

/-- **The checks of the postselected certificate of `[[17, 1, 5]]` for `2` errors** (Gottesman,
Section 13.1 with Definitions 10.13 and 10.14): the postselected preparation conditions, the
distance `5` and the decoder are proved; the wide checks of the data and fault tolerance of its
error correction are the hypotheses.

**Scope restriction (error correction and wide checks not instantiated):** see the module
docstring and `docs/paper-gaps/agp05_postselected_preparation.tex`.

**Warning (hypothesis `hec` believed unsatisfiable):** `hec` asks for ECRP and ECCP of the
error-correction fragment on *every* branch. For a fragment that prepares verified ancillas
inline and does not branch, a rejected ancilla with one fault may leave an error of high weight
on the block, so `hec` is not expected to hold for any such fragment. Use the postselected form
in `FTQCLean/FT/Tower/Codes/D5/CertificateE.lean` (`D5.certificatePE`, `D5.levelReducesE`) instead.
-/
def checksPW (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode)
    (hec : (gadgets (data ec ecTrack)).ecGadget.IsFTEC tri17.toCSSCode.toStabCode.hat 2) :
    ChecksPW (data ec ecTrack) tri17.toCSSCode 2 where
  toChecksCoreW := core
  dist := distGE_five
  decZ_dual := dec_dual
  decX_dual := dec_dual
  ec := hec
  acc := acc ec ecTrack
  acc_zero := acc_zero ec ecTrack
  prepZero_faultSetsPost := prepZero_faultSetsPost ec ecTrack
  prepPlus_faultSetsPost := prepPlus_faultSetsPost ec ecTrack

/-- **The postselected certificate of `[[17, 1, 5]]` for `2` errors** (Gottesman, Section 13.1
and Section 14.5.2), from the wide checks of the data and fault tolerance of its error
correction.

**Scope restriction (error correction and wide checks not instantiated):** see the module
docstring and `docs/paper-gaps/agp05_postselected_preparation.tex`.

**Warning (hypothesis `hec` believed unsatisfiable):** `hec` asks for ECRP and ECCP of the
error-correction fragment on *every* branch. For a fragment that prepares verified ancillas
inline and does not branch, a rejected ancilla with one fault may leave an error of high weight
on the block, so `hec` is not expected to hold for any such fragment. Use the postselected form
in `FTQCLean/FT/Tower/Codes/D5/CertificateE.lean` (`D5.certificatePE`, `D5.levelReducesE`) instead.
-/
noncomputable def certificateP (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode)
    (hec : (gadgets (data ec ecTrack)).ecGadget.IsFTEC tri17.toCSSCode.toStabCode.hat 2) :
    (gadgets (data ec ecTrack)).CertificateP 2 :=
  certificatePW tri17.isSelfDual (checksPW ec ecTrack core hec)

/-- The preparation fragments of `[[17, 1, 5]]` have at least `3` locations. -/
theorem three_le_card_prep (k : Kind) (hk : k.IsPrep) :
    2 + 1 ≤ Fintype.card ((gadgets (data ec ecTrack)).gate k).Loc := by
  cases k
  case prep0 =>
    have h : zeroOps.length = 306 := by decide +kernel
    change 3 ≤ Fintype.card zeroFrag.Loc
    rw [← Nat.card_eq_fintype_card]
    change 3 ≤ Nat.card (Fin zeroOps.length)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, h]
    norm_num
  case prepPlus =>
    have h : plusOps.length = 306 := by decide +kernel
    change 3 ≤ Fintype.card plusFrag.Loc
    rw [← Nat.card_eq_fintype_card]
    change 3 ≤ Nat.card (Fin plusOps.length)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, h]
    norm_num
  all_goals exact absurd hk id

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **One level of the threshold theorem for `[[17, 1, 5]]` with repeat-until-success
preparations** (Gottesman, Theorem 14.6 with Section 14.5.2 and eq. (14.54);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §7 and §9): with `m + 1 ≥ 3` attempts of the
verified preparations, adversarial noise of rate `q` on the compiled circuit is simulated by
adversarial noise of rate `C(exRecBound + m · gateBound, 3) q ^ 3` on `C`.

**Scope restriction (error correction and wide checks not instantiated; deterministic
acceptance; one level):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`.

**Warning (hypothesis `hec` believed unsatisfiable):** `hec` asks for ECRP and ECCP of the
error-correction fragment on *every* branch. For a fragment that prepares verified ancillas
inline and does not branch, a rejected ancilla with one fault may leave an error of high weight
on the block, so `hec` is not expected to hold for any such fragment. Use the postselected form
in `FTQCLean/FT/Tower/Codes/D5/CertificateE.lean` (`D5.certificatePE`, `D5.levelReducesE`) instead.
-/
theorem levelReduces (core : ChecksCoreW (data ec ecTrack) tri17.toCSSCode)
    (hec : (gadgets (data ec ecTrack)).ecGadget.IsFTEC tri17.toCSSCode.toStabCode.hat 2)
    (C : Circ Out) {m : ℕ} (hm : 2 ≤ m) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((gadgets (data ec ecTrack)).selModel C m (acc ec ecTrack)) (pauliModel C) q
      (((gadgets (data ec ecTrack)).exRecBound +
        m * (gadgets (data ec ecTrack)).gateBound).choose 3 * q ^ 3) :=
  (certificateP ec ecTrack core hec).levelReduces_selModel hm
    (three_le_card_prep ec ecTrack) hC hq

end FTQCLean.Tower.D5
