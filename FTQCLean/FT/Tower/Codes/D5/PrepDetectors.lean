/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.Core

/-!
# The detectors of the verified preparations vanish on the fault-free records

The verification of the preparation of `|0̄⟩` (resp. `|+̄⟩`) of the `[[17, 1, 5]]` gadgets reads
the parities `D5.zeroDets` (resp. `D5.plusDets`) of its record (Gottesman, Section 13.1). Each of
them is a detector: a product of elements of the stabilizer tableau run of the fragment from its
fresh input with Pauli part `1` (checked by `CSS.WNumbering.detOK`, one kernel decision per
fragment). A record of nonzero ideal law is detector-consistent
(`Tableau.mem_detRecords_of_ne_zero`), so the parities vanish on it. Since the parities are
linear, the verification rule on a fault-free record shifted by a flip is the rule on the flip
(`D5.acc_add_of_recLaw_ne_zero`): this is the hypothesis `hprep` of
`Gadgets.CertificatePE.exists_siteAcc_succ_iff` for the record rules `accRec = acc`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.1 and
14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main statements

* `FTQCLean.Tower.D5.detVal_eq_zero_of_recLaw_ne_zero_zero`,
  `FTQCLean.Tower.D5.detVal_eq_zero_of_recLaw_ne_zero_plus`: the parities of the verifications
  vanish on the fault-free records.
* `FTQCLean.Tower.D5.acc_add_of_recLaw_ne_zero`: the verification rules read the flip only.
-/

set_option Elab.async false

open Finset Matrix

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS _root_.FTQCLean.Tower.Tableau Noiseless

/-- **The parities of the verification of `|0̄⟩` are detectors** of its fragment. -/
theorem detOK_zero : wNum.detOK faceChecks allL .prep0 zeroDets = true := by
  decide +kernel

/-- **The parities of the verification of `|+̄⟩` are detectors** of its fragment. -/
theorem detOK_plus : wNum.detOK faceChecks allL .prepPlus plusDets = true := by
  decide +kernel

/-- A record of nonzero ideal law of a preparation fragment is detector-consistent for the
initial tableau of its fresh input. -/
theorem mem_detRecords_of_recLaw_ne_zero (k : Kind) (hk : k.IsPrep)
    (s : ((data ecFrag ecTrack).gate k).Loc → F2)
    (hs : ((data ecFrag ecTrack).gate k).recLaw s ≠ 0) :
    s ∈ detRecords ((data ecFrag ecTrack).gate k) (Fin k.arity)
      ((wNum.S0 faceChecks allL k).map (decP (wNum.NG k))) := by
  have hin := wNum.kindOK_in (kindOK_wNum k)
  erw [Numbering.HIn_of_prep _ hk, Numbering.S0_of_prep _ hk] at hin
  erw [Numbering.S0_of_prep _ hk]
  refine mem_detRecords_of_ne_zero _ _ (Numbering.gFr (D := data ecFrag ecTrack) k) s
    (fun e he => wNum.fixes_S0f k hin e he _) fun h0 => hs ?_
  rw [Frag.recLaw_eq_vecNormSq, ← encLoc_fresh_mulVec (B := (data ecFrag ecTrack).B)
    (A := (data ecFrag ecTrack).GAnc) (n := k.arity),
    mulVec_mulVec]
  change vecNormSq ((((data ecFrag ecTrack).gate k).locOp s *
    Numbering.gFr (D := data ecFrag ecTrack) k) *ᵥ
    Pi.single 0 1) = 0
  rw [h0, zero_mulVec]
  simp [vecNormSq]

/-- The parity at a list of positions of a record of a fragment numbered by its positions. -/
theorem sgnBit_posRec_eq (L : List RawOp) {N : Num (Fin 1 × Fin 17 ⊕ Fin 51)}
    (h : ∀ o ∈ L, N.Valid o) (s : Fin L.length → F2) (d : List ℕ) :
    sgnBit d (Frag.posOfLoc (N.frag L h) s) = (d.map (F2.ext0 s)).sum := by
  have hlen : (N.frag L h).order.length = L.length := List.length_finRange
  unfold sgnBit
  congr 1
  refine List.map_congr_left fun n _ => ?_
  simp only [Frag.posOfLoc, F2.ext0]
  split_ifs with h1 h2 h2
  · exact congrArg s (Fin.ext (congrArg Fin.val (List.getElem_finRange (n := L.length) h1)))
  · exact absurd (hlen ▸ h1) h2
  · exact absurd (hlen.symm ▸ h2) h1
  · rfl

/-- **The parities of the verification of `|0̄⟩` vanish on its fault-free records.** -/
theorem detVal_eq_zero_of_recLaw_ne_zero_zero (s : zeroFrag.Loc → F2)
    (hs : zeroFrag.recLaw s ≠ 0) : detVal zeroDets s = 0 := by
  have h := wNum.sgnBit_eq_zero_of_detOK faceChecks allL .prep0 zeroDets detOK_zero
    (mem_detRecords_of_recLaw_ne_zero .prep0 trivial s hs)
  funext i
  exact (sgnBit_posRec_eq (N := numP) _ valid_zeroOps s _).symm.trans
    (h _ (List.getElem_mem _))

/-- **The parities of the verification of `|+̄⟩` vanish on its fault-free records.** -/
theorem detVal_eq_zero_of_recLaw_ne_zero_plus (s : plusFrag.Loc → F2)
    (hs : plusFrag.recLaw s ≠ 0) : detVal plusDets s = 0 := by
  have h := wNum.sgnBit_eq_zero_of_detOK faceChecks allL .prepPlus plusDets detOK_plus
    (mem_detRecords_of_recLaw_ne_zero .prepPlus trivial s hs)
  funext i
  exact (sgnBit_posRec_eq (N := numP) _ valid_plusOps s _).symm.trans
    (h _ (List.getElem_mem _))

/-- A rule reading parities that vanish on `s` reads `s + f` as `f`. -/
theorem accRule_add_of_detVal_eq_zero (ds : List (List ℕ)) {n : ℕ} {s : Fin n → F2}
    (hs : detVal ds s = 0) (f : Fin n → F2) : accRule ds (s + f) = accRule ds f := by
  simp only [accRule, detVal_add, hs, zero_add]

/-- **The verification rules read the flip only** (Gottesman, Section 13.1): on a record `s` of
nonzero ideal law of a preparation fragment, the rule `acc` on `s + f` is the rule on `f`. This
is the hypothesis `hprep` of `Gadgets.CertificatePE.exists_siteAcc_succ_iff` for the record rules
`accRec = acc`. -/
theorem acc_add_of_recLaw_ne_zero (k : Kind) (hk : k.IsPrep)
    (s f : ((gadgets (data ecFrag ecTrack)).gate k).Loc → F2)
    (hs : ((gadgets (data ecFrag ecTrack)).gate k).recLaw s ≠ 0) :
    acc ecFrag ecTrack k (s + f) = acc ecFrag ecTrack k f := by
  cases k
  case prep0 =>
    exact accRule_add_of_detVal_eq_zero _ (detVal_eq_zero_of_recLaw_ne_zero_zero s hs) f
  case prepPlus =>
    exact accRule_add_of_detVal_eq_zero _ (detVal_eq_zero_of_recLaw_ne_zero_plus s hs) f
  all_goals exact absurd hk id

end FTQCLean.Tower.D5
