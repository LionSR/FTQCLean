/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.ECSelAttempt
import FTQCLean.FT.Tower.Post.SelLevelAcc

/-!
# The verified ancillas of `[[17, 1, 5]]` error correction are prepared first, on ancillas

The two conditions under which the attempts of the verified ancillas of error correction are
blocks on fresh qubits of the encoded circuit (`Gadgets.ecBlock`), for the error-correction
fragment `D5.ecFrag` (Gottesman, Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§7): its selected locations, the preparations of `|0̄⟩` and `|+̄⟩`, act on ancillas only
(`D5.ecSel_anc`) and come before every other location (`D5.ecSel_first`).

With them, the hypothesis `hec` of `Gadgets.CertificatePE.exists_siteAcc_succ_iff` for the
record rule `ecAccRec` follows from the identity `ecAccRec (s + f) = D5.ecAccFlip f` on the
fault-free records `s` of the selected locations (`D5.ecAccRec_add_flip`), through
`D5.ecSelRec`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1 and
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main statements

* `FTQCLean.Tower.D5.ecSel_anc`, `FTQCLean.Tower.D5.ecSel_first`.
* `FTQCLean.Tower.D5.ecAccRec_add_flip`.
-/

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- **The verified ancillas act on ancillas only**: every qubit of a selected location of
error correction is an ancilla. -/
theorem ecSel_anc : ∀ e, ecSelG e →
    ∀ j, (((gadgets (data ecFrag ecTrack)).ec.op e).qubit j).isRight := by
  have hz : ∀ q, (zEmb q).isRight := fun q => by rcases q with _ | _ <;> rfl
  have hp : ∀ q, (pEmb q).isRight := fun q => by rcases q with _ | _ <;> rfl
  rintro (y | y | ⟨i, k⟩) h j
  · exact hz _
  · exact hp _
  · exact absurd h (by simp [ecSelG, ecSel, isPrepLoc])

/-- **The verified ancillas are prepared first**: in the time order of error correction, no
selected location comes after a location that is not selected. -/
theorem ecSel_first :
    (gadgets (data ecFrag ecTrack)).ec.order.Pairwise fun e e' => ecSelG e' → ecSelG e := by
  rw [show (gadgets (data ecFrag ecTrack)).ec.order = prepOrder ++ tailOrder from rfl]
  refine List.pairwise_append.2 ⟨?_, ?_, fun a ha _ _ _ => sel_of_mem_prepOrder ha⟩
  · exact List.pairwise_of_forall_mem_list fun a ha _ _ _ => sel_of_mem_prepOrder ha
  · exact List.pairwise_of_forall_mem_list fun _ _ b hb h => absurd h (not_mem_tailOrder hb)

/-- **The rule of the verified ancillas on records** (Gottesman, Section 13.1): a record rule
`ecAccRec` with `ecAccRec (s + f) = D5.ecAccFlip f` on the fault-free records `s` of the
selected locations gives `ecAccRec (s + flip φ) = D5.ecAcc φ` for faults `φ` on their qubits, the
hypothesis `hec` of `Gadgets.CertificatePE.exists_siteAcc_succ_iff`. -/
theorem ecAccRec_add_flip (ecAccRec : ({e // ecSelG e} → F2) → Bool)
    (hbase : ∀ s f : ((gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc).Loc → F2,
      ((gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc).recLaw s ≠ 0 →
      ecAccRec (s + f) = ecAccFlip f)
    (s : ((gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc).Loc → F2)
    (φ : {e // ecSelG e} → Symp ((gadgets (data ecFrag ecTrack)).B ⊕
      (gadgets (data ecFrag ecTrack)).EAnc) F2)
    (hs : ((gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc).recLaw s ≠ 0)
    (hφ : ∀ a, Symp.support (φ a) ⊆ ((gadgets (data ecFrag ecTrack)).ec.op a.val).support) :
    ecAccRec (s + ((gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc).flip
      fun a => Symp.comap Sum.inr (φ a)) = ecAcc φ := by
  rw [hbase s _ hs, ecAcc_eq_ecAccFlip φ hφ]
  refine congrArg ecAccFlip (funext fun a => ?_)
  exact (((gadgets (data ecFrag ecTrack)).selAncBlock ecSelG ecSel_anc).flip_loc φ hφ a).symm.trans
    (congrFun ((ecFrag.restrict ecSel).flipIn_zero φ).symm a)

end FTQCLean.Tower.D5
