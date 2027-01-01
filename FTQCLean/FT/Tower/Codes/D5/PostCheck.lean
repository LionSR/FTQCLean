/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.PostPrep
import FTQCLean.FT.Tower.Codes.D5.PostSigs

/-!
# The postselected PPP and PCP of the verified preparations of the `[[17, 1, 5]]` color code

The kernel evaluation of the postselected check (`Post.postCheck2`) on the encoded single-fault
signatures of the verified preparations `D5.zeroFrag` (`|0̄⟩`, the tree `A, X, Z(X)` of
`tools/d5_design/post_design.py`) and `D5.plusFrag` (its Hadamard dual), and the conclusions:

* `D5.zero_faultSetsPost`, `D5.plus_faultSetsPost`: every set of at most `2` faulty locations
  whose record flip is accepted by the verification (`D5.accRule`) leaves on the block a residual
  error that passes the `#S`-filter of the code and decodes with `2` errors to the stabilizer
  space of `|0̄⟩` (resp. `|+̄⟩`): the postselected PPP and PCP for `t = 2` (Gottesman, Definitions
  10.13 and 10.14 with Section 13.1).

The single-fault signatures come from one backward sweep of each fragment (`3468` entries); the
kernel checks that their sorted distinct values are the `963` numbers of `D5.zeroSigs` (resp.
`D5.plusSigs`), and then tests the `52` accepted single faults and the pairs of distinct
signatures with equal detector values (`1538` of them, inside runs of the sorted list). This
replaces, for these fragments, the hypotheses of `FTQCLean.FT.Tower.Post.Verified` (the filters of
the verifiers and the coincidence condition on the encoders): the conclusion is checked directly
on the fragment.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Definitions 10.7, 10.8, 10.13 and 10.14; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

/-- The distinct single-fault signatures of the preparation of `|0̄⟩` are `zeroSigs` (kernel
evaluation of the backward sweep). -/
theorem zero_sigs :
    Post.uniqAdj (Post.msort 20 (sweepSigs (sweepFs gsZ zeroDets) zeroOps)) = zeroSigs := by
  decide +kernel

/-- The distinct single-fault signatures of the preparation of `|+̄⟩` are `plusSigs`. -/
theorem plus_sigs :
    Post.uniqAdj (Post.msort 20 (sweepSigs (sweepFs gsP plusDets) plusOps)) = plusSigs := by
  decide +kernel

/-- The kernel check of the accepted single faults and pairs of the preparation of `|0̄⟩`. -/
theorem zero_check : Post.postCheck2 17 goodZ zeroSigs = true := by
  decide +kernel

/-- The kernel check of the accepted single faults and pairs of the preparation of `|+̄⟩`. -/
theorem plus_check : Post.postCheck2 17 goodP plusSigs = true := by
  decide +kernel

/-- **The postselected PPP and PCP of the verified `|0̄⟩` for two faults** (Gottesman, Definitions
10.13 and 10.14 with Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7): a set
of at most `2` faulty locations of `zeroFrag` whose record flip is accepted leaves a residual
error that passes the `#S`-filter and decodes with `2` errors to the stabilizer space of `|0̄⟩`. -/
theorem zero_faultSetsPost : ∀ S : Finset zeroFrag.Loc, #S ≤ 2 → ∀ p, zeroFrag.IsFaultSet S p →
    accRule zeroDets (zeroFrag.flipIn 0 (zeroFrag.faultSet S p)) = true →
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) #S
        (restrictInl (zeroFrag.outFrame 0 (zeroFrag.faultSet S p))) ∧
      Decodes (blockHat 1 (zeroSpace tri17.toCSSCode)) 2
        (restrictInl (zeroFrag.outFrame 0 (zeroFrag.faultSet S p))) 0 :=
  zeroFrag.faultSetsPost_of_check2 (fun F => restrictInl (zeroFrag.outFrame 0 F))
    (resHom zeroOps valid_zeroOps) (detHom zeroOps valid_zeroOps zeroDets)
    (fun F => ((AddMonoidHom.comp_apply _ _ F).trans
      (congrArg restrictHom (Frag.faultFrameHom_apply _ F))).symm)
    (fun F => accRule zeroDets (zeroFrag.flipIn 0 F) = true)
    (fun _ h => detVal_eq_zero_of_accRule h) _ _ (enc gsZ) (enc_zero gsZ _)
    (enc_add gsZ length_gsZ) 17 (enc_shiftRight gsZ length_gsZ) zeroSigs
    (fun x hx => by
      rw [← zero_sigs]
      exact Post.mem_uniqAdj _ (Post.mem_msort _ _
        (mem_sweepSigs_enc zeroOps valid_zeroOps zeroDets gsZ length_gsZ isBlk_gsZ x hx)))
    goodZ goodZ_sound (Post.postCheck2_sound zero_check)

/-- **The postselected PPP and PCP of the verified `|+̄⟩` for two faults** (Gottesman, Definitions
10.13 and 10.14 with Section 13.1). -/
theorem plus_faultSetsPost : ∀ S : Finset plusFrag.Loc, #S ≤ 2 → ∀ p, plusFrag.IsFaultSet S p →
    accRule plusDets (plusFrag.flipIn 0 (plusFrag.faultSet S p)) = true →
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) #S
        (restrictInl (plusFrag.outFrame 0 (plusFrag.faultSet S p))) ∧
      Decodes (blockHat 1 (plusSpace tri17.toCSSCode)) 2
        (restrictInl (plusFrag.outFrame 0 (plusFrag.faultSet S p))) 0 :=
  plusFrag.faultSetsPost_of_check2 (fun F => restrictInl (plusFrag.outFrame 0 F))
    (resHom plusOps valid_plusOps) (detHom plusOps valid_plusOps plusDets)
    (fun F => ((AddMonoidHom.comp_apply _ _ F).trans
      (congrArg restrictHom (Frag.faultFrameHom_apply _ F))).symm)
    (fun F => accRule plusDets (plusFrag.flipIn 0 F) = true)
    (fun _ h => detVal_eq_zero_of_accRule h) _ _ (enc gsP) (enc_zero gsP _)
    (enc_add gsP length_gsP) 17 (enc_shiftRight gsP length_gsP) plusSigs
    (fun x hx => by
      rw [← plus_sigs]
      exact Post.mem_uniqAdj _ (Post.mem_msort _ _
        (mem_sweepSigs_enc plusOps valid_plusOps plusDets gsP length_gsP isBlk_gsP x hx)))
    goodP goodP_sound (Post.postCheck2_sound plus_check)

end FTQCLean.Tower.D5
