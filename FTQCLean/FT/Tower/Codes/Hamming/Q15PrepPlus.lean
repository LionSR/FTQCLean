/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepPlusSeg1
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepPlusSeg2
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepPlusSeg3

/-!
# One fault of the preparation of `|+̄…+̄⟩` of `Q_4`

The single-fault property of the verified preparation of `|+̄…+̄⟩` of the `[[15, 7, 3]]` quantum
Hamming code `Q_4` (Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section
12.3 for the conjugate preparation, and Definitions 10.10–10.11 for one fault; Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Gadgets"): the output of a branch is the residual error of the
faults plus the `Z` correction of the class of the check blocks when they agree
(`Q15.rulePlus`), the encoded signatures of the single faults come from one backward sweep of
the fragment, and the kernel decides the test `Q15.goodP` on each of them.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.prepPlus_single`: one fault of the preparation of `|+̄…+̄⟩`.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The preparation of `|+̄…+̄⟩` -/

/-- The encoding of a signature of the preparation of `|+̄…+̄⟩`. -/
def cPlus (m : Symp (Fin 1 × Fin (blockLen 4)) F2 × ((Fin 11 → F2) × (Fin 11 → F2))) : ℕ :=
  encP (clsV (bz m.1)) (synV (bx m.1)) m.2.1 m.2.2

set_option maxRecDepth 4000 in
theorem cPlus_sig (F : (prepPlusFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    cPlus (sigP (prepPlus 4) (valid_prepPlus 4 hn) F) =
      (prepNum 4 hn).absEnc (prepPlus 4) (valid_prepPlus 4 hn) plusFs F := by
  unfold Num.absEnc plusFs
  rw [List.map_append, bitsOf_append, List.map_append, bitsOf_append, List.map_append,
    bitsOf_append]
  rw [bitsOf_zClsP, bitsOf_xSynP, bitsOf_clsF, bitsOf_clsF]
  simp only [List.length_map, zClsP, xSynP, clsF, List.length_finRange]
  rfl

/-- **The test of the single faults of the preparation of `|+̄…+̄⟩`**, from the kernel tests of
its three segments. -/
theorem plusSigs_good : (sweepSigs plusFs (prepPlus 4)).all goodP = true := by
  have hL : (prepPlus 4).length = 189 := length_four.2.1
  have h3 := tailOK_length plusFs goodP (prepPlus 4)
  rw [hL] at h3
  exact all_sweepSigs_of_tailOK (tailOK_of_segOK (by omega) (by omega) plusSeg1
    (tailOK_of_segOK (by omega) (by omega) plusSeg2 (tailOK_of_segOK (by omega) (by omega)
      plusSeg3 h3)))

/-- **The output of the preparation of `|+̄…+̄⟩` with faults `F`**: the residual error of the
faults plus the correction read from the classes of the check blocks. -/
theorem faultOut_prepPlus (F : ((gadgets data).gate .prepPlus).Loc →
    Symp (Fin Kind.prepPlus.arity × (gadgets data).B ⊕ (gadgets data).GAnc) F2) :
    (gadgets data).faultOut .prepPlus F = restrictInl ((prepPlusFrag 4 hn).outFrame 0 F) +
      rulePlus.corr (rulePlus.syn ((prepPlusFrag 4 hn).flipIn 0 F)) := by
  change restrictInl ((prepPlusFrag 4 hn).outFrame 0 F) +
    (restrictInl ((prepPlusFrag 4 hn).outFrame (extendInl 0) 0) +
      rulePlus.eval ((prepPlusFrag 4 hn).flipIn 0 F + (prepPlusFrag 4 hn).flipIn (extendInl 0) 0)) =
    _
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero,
    add_zero, zero_add, SynRule.eval]
  change _ + ((0 : _ →+ _) _ + _) = _
  rw [AddMonoidHom.zero_apply, zero_add]

/-- The output of the preparation of `|+̄…+̄⟩` with faults `F`, on its block. -/
def outPlus (F : (prepPlusFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) : Symp (Fin 1 × Fin (blockLen 4)) F2 :=
  restrictInl ((prepPlusFrag 4 hn).outFrame 0 F) +
    rulePlus.corr (rulePlus.syn ((prepPlusFrag 4 hn).flipIn 0 F))

theorem rulePlus_corr (u : (Fin 11 → F2) × (Fin 11 → F2)) :
    rulePlus.corr u = if u.1 = u.2 then zOn (repc u.1) else 0 := rfl

theorem rulePlus_syn_apply (ρ : (prepPlusFrag 4 hn).Loc → F2) :
    rulePlus.syn ρ = (clsV (strAt (prepPlus 4).length 144 ρ),
      clsV (strAt (prepPlus 4).length 174 ρ)) := rfl

theorem bz_add_rulePlus (A : Symp (Fin 1 × Fin (blockLen 4)) F2)
    (ρ : (prepPlusFrag 4 hn).Loc → F2) :
    bz (A + rulePlus.corr (rulePlus.syn ρ)) = bz A +
      if clsV (strAt (prepPlus 4).length 144 ρ) = clsV (strAt (prepPlus 4).length 174 ρ) then
        repc (clsV (strAt (prepPlus 4).length 144 ρ)) else 0 := by
  rw [bz_add, rulePlus_corr, rulePlus_syn_apply]
  split_ifs
  · rfl
  · rfl

theorem bx_add_rulePlus (A : Symp (Fin 1 × Fin (blockLen 4)) F2)
    (ρ : (prepPlusFrag 4 hn).Loc → F2) :
    bx (A + rulePlus.corr (rulePlus.syn ρ)) = bx A := by
  rw [bx_add, rulePlus_corr]
  split_ifs
  · exact add_zero _
  · exact add_zero _

theorem bz_outPlus (F : (prepPlusFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bz (outPlus F) = bz (sigP (prepPlus 4) (valid_prepPlus 4 hn) F).1 +
        if (sigP (prepPlus 4) (valid_prepPlus 4 hn) F).2.1 =
            (sigP (prepPlus 4) (valid_prepPlus 4 hn) F).2.2 then
          repc (sigP (prepPlus 4) (valid_prepPlus 4 hn) F).2.1 else 0 := by
  rw [sigP_apply]
  exact bz_add_rulePlus _ _

theorem bx_outPlus (F : (prepPlusFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bx (outPlus F) = bx (sigP (prepPlus 4) (valid_prepPlus 4 hn) F).1 := by
  rw [sigP_apply]
  exact bx_add_rulePlus _ _

/-- A block whose `Z` class and `X` syndrome are those of at most one common qubit passes the
`1`-filter of the stabilizers and is at most one error away from the stabilizer space of
`|+̄…+̄⟩`. -/
theorem plus_of_cls (w : Symp (Fin 1 × Fin (blockLen 4)) F2) (j : Fin 15)
    (hz : clsV (bz w) = 0 ∨ clsV (bz w) = colV j)
    (hx : synV (bx w) = 0 ∨ synV (bx w) = synOf (colV j)) :
    PassesFilter (blockHat 1 code.toStabCode.hat) 1 w ∧
      Decodes (blockHat 1 (plusSpace code)) 1 w 0 := by
  obtain ⟨g, hg, hV⟩ := exists_plusSpace_of_cls (v := blockFrame w 0) j hz hx
  refine ⟨passesFilter_blockHat_one rfl 0 ⟨g, hg, plusSpace_le_dual C_Z_eq.symm hV⟩,
    decodes_blockHat_one rfl 0 ⟨g, hg, ?_⟩⟩
  rwa [blockFrame_zero, add_zero]

theorem outPlus_single (l : (prepPlusFrag 4 hn).Loc)
    (p : Symp (Fin 1 × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)) F2) (hp : p ≠ 0)
    (hs : Symp.support p ⊆ ((prepPlusFrag 4 hn).op l).support) :
    PassesFilter (blockHat 1 code.toStabCode.hat) 1 (outPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (plusSpace code)) 1 (outPlus (Pi.single l p)) 0 := by
  have hmem := (prepNum 4 hn).mem_sweepSigs (prepPlus 4) (valid_prepPlus 4 hn) enum_prepNum
    (sigP (prepPlus 4) (valid_prepPlus 4 hn)) cPlus plusFs cPlus_sig _ ⟨l, p, hp, hs, rfl⟩
  obtain ⟨j, hx, hz⟩ := goodP_sound (List.all_eq_true.1 plusSigs_good _ hmem)
  have hz' : clsV (bz (outPlus (Pi.single l p))) = 0 ∨
      clsV (bz (outPlus (Pi.single l p))) = colV j := by
    rwa [bz_outPlus, map_add, clsV_ite_repc]
  have hx' : synV (bx (outPlus (Pi.single l p))) = 0 ∨
      synV (bx (outPlus (Pi.single l p))) = synOf (colV j) := by
    rwa [bx_outPlus]
  exact plus_of_cls _ j hz' hx'

/-- **One fault of the preparation of `|+̄…+̄⟩` of `Q_4`** (Gottesman, Section 12.3 for the
conjugate preparation, and Definitions 10.10–10.11 for one fault; the field `prepPlus_single` of
`CSS.RChecks`): the output passes the `1`-filter of the stabilizers and is at most one error away
from the stabilizer space of `|+̄…+̄⟩`. -/
theorem prepPlus_single : ∀ (l : ((gadgets data).gate .prepPlus).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets data).gate .prepPlus).op l).support →
    PassesFilter (blockHat 1 code.toStabCode.hat) 1
        ((gadgets data).faultOut .prepPlus (Pi.single l p)) ∧
      Decodes (blockHat 1 (plusSpace code)) 1
        ((gadgets data).faultOut .prepPlus (Pi.single l p)) 0 := by
  intro l p hp hs
  rw [faultOut_prepPlus]
  exact outPlus_single l p hp hs

end FTQCLean.Tower.Hamming.Q15
