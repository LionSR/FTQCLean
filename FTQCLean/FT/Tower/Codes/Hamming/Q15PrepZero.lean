/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepZeroSeg1
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepZeroSeg2
import FTQCLean.FT.Tower.Codes.Hamming.Q15PrepZeroSeg3

/-!
# One fault of the preparation of `|0̄…0̄⟩` of `Q_4`

The single-fault property of the verified preparation of `|0̄…0̄⟩` of the `[[15, 7, 3]]` quantum
Hamming code `Q_4` (Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section
12.3 and Definitions 10.10–10.11 for one fault; Yamasaki–Koashi, arXiv:2207.08826v3, Section
"Gadgets"): the output of a branch is the residual error of the faults plus the `X` correction
of the class of the check blocks when they agree (`Q15.ruleZero`), the encoded signatures of the
single faults come from one backward sweep of the fragment, and the kernel decides the test
`Q15.goodP` on each of them.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.prepZero_single`: one fault of the preparation of `|0̄…0̄⟩`.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The preparation of `|0̄…0̄⟩` -/

/-- The encoding of a signature of the preparation of `|0̄…0̄⟩`. -/
def cZero (m : Symp (Fin 1 × Fin (blockLen 4)) F2 × ((Fin 11 → F2) × (Fin 11 → F2))) : ℕ :=
  encP (clsV (bx m.1)) (synV (bz m.1)) m.2.1 m.2.2

set_option maxRecDepth 4000 in
theorem cZero_sig (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    cZero (sigP (prepZero 4) (valid_prepZero 4 hn) F) =
      (prepNum 4 hn).absEnc (prepZero 4) (valid_prepZero 4 hn) zeroFs F := by
  unfold Num.absEnc zeroFs
  rw [List.map_append, bitsOf_append, List.map_append, bitsOf_append, List.map_append,
    bitsOf_append]
  rw [bitsOf_xClsP, bitsOf_zSynP, bitsOf_clsF, bitsOf_clsF]
  simp only [List.length_map, xClsP, zSynP, clsF, List.length_finRange]
  rfl

/-- **The test of the single faults of the preparation of `|0̄…0̄⟩`**, from the kernel tests of
its three segments. -/
theorem zeroSigs_good : (sweepSigs zeroFs (prepZero 4)).all goodP = true := by
  have hL : (prepZero 4).length = 189 := length_four.1
  have h3 := tailOK_length zeroFs goodP (prepZero 4)
  rw [hL] at h3
  exact all_sweepSigs_of_tailOK (tailOK_of_segOK (by omega) (by omega) zeroSeg1
    (tailOK_of_segOK (by omega) (by omega) zeroSeg2 (tailOK_of_segOK (by omega) (by omega)
      zeroSeg3 h3)))

/-- **The output of the preparation of `|0̄…0̄⟩` with faults `F`**: the residual error of the
faults plus the correction read from the classes of the check blocks. -/
theorem faultOut_prep0 (F : ((gadgets data).gate .prep0).Loc →
    Symp (Fin Kind.prep0.arity × (gadgets data).B ⊕ (gadgets data).GAnc) F2) :
    (gadgets data).faultOut .prep0 F = restrictInl ((prepZeroFrag 4 hn).outFrame 0 F) +
      ruleZero.corr (ruleZero.syn ((prepZeroFrag 4 hn).flipIn 0 F)) := by
  change restrictInl ((prepZeroFrag 4 hn).outFrame 0 F) +
    (restrictInl ((prepZeroFrag 4 hn).outFrame (extendInl 0) 0) +
      ruleZero.eval ((prepZeroFrag 4 hn).flipIn 0 F + (prepZeroFrag 4 hn).flipIn (extendInl 0) 0)) =
    _
  simp only [extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero,
    add_zero, zero_add, SynRule.eval]
  change _ + ((0 : _ →+ _) _ + _) = _
  rw [AddMonoidHom.zero_apply, zero_add]

/-- The output of the preparation of `|0̄…0̄⟩` with faults `F`, on its block. -/
def outZero (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) : Symp (Fin 1 × Fin (blockLen 4)) F2 :=
  restrictInl ((prepZeroFrag 4 hn).outFrame 0 F) +
    ruleZero.corr (ruleZero.syn ((prepZeroFrag 4 hn).flipIn 0 F))

theorem ruleZero_corr (u : (Fin 11 → F2) × (Fin 11 → F2)) :
    ruleZero.corr u = if u.1 = u.2 then xOn (repc u.1) else 0 := rfl

theorem ruleZero_syn_apply (ρ : (prepZeroFrag 4 hn).Loc → F2) :
    ruleZero.syn ρ = (clsV (strAt (prepZero 4).length 144 ρ),
      clsV (strAt (prepZero 4).length 174 ρ)) := rfl

theorem bx_add_ruleZero (A : Symp (Fin 1 × Fin (blockLen 4)) F2)
    (ρ : (prepZeroFrag 4 hn).Loc → F2) :
    bx (A + ruleZero.corr (ruleZero.syn ρ)) = bx A +
      if clsV (strAt (prepZero 4).length 144 ρ) = clsV (strAt (prepZero 4).length 174 ρ) then
        repc (clsV (strAt (prepZero 4).length 144 ρ)) else 0 := by
  rw [bx_add, ruleZero_corr, ruleZero_syn_apply]
  split_ifs
  · rfl
  · rfl

theorem bz_add_ruleZero (A : Symp (Fin 1 × Fin (blockLen 4)) F2)
    (ρ : (prepZeroFrag 4 hn).Loc → F2) :
    bz (A + ruleZero.corr (ruleZero.syn ρ)) = bz A := by
  rw [bz_add, ruleZero_corr]
  split_ifs
  · exact add_zero _
  · exact add_zero _

theorem bx_outZero (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bx (outZero F) = bx (sigP (prepZero 4) (valid_prepZero 4 hn) F).1 +
        if (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.1 =
            (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.2 then
          repc (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.1 else 0 := by
  rw [sigP_apply]
  exact bx_add_ruleZero _ _

theorem bz_outZero (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bz (outZero F) = bz (sigP (prepZero 4) (valid_prepZero 4 hn) F).1 := by
  rw [sigP_apply]
  exact bz_add_ruleZero _ _

/-- A block whose `X` class and `Z` syndrome are those of at most one common qubit passes the
`1`-filter of the stabilizers and is at most one error away from the stabilizer space of
`|0̄…0̄⟩`. -/
theorem zero_of_cls (w : Symp (Fin 1 × Fin (blockLen 4)) F2) (j : Fin 15)
    (hx : clsV (bx w) = 0 ∨ clsV (bx w) = colV j)
    (hz : synV (bz w) = 0 ∨ synV (bz w) = synOf (colV j)) :
    PassesFilter (blockHat 1 code.toStabCode.hat) 1 w ∧
      Decodes (blockHat 1 (zeroSpace code)) 1 w 0 := by
  obtain ⟨g, hg, hV⟩ := exists_zeroSpace_of_cls (v := blockFrame w 0) j hx hz
  refine ⟨passesFilter_blockHat_one rfl 0 ⟨g, hg, zeroSpace_le_dual hV⟩,
    decodes_blockHat_one rfl 0 ⟨g, hg, ?_⟩⟩
  rwa [blockFrame_zero, add_zero]

theorem outZero_single (l : (prepZeroFrag 4 hn).Loc)
    (p : Symp (Fin 1 × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)) F2) (hp : p ≠ 0)
    (hs : Symp.support p ⊆ ((prepZeroFrag 4 hn).op l).support) :
    PassesFilter (blockHat 1 code.toStabCode.hat) 1 (outZero (Pi.single l p)) ∧
      Decodes (blockHat 1 (zeroSpace code)) 1 (outZero (Pi.single l p)) 0 := by
  have hmem := (prepNum 4 hn).mem_sweepSigs (prepZero 4) (valid_prepZero 4 hn) enum_prepNum
    (sigP (prepZero 4) (valid_prepZero 4 hn)) cZero zeroFs cZero_sig _ ⟨l, p, hp, hs, rfl⟩
  obtain ⟨j, hx, hz⟩ := goodP_sound (List.all_eq_true.1 zeroSigs_good _ hmem)
  have hx' : clsV (bx (outZero (Pi.single l p))) = 0 ∨
      clsV (bx (outZero (Pi.single l p))) = colV j := by
    rwa [bx_outZero, map_add, clsV_ite_repc]
  have hz' : synV (bz (outZero (Pi.single l p))) = 0 ∨
      synV (bz (outZero (Pi.single l p))) = synOf (colV j) := by
    rwa [bz_outZero]
  exact zero_of_cls _ j hx' hz'

/-- **One fault of the preparation of `|0̄…0̄⟩` of `Q_4`** (Gottesman, Section 12.3 and
Definitions 10.10–10.11 for one fault; the field `prepZero_single` of `CSS.RChecks`): the output
passes the `1`-filter of the stabilizers and is at most one error away from the stabilizer space
of `|0̄…0̄⟩`. -/
theorem prepZero_single : ∀ (l : ((gadgets data).gate .prep0).Loc) p, p ≠ 0 →
    Symp.support p ⊆ (((gadgets data).gate .prep0).op l).support →
    PassesFilter (blockHat 1 code.toStabCode.hat) 1
        ((gadgets data).faultOut .prep0 (Pi.single l p)) ∧
      Decodes (blockHat 1 (zeroSpace code)) 1
        ((gadgets data).faultOut .prep0 (Pi.single l p)) 0 := by
  intro l p hp hs
  rw [faultOut_prep0]
  exact outZero_single l p hp hs

end FTQCLean.Tower.Hamming.Q15
