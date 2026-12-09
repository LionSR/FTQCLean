/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15Classes

/-!
# One fault of the preparations of `Q_4`

The single-fault properties of the verified preparations of `|0̄…0̄⟩` and `|+̄…+̄⟩` of the
`[[15, 7, 3]]` quantum Hamming code `Q_4` (Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 12.3 and Definitions 10.10–10.11 for one fault; Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Gadgets"): with one fault the output passes the `1`-filter of the
stabilizers and is at most one error away from the stabilizer space of the prepared state.

The output of a branch with faults `F` is the residual error of the faults plus the correction
read from the classes of the two check blocks. The signatures of the single faults (the class
of one part of the residual error, the syndrome of the other, and the classes of the two check
blocks: `37` functionals) are produced by one backward sweep of each fragment
(`Reflect.sweepSigs`), and the test `Q15.goodP` on their encodings is decided by the kernel.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.prepZero_single`,
  `FTQCLean.Tower.Hamming.Q15.prepPlus_single`: one fault of the preparations.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The functionals -/

/-- The qubits of the data block of a preparation read by the row `i` of the class matrix. -/
def blkP (i : Fin 11) : List (Fin 1 × Fin (blockLen 4) ⊕ Fin (2 * blockLen 4)) :=
  (clsL i).map fun b => .inl (0, b)

/-- The functionals reading the class of the `X` part of the residual error. -/
def xClsP : List Fn := (List.finRange 11).map fun i => ((0, maskQ (prepNum 4 hn) (blkP i)), [])

/-- The functionals reading the class of the `Z` part of the residual error. -/
def zClsP : List Fn := (List.finRange 11).map fun i => ((maskQ (prepNum 4 hn) (blkP i), 0), [])

/-- The functionals reading the syndrome of the `X` part of the residual error. -/
def xSynP : List Fn :=
  (List.finRange 4).map fun i => ((0, maskQ (prepNum 4 hn) (blkP (Fin.castLE (by norm_num) i))), [])

/-- The functionals reading the syndrome of the `Z` part of the residual error. -/
def zSynP : List Fn :=
  (List.finRange 4).map fun i => ((maskQ (prepNum 4 hn) (blkP (Fin.castLE (by norm_num) i)), 0), [])

/-- The functionals reading the class of the outcomes of the block measured from `s`. -/
def clsF (s : ℕ) : List Fn := (List.finRange 11).map fun i => ((0, 0), rowP s (clsL i))

/-- The `37` functionals of the preparation of `|0̄…0̄⟩`. -/
def zeroFs : List Fn := xClsP ++ (zSynP ++ (clsF 144 ++ clsF 174))

/-- The `37` functionals of the preparation of `|+̄…+̄⟩`. -/
def plusFs : List Fn := zClsP ++ (xSynP ++ (clsF 144 ++ clsF 174))

theorem enum_prepNum : Enum (prepNum 4 hn) (List.range 45) :=
  enum_range (prepNum 4 hn) 45
    (fun q => by
      rcases q with ⟨j, b⟩ | a
      · change b.val < 45
        have := b.isLt
        change b.val < 15 at this
        omega
      · change 15 + a.val < 45
        have := a.isLt
        change a.val < 30 at this
        omega)
    (fun i hi => prepNum_ι_dq 4 hn i hi)

/-- The `X` part of an error on the block of a preparation. -/
def bx (v : Symp (Fin 1 × Fin (blockLen 4)) F2) : Fin 15 → F2 := fun b => Symp.x v (0, b)

/-- The `Z` part of an error on the block of a preparation. -/
def bz (v : Symp (Fin 1 × Fin (blockLen 4)) F2) : Fin 15 → F2 := fun b => Symp.z v (0, b)

theorem bx_add (v w : Symp (Fin 1 × Fin (blockLen 4)) F2) : bx (v + w) = bx v + bx w := rfl

theorem bz_add (v w : Symp (Fin 1 × Fin (blockLen 4)) F2) : bz (v + w) = bz v + bz w := rfl

theorem bx_zero : bx 0 = 0 := rfl

theorem bz_zero : bz 0 = 0 := rfl

section Frag

variable (L : List RawOp) (hL : ∀ o ∈ L, (prepNum 4 hn).Valid o)

/-- The residual error of the faults and the classes of the two check blocks, as an additive map
of the faults. -/
def sigP : (((prepNum 4 hn).frag L hL).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) →+ Symp (Fin 1 × Fin (blockLen 4)) F2 ×
      ((Fin 11 → F2) × (Fin 11 → F2)) :=
  (restrictHom.comp ((prepNum 4 hn).frag L hL).faultFrameHom).prod
    (((clsV.comp (strAt L.length 144)).prod (clsV.comp (strAt L.length 174))).comp
      ((prepNum 4 hn).frag L hL).faultFlipHom)

variable (F : ((prepNum 4 hn).frag L hL).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2)

theorem absVal_xCls (i : Fin 11) :
    (prepNum 4 hn).absVal L hL ((0, maskQ (prepNum 4 hn) (blkP i)), []) F =
      clsV (bx (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F))) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_maskQ, List.map_nil, List.sum_nil, add_zero, clsV_apply, blkP]
  exact congrArg List.sum List.map_map

theorem absVal_zCls (i : Fin 11) :
    (prepNum 4 hn).absVal L hL ((maskQ (prepNum 4 hn) (blkP i), 0), []) F =
      clsV (bz (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F))) i := by
  unfold Num.absVal
  rw [Num.pairA_maskQ_zero, List.map_nil, List.sum_nil, add_zero, clsV_apply, blkP]
  exact congrArg List.sum List.map_map

theorem absVal_cls (s : ℕ) (i : Fin 11) :
    (prepNum 4 hn).absVal L hL ((0, 0), rowP s (clsL i)) F =
      clsV (strAt L.length s (((prepNum 4 hn).frag L hL).flipIn 0 F)) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_zero, zero_add, clsV_apply, rowP, List.map_map]
  rfl

theorem bitsOf_clsF (s : ℕ) :
    bitsOf ((clsF s).map fun f => decide ((prepNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (strAt L.length s (((prepNum 4 hn).frag L hL).flipIn 0 F))) := by
  unfold clsF
  exact bitsOf_map_finRange _ _ _ fun i => absVal_cls L hL F s i

theorem bitsOf_xClsP :
    bitsOf (xClsP.map fun f => decide ((prepNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (bx (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold xClsP
  exact bitsOf_map_finRange _ _ _ fun i => absVal_xCls L hL F i

theorem bitsOf_zClsP :
    bitsOf (zClsP.map fun f => decide ((prepNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (bz (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold zClsP
  exact bitsOf_map_finRange _ _ _ fun i => absVal_zCls L hL F i

theorem bitsOf_xSynP :
    bitsOf (xSynP.map fun f => decide ((prepNum 4 hn).absVal L hL f F = 1)) =
      natV (synV (bx (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold xSynP
  exact bitsOf_map_finRange _ _ _ fun i => (absVal_xCls L hL F _).trans (synV_apply _ i).symm

theorem bitsOf_zSynP :
    bitsOf (zSynP.map fun f => decide ((prepNum 4 hn).absVal L hL f F = 1)) =
      natV (synV (bz (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold zSynP
  exact bitsOf_map_finRange _ _ _ fun i => (absVal_zCls L hL F _).trans (synV_apply _ i).symm

end Frag

/-! ### The test -/

/-- The encoding of a signature: the class of one part of the residual error, the syndrome of
the other part, and the classes of the two check blocks. -/
def encP (a : Fin 11 → F2) (b : Fin 4 → F2) (c d : Fin 11 → F2) : ℕ :=
  pk 11 (natV a) (pk 4 (natV b) (pk 11 (natV c) (natV d)))

/-- **The test of a signature of a preparation**: after the correction of the class of the
check blocks when they agree, the class of one part of the error and the syndrome of the other
are `0` or those of one common qubit. -/
def goodP (y : ℕ) : Bool :=
  let a := y % 2 ^ 11
  let y1 := y >>> 11
  let b := y1 % 2 ^ 4
  let y2 := y1 >>> 4
  let c := y2 % 2 ^ 11
  let d := y2 >>> 11
  let v := a ^^^ (if c = d then c else 0)
  colT.any fun t => (v == 0 || v == t) && (b == 0 || b == t % 16)

/-- **The test of a preparation is sound.** -/
theorem goodP_sound {a : Fin 11 → F2} {b : Fin 4 → F2} {c d : Fin 11 → F2}
    (h : goodP (encP a b c d) = true) : ∃ j : Fin 15,
      (a + (if c = d then c else 0) = 0 ∨ a + (if c = d then c else 0) = colV j) ∧
        (b = 0 ∨ b = synOf (colV j)) := by
  simp only [goodP, encP, pk_mod _ (natV_lt _), pk_shiftRight _ (natV_lt _)] at h
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
  obtain ⟨j, rfl⟩ := exists_colV_of_mem ht
  rw [← natV_ite, ← natV_add, ← natV_synOf] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨j, h.1.imp (fun h => natV_eq_zero.1 h) (fun h => natV_injective h),
    h.2.imp (fun h => natV_eq_zero.1 h) (fun h => natV_injective h)⟩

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

set_option maxRecDepth 100000 in
/-- **The kernel check of the single faults of the preparation of `|0̄…0̄⟩`.** -/
theorem zeroSigs_good : (sweepSigs zeroFs (prepZero 4)).all goodP = true := by decide +kernel

/-- The block of a preparation. -/
def j0 : Fin Kind.prep0.arity := ⟨0, by decide⟩

/-- The class of a corrected word. -/
theorem clsV_ite_repc (c : Prop) [Decidable c] (u : Fin 11 → F2) :
    clsV (if c then repc u else 0) = if c then u else 0 := by
  split_ifs
  · exact clsV_repc u
  · exact map_zero _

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

theorem sigP_apply (L : List RawOp) (hL : ∀ o ∈ L, (prepNum 4 hn).Valid o)
    (F : ((prepNum 4 hn).frag L hL).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
      Fin (2 * blockLen 4)) F2) :
    sigP L hL F = (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F),
      (clsV (strAt L.length 144 (((prepNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 174 (((prepNum 4 hn).frag L hL).flipIn 0 F)))) := rfl

theorem bx_outZero (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bx (outZero F) = bx (sigP (prepZero 4) (valid_prepZero 4 hn) F).1 +
        if (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.1 =
            (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.2 then
          repc (sigP (prepZero 4) (valid_prepZero 4 hn) F).2.1 else 0 := by
  rw [sigP_apply, outZero, bx_add, ruleZero_corr]
  split_ifs
  · rfl
  · rfl

theorem bz_outZero (F : (prepZeroFrag 4 hn).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
    Fin (2 * blockLen 4)) F2) :
    bz (outZero F) = bz (sigP (prepZero 4) (valid_prepZero 4 hn) F).1 := by
  rw [sigP_apply, outZero, bz_add, ruleZero_corr]
  split_ifs
  · exact add_zero _
  · exact add_zero _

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
  obtain ⟨g, hg, hV⟩ := exists_zeroSpace_of_cls (v := blockFrame (outZero (Pi.single l p)) 0) j
    hx' hz'
  refine ⟨passesFilter_blockHat_one rfl 0 ⟨g, hg, zeroSpace_le_dual hV⟩,
    decodes_blockHat_one rfl 0 ⟨g, hg, ?_⟩⟩
  rwa [blockFrame_zero, add_zero]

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
