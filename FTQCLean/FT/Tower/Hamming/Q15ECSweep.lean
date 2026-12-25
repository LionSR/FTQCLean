/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15Classes
import FTQCLean.FT.Tower.Hamming.Q15SweepSplit

/-!
# One fault of error correction of `Q_4` without input error

Steane's error correction of the `[[15, 7, 3]]` quantum Hamming code `Q_4` with verified
ancillas (Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.4;
Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets") with one fault and no input error
leaves an error at most one error away from a stabilizer (ECCP of Gottesman, Definition 10.18,
for one fault).

The output of a branch with faults `F` and no input error is the residual error of the faults
plus the correction `Q15.ecCorr` read from the syndromes of the two syndrome blocks and the
classes of the four verification blocks. The signatures of the single faults (the classes of
the two parts of the residual error and the outcomes read by the rule: `74` functionals) are
produced by one backward sweep of the fragment (`Reflect.sweepSigs`), and the test
`Q15.goodEC` on their encodings is decided by the kernel.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.clsV_x_ecCorr`, `FTQCLean.Tower.Hamming.Q15.clsV_z_ecCorr`,
  `FTQCLean.Tower.Hamming.Q15.hmat_x_ecCorr`, `FTQCLean.Tower.Hamming.Q15.hmat_z_ecCorr`: the
  classes and syndromes of the correction.
* `FTQCLean.Tower.Hamming.Q15.ecFault_single`: one fault without input error.
-/

set_option Elab.async false

open Matrix PauliFrame

namespace FTQCLean.Tower.Hamming.Q15

open Reflect FTQCLean.Tower.CSS _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The correction -/

/-- The correction `ecCorr u`, read on the fifteen qubits of the block. -/
def corr15 (u : ECSyn) : Symp (Fin 15) F2 := ecCorr u

theorem x_ecCorr (u : ECSyn) : Symp.x (corr15 u) =
    rep1 u.1 + if u.2.2.2.2.1 = u.2.2.2.2.2 then repc u.2.2.2.2.1 else 0 := by
  rfl

theorem z_ecCorr (u : ECSyn) : Symp.z (corr15 u) =
    if u.2.1 = u.2.2.1 then rep1 (u.2.2.2.1 + synOf u.2.1) + repc u.2.1 else rep1 u.2.2.2.1 := by
  rfl

/-- The class of the `X` part of the correction. -/
theorem clsV_x_ecCorr (u : ECSyn) : clsV (Symp.x (corr15 u)) =
    clsV (rep1 u.1) + if u.2.2.2.2.1 = u.2.2.2.2.2 then u.2.2.2.2.1 else 0 := by
  rw [x_ecCorr, map_add]
  split_ifs
  · rw [clsV_repc]
  · rw [map_zero]

/-- The class of the `Z` part of the correction. -/
theorem clsV_z_ecCorr (u : ECSyn) : clsV (Symp.z (corr15 u)) =
    if u.2.1 = u.2.2.1 then clsV (rep1 (u.2.2.2.1 + synOf u.2.1)) + u.2.1
    else clsV (rep1 u.2.2.2.1) := by
  rw [z_ecCorr]
  split_ifs
  · rw [map_add, clsV_repc]
  · rfl

/-- The syndrome of the `X` part of the correction. -/
theorem hmat_x_ecCorr (u : ECSyn) : hmat *ᵥ Symp.x (corr15 u) =
    u.1 + if u.2.2.2.2.1 = u.2.2.2.2.2 then synOf u.2.2.2.2.1 else 0 := by
  rw [x_ecCorr, mulVec_add, hmat_mulVec_rep1]
  split_ifs
  · rw [hmat_mulVec_repc]
  · rw [mulVec_zero]

/-- The syndrome of the `Z` part of the correction is the syndrome of the second syndrome
block. -/
theorem hmat_z_ecCorr (u : ECSyn) : hmat *ᵥ Symp.z (corr15 u) = u.2.2.2.1 := by
  rw [z_ecCorr]
  split_ifs
  · rw [mulVec_add, hmat_mulVec_rep1, hmat_mulVec_repc, add_assoc, add_self_vec, add_zero]
  · exact hmat_mulVec_rep1 _

/-! ### The functionals -/

/-- The qubits of the data block read by the row `i` of the class matrix. -/
def blkE (i : Fin 11) : List (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) := (clsL i).map .inl

/-- The functionals reading the class of the `X` part of the residual error. -/
def xClsE : List Fn := (List.finRange 11).map fun i => ((0, maskQ (ecNum 4 hn) (blkE i)), [])

/-- The functionals reading the class of the `Z` part of the residual error. -/
def zClsE : List Fn := (List.finRange 11).map fun i => ((maskQ (ecNum 4 hn) (blkE i), 0), [])

/-- The functionals reading the class of the outcomes of the block measured from `s`. -/
def clsFE (s : ℕ) : List Fn := (List.finRange 11).map fun i => ((0, 0), rowP s (clsL i))

/-- The functionals reading the syndrome of the outcomes of the block measured from `s`. -/
def synFE (s : ℕ) : List Fn :=
  (List.finRange 4).map fun i => ((0, 0), rowP s (clsL (Fin.castLE (by norm_num) i)))

/-- The `74` functionals of error correction, in the order of `Q15.encEC`. -/
def ecFs : List Fn := xClsE ++ (zClsE ++ (synFE 204 ++ (clsFE 101 ++ (clsFE 174 ++
  (synFE 423 ++ (clsFE 320 ++ clsFE 393))))))

theorem enum_ecNum : Enum (ecNum 4 hn) (List.range 105) :=
  enum_range (ecNum 4 hn) 105
    (fun q => by
      rcases q with b | a
      · change b.val < 105
        have := b.isLt
        change b.val < 15 at this
        omega
      · change 15 + a.val < 105
        have := a.isLt
        change a.val < 90 at this
        omega)
    (fun i hi => ecNum_ι_dq 4 hn i hi)

section Frag

variable (L : List RawOp) (hL : ∀ o ∈ L, (ecNum 4 hn).Valid o)
  (F : ((ecNum 4 hn).frag L hL).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2)

theorem absVal_xClsE (i : Fin 11) :
    (ecNum 4 hn).absVal L hL ((0, maskQ (ecNum 4 hn) (blkE i)), []) F =
      clsV (Symp.x (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F))) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_maskQ, List.map_nil, List.sum_nil, add_zero, clsV_apply, blkE]
  exact congrArg List.sum List.map_map

theorem absVal_zClsE (i : Fin 11) :
    (ecNum 4 hn).absVal L hL ((maskQ (ecNum 4 hn) (blkE i), 0), []) F =
      clsV (Symp.z (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F))) i := by
  unfold Num.absVal
  rw [Num.pairA_maskQ_zero, List.map_nil, List.sum_nil, add_zero, clsV_apply, blkE]
  exact congrArg List.sum List.map_map

theorem absVal_clsE (s : ℕ) (i : Fin 11) :
    (ecNum 4 hn).absVal L hL ((0, 0), rowP s (clsL i)) F =
      clsV (strAt L.length s (((ecNum 4 hn).frag L hL).flipIn 0 F)) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_zero, zero_add, clsV_apply, rowP, List.map_map]
  rfl

theorem bitsOf_xClsE :
    bitsOf (xClsE.map fun f => decide ((ecNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (Symp.x (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold xClsE
  exact bitsOf_map_finRange _ _ _ fun i => absVal_xClsE L hL F i

theorem bitsOf_zClsE :
    bitsOf (zClsE.map fun f => decide ((ecNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (Symp.z (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F)))) := by
  unfold zClsE
  exact bitsOf_map_finRange _ _ _ fun i => absVal_zClsE L hL F i

theorem bitsOf_clsFE (s : ℕ) :
    bitsOf ((clsFE s).map fun f => decide ((ecNum 4 hn).absVal L hL f F = 1)) =
      natV (clsV (strAt L.length s (((ecNum 4 hn).frag L hL).flipIn 0 F))) := by
  unfold clsFE
  exact bitsOf_map_finRange _ _ _ fun i => absVal_clsE L hL F s i

theorem bitsOf_synFE (s : ℕ) :
    bitsOf ((synFE s).map fun f => decide ((ecNum 4 hn).absVal L hL f F = 1)) =
      natV (synV (strAt L.length s (((ecNum 4 hn).frag L hL).flipIn 0 F))) := by
  unfold synFE
  exact bitsOf_map_finRange _ _ _ fun i => (absVal_clsE L hL F s _).trans (synV_apply _ i).symm

end Frag

/-! ### The test -/

/-- The outcomes read by the rule of error correction from the record of a run of `L`. -/
def synEL (L : List RawOp) : (Fin L.length → F2) →+ ECSyn :=
  (synV.comp (strAt L.length 204)).prod ((clsV.comp (strAt L.length 101)).prod
    ((clsV.comp (strAt L.length 174)).prod ((synV.comp (strAt L.length 423)).prod
      ((clsV.comp (strAt L.length 320)).prod (clsV.comp (strAt L.length 393))))))

theorem synEL_apply (L : List RawOp) (ρ : Fin L.length → F2) :
    synEL L ρ = (synV (strAt L.length 204 ρ), clsV (strAt L.length 101 ρ),
      clsV (strAt L.length 174 ρ), synV (strAt L.length 423 ρ), clsV (strAt L.length 320 ρ),
      clsV (strAt L.length 393 ρ)) := rfl

theorem ruleEC_syn_eq (ρ : (ecFrag 4 hn).Loc → F2) : ruleEC.syn ρ = synEL (ecList 4) ρ := rfl

/-- The residual error of the faults on a run of `L` and the outcomes read by the rule, as an
additive map of the faults. -/
def sigEL (L : List RawOp) (hL : ∀ o ∈ L, (ecNum 4 hn).Valid o) :
    (((ecNum 4 hn).frag L hL).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) →+
      Symp (Fin (blockLen 4)) F2 × ECSyn :=
  (restrictHom.comp ((ecNum 4 hn).frag L hL).faultFrameHom).prod
    ((synEL L).comp ((ecNum 4 hn).frag L hL).faultFlipHom)

theorem sigEL_apply (L : List RawOp) (hL : ∀ o ∈ L, (ecNum 4 hn).Valid o)
    (F : ((ecNum 4 hn).frag L hL).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    sigEL L hL F = (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F),
      synEL L (((ecNum 4 hn).frag L hL).flipIn 0 F)) := rfl

theorem sigEL_apply' (L : List RawOp) (hL : ∀ o ∈ L, (ecNum 4 hn).Valid o)
    (F : ((ecNum 4 hn).frag L hL).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    sigEL L hL F = (restrictInl (((ecNum 4 hn).frag L hL).outFrame 0 F),
      (synV (strAt L.length 204 (((ecNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 101 (((ecNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 174 (((ecNum 4 hn).frag L hL).flipIn 0 F)),
        synV (strAt L.length 423 (((ecNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 320 (((ecNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 393 (((ecNum 4 hn).frag L hL).flipIn 0 F)))) := rfl

/-- The residual error of the faults of error correction and the outcomes read by the rule. -/
abbrev sigE := sigEL (ecList 4) (valid_ecList 4 hn)

/-- The encoding of a signature of error correction: the classes of the two parts of the
residual error, then the syndromes and classes read by the rule. -/
def encEC (m : Symp (Fin 15) F2 × ECSyn) : ℕ :=
  pk 11 (natV (clsV (Symp.x m.1))) (pk 11 (natV (clsV (Symp.z m.1))) (pk 4 (natV m.2.1)
    (pk 11 (natV m.2.2.1) (pk 11 (natV m.2.2.2.1) (pk 4 (natV m.2.2.2.2.1)
      (pk 11 (natV m.2.2.2.2.2.1) (natV m.2.2.2.2.2.2)))))))

set_option maxRecDepth 40000 in
theorem encEC_sig (F : (ecFrag 4 hn).Loc → Symp (Fin (blockLen 4) ⊕ Fin (6 * blockLen 4)) F2) :
    encEC (sigE F) = (ecNum 4 hn).absEnc (ecList 4) (valid_ecList 4 hn) ecFs F := by
  rw [sigEL_apply']
  unfold Num.absEnc ecFs
  simp only [List.map_append, bitsOf_append]
  rw [bitsOf_xClsE, bitsOf_zClsE, bitsOf_synFE, bitsOf_clsFE, bitsOf_clsFE, bitsOf_synFE,
    bitsOf_clsFE, bitsOf_clsFE]
  simp only [List.length_map, xClsE, zClsE, clsFE, synFE, List.length_finRange]
  rfl

/-- **The test of a signature of error correction**: the classes of the two parts of the
corrected residual error are `0` or the class of one common qubit. -/
def goodEC (y : ℕ) : Bool :=
  let b0 := y % 2 ^ 11
  let y1 := y >>> 11
  let b1 := y1 % 2 ^ 11
  let y2 := y1 >>> 11
  let b2 := y2 % 2 ^ 4
  let y3 := y2 >>> 4
  let b3 := y3 % 2 ^ 11
  let y4 := y3 >>> 11
  let b4 := y4 % 2 ^ 11
  let y5 := y4 >>> 11
  let b5 := y5 % 2 ^ 4
  let y6 := y5 >>> 4
  let b6 := y6 % 2 ^ 11
  let b7 := y6 >>> 11
  let vx := b0 ^^^ (r1N b2 ^^^ if b6 = b7 then b6 else 0)
  let vz := b1 ^^^ if b3 = b4 then r1N (b5 ^^^ b3 % 16) ^^^ b3 else r1N b5
  colT.any fun t => (vx == 0 || vx == t) && (vz == 0 || vz == t)

theorem natV_ite' {n k : ℕ} (c d : Fin n → F2) (A B : Fin k → F2) :
    natV (if c = d then A else B) = if natV c = natV d then natV A else natV B := by
  by_cases h : c = d
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (natV_injective.ne h)]

/-- The frame of a block after error correction: the incoming frame plus the correction
chosen by the decoder from the recorded syndromes. -/
def ecFix (m : Symp (Fin 15) F2 × ECSyn) : Symp (Fin 15) F2 :=
  m.1 + corr15 m.2

/-- **The test of error correction is sound.** -/
theorem goodEC_sound (m : Symp (Fin 15) F2 × ECSyn) (h : goodEC (encEC m) = true) :
    ∃ j : Fin 15, (clsV (Symp.x (ecFix m)) = 0 ∨ clsV (Symp.x (ecFix m)) = colV j) ∧
      (clsV (Symp.z (ecFix m)) = 0 ∨ clsV (Symp.z (ecFix m)) = colV j) := by
  have hx : natV (clsV (Symp.x (ecFix m))) = natV (clsV (Symp.x m.1)) ^^^
      (r1N (natV m.2.1) ^^^ if natV m.2.2.2.2.2.1 = natV m.2.2.2.2.2.2 then natV m.2.2.2.2.2.1
        else 0) := by
    rw [ecFix, map_add, map_add, clsV_x_ecCorr, natV_add, natV_add, natV_clsV_rep1, natV_ite]
  have hz : natV (clsV (Symp.z (ecFix m))) = natV (clsV (Symp.z m.1)) ^^^
      if natV m.2.2.1 = natV m.2.2.2.1 then
        r1N (natV m.2.2.2.2.1 ^^^ natV m.2.2.1 % 16) ^^^ natV m.2.2.1
      else r1N (natV m.2.2.2.2.1) := by
    rw [ecFix, map_add, map_add, clsV_z_ecCorr, natV_add, natV_ite', natV_add, natV_clsV_rep1,
      natV_clsV_rep1, natV_add, natV_synOf]
  simp only [goodEC, encEC, pk_mod _ (natV_lt _), pk_shiftRight _ (natV_lt _)] at h
  rw [← hx, ← hz] at h
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
  obtain ⟨j, rfl⟩ := exists_colV_of_mem ht
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨j, h.1.imp (fun h => natV_eq_zero.1 h) (fun h => natV_injective h),
    h.2.imp (fun h => natV_eq_zero.1 h) (fun h => natV_injective h)⟩

end FTQCLean.Tower.Hamming.Q15
