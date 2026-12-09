/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.Q15Classes
import FTQCLean.FT.Tower.Hamming.Q15SweepSplit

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

/-- The class of a corrected word. -/
theorem clsV_ite_repc (c : Prop) [Decidable c] (u : Fin 11 → F2) :
    clsV (if c then repc u else 0) = if c then u else 0 := by
  split_ifs
  · exact clsV_repc u
  · exact map_zero _

theorem sigP_apply (L : List RawOp) (hL : ∀ o ∈ L, (prepNum 4 hn).Valid o)
    (F : ((prepNum 4 hn).frag L hL).Loc → Symp (Fin 1 × Fin (blockLen 4) ⊕
      Fin (2 * blockLen 4)) F2) :
    sigP L hL F = (restrictInl (((prepNum 4 hn).frag L hL).outFrame 0 F),
      (clsV (strAt L.length 144 (((prepNum 4 hn).frag L hL).flipIn 0 F)),
        clsV (strAt L.length 174 (((prepNum 4 hn).frag L hL).flipIn 0 F)))) := rfl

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

end FTQCLean.Tower.Hamming.Q15
