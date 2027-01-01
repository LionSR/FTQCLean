/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.SigCheck
import FTQCLean.FT.Tower.Codes.Steane.Cert
import FTQCLean.FT.Tower.Certificates.SigSweep

/-!
# The Steane error correction through the backward sweep

The signature check of `Steane.SigCheck` simulates the error-correction fragment once per single
fault (`sigList`). Here the same signatures are produced by **one backward sweep** of the
fragment (`Reflect.sweepSigs`), for `26` functionals: the syndromes and classes of the five
measured blocks, read off the record, and the classes of the two parts of the final data error,
read as symplectic pairings with Pauli masks. The encoding of the functionals is the encoding
`cE` of `Steane.SigCheck` (`cE_sigE`), so the checks of `Steane.SigCheck` apply verbatim.

This is the validation of the sweep (AGP arXiv:quant-ph/0504218, §8–§9, for the single-fault
conditions; Gottesman, *Surviving as a Quantum Computer in a Classical World*, Ch. 10, for the
propagation of Pauli errors through Clifford circuits).

## Main results

* `Steane.cE_sigE` — the encoded signature of a branch is the encoding of the `26` functionals.
* `Steane.mem_sigSweep` — the encoded signatures of the single faults lie in `sigSweep`.
* `Steane.ec_isFTEC_sweep` — ECRP and ECCP of the error correction at `t = 1`, through the sweep.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The functionals -/

/-- The functionals reading the class of the block measured from the position `s`. -/
def clsF (s : ℕ) : List Fn := (List.finRange 4).map fun i => ((0, 0), rowPos s i)

/-- The functionals reading the syndrome of the block measured from the position `s`. -/
def synF (s : ℕ) : List Fn := (List.finRange 3).map fun i => ((0, 0), rowPos s i.castSucc)

/-- The functionals reading the class of the `X` part of the data error. -/
def xF : List Fn := (List.finRange 4).map fun i => ((0, maskQ numE ((rowL i).map Sum.inl)), [])

/-- The functionals reading the class of the `Z` part of the data error. -/
def zF : List Fn := (List.finRange 4).map fun i => ((maskQ numE ((rowL i).map Sum.inl), 0), [])

/-- The `26` functionals of the signature of error correction, in the order of `enc`. -/
def FsE : List Fn :=
  synF 53 ++ (clsF 39 ++ (synF 143 ++ (clsF 99 ++ (clsF 129 ++ (xF ++ zF)))))

/-! ### The encoding of the functionals -/

theorem n4_eq_bitsOf (u : Fin 4 → F2) :
    n4 u = bitsOf ((List.finRange 4).map fun i => decide (u i = 1)) := by
  revert u; decide

theorem n3_eq_bitsOf (u : Fin 3 → F2) :
    n3 u = bitsOf ((List.finRange 3).map fun i => decide (u i = 1)) := by
  revert u; decide

theorem decV_zero' : (fun q : Fin 7 ⊕ Fin 35 => F2.ofBool ((0 : ℕ).testBit (numE.ι q))) = 0 := by
  funext q; simp

theorem pairA_zero (v : Symp (Fin 7 ⊕ Fin 35) F2) : numE.pairA (0, 0) v = 0 := by
  simp only [Num.pairA, decV_zero', zero_dotProduct, add_zero]

theorem pairA_x (qs : List (Fin 7 ⊕ Fin 35)) (v : Symp (Fin 7 ⊕ Fin 35) F2) :
    numE.pairA (0, maskQ numE qs) v = (qs.map (Symp.x v)).sum := by
  rw [Num.pairA, decV_zero', zero_dotProduct, zero_add]
  exact dotProduct_decV_maskQ numE qs (Symp.x v)

theorem pairA_z (qs : List (Fin 7 ⊕ Fin 35)) (v : Symp (Fin 7 ⊕ Fin 35) F2) :
    numE.pairA (maskQ numE qs, 0) v = (qs.map (Symp.z v)).sum := by
  rw [Num.pairA, decV_zero', zero_dotProduct, add_zero]
  exact dotProduct_decV_maskQ numE qs (Symp.z v)

variable (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2)

set_option maxRecDepth 20000 in
/-- The value of the functional of a row of the class of a measured block. -/
theorem absVal_row (s : ℕ) (i : Fin 4) :
    numE.absVal ecOps valid_ecOps ((0, 0), rowPos s i) F = clsVec (strV (ecFrag.flipIn 0 F) s) i
    := by
  unfold Num.absVal
  rw [pairA_zero, zero_add, clsVec_apply, rowPos, List.map_map]
  rfl

set_option maxRecDepth 20000 in
theorem bitsOf_clsF (s : ℕ) :
    bitsOf ((clsF s).map fun f => decide (numE.absVal ecOps valid_ecOps f F = 1)) =
      cls (strV (ecFrag.flipIn 0 F) s) := by
  unfold clsF
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absVal_row]

set_option maxRecDepth 20000 in
theorem bitsOf_synF (s : ℕ) :
    bitsOf ((synF s).map fun f => decide (numE.absVal ecOps valid_ecOps f F = 1)) =
      cls (strV (ecFrag.flipIn 0 F) s) % 8 := by
  unfold synF
  rw [List.map_map, cls_mod_eight, n3_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absVal_row]
  rfl

theorem sum_x_inl (v : Symp (Fin 7 ⊕ Fin 35) F2) (l : List (Fin 7)) :
    ((l.map Sum.inl).map (Symp.x v)).sum = (l.map (Symp.x (restrictInl v))).sum := by
  rw [List.map_map]; rfl

theorem sum_z_inl (v : Symp (Fin 7 ⊕ Fin 35) F2) (l : List (Fin 7)) :
    ((l.map Sum.inl).map (Symp.z v)).sum = (l.map (Symp.z (restrictInl v))).sum := by
  rw [List.map_map]; rfl

set_option maxRecDepth 20000 in
/-- The value of the functional of a row of the class of the `X` part of the data error. -/
theorem absVal_x (i : Fin 4) :
    numE.absVal ecOps valid_ecOps ((0, maskQ numE ((rowL i).map Sum.inl)), []) F =
      clsVec (Symp.x (restrictInl (ecFrag.outFrame 0 F))) i := by
  unfold Num.absVal
  rw [pairA_x, List.map_nil, List.sum_nil, add_zero, clsVec_apply, sum_x_inl]
  rfl

set_option maxRecDepth 20000 in
/-- The value of the functional of a row of the class of the `Z` part of the data error. -/
theorem absVal_z (i : Fin 4) :
    numE.absVal ecOps valid_ecOps ((maskQ numE ((rowL i).map Sum.inl), 0), []) F =
      clsVec (Symp.z (restrictInl (ecFrag.outFrame 0 F))) i := by
  unfold Num.absVal
  rw [pairA_z, List.map_nil, List.sum_nil, add_zero, clsVec_apply, sum_z_inl]
  rfl

set_option maxRecDepth 20000 in
theorem bitsOf_xF :
    bitsOf (xF.map fun f => decide (numE.absVal ecOps valid_ecOps f F = 1)) =
      cls (Symp.x (restrictInl (ecFrag.outFrame 0 F))) := by
  unfold xF
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absVal_x]

set_option maxRecDepth 20000 in
theorem bitsOf_zF :
    bitsOf (zF.map fun f => decide (numE.absVal ecOps valid_ecOps f F = 1)) =
      cls (Symp.z (restrictInl (ecFrag.outFrame 0 F))) := by
  unfold zF
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absVal_z]

set_option maxRecDepth 20000 in
/-- **The encoded signature of a branch is the encoding of the `26` functionals.** -/
theorem cE_sigE : cE (sigE F) = numE.absEnc ecOps valid_ecOps FsE F := by
  rw [sigE_apply, cE]
  refine (enc_ecRule_syn (ecFrag.flipIn 0 F) _).trans ?_
  unfold Num.absEnc FsE
  have h3 : ∀ s, (synF s).length = 3 := fun _ => by simp [synF]
  have h4 : ∀ s, (clsF s).length = 4 := fun _ => by simp [clsF]
  have hx : xF.length = 4 := by simp [xF]
  rw [List.map_append, bitsOf_append, List.map_append, bitsOf_append, List.map_append,
    bitsOf_append, List.map_append, bitsOf_append, List.map_append, bitsOf_append,
    List.map_append, bitsOf_append, List.length_map, List.length_map, List.length_map,
    List.length_map, List.length_map, List.length_map, h3, h4, h3, h4, h4, hx, bitsOf_synF,
    bitsOf_clsF, bitsOf_synF, bitsOf_clsF, bitsOf_clsF, bitsOf_xF, bitsOf_zF]

/-! ### The signatures and the checks -/

/-- The encoded signatures of the single faults of error correction, from one backward sweep. -/
def sigSweep : List ℕ := sweepSigs FsE ecOps

theorem enum_numE : Enum numE (List.range 42) :=
  enum_range numE 42 (fun q => by rcases q with b | a <;> simp [numE] <;> omega)
    (fun i hi => by
      simp only [numE]
      split_ifs with h
      · rfl
      · simp only
        omega)

theorem mem_sigSweep : ∀ x ∈ ecFrag.sigs ((restrictHom.comp ecFrag.faultFrameHom) +
    (0 : (ecFrag.Loc → F2) →+ _).comp ecFrag.faultFlipHom) (ecRule.syn.comp ecFrag.faultFlipHom),
    cE x ∈ sigSweep :=
  numE.mem_sweepSigs ecOps valid_ecOps enum_numE _ cE FsE cE_sigE

theorem sigSweep_good : ∀ y ∈ sigSweep, goodRP 1 y = true ∧ goodCP 1 y = true := by
  have : sigSweep.all (fun y => goodRP 1 y && goodCP 1 y) = true := by decide +kernel
  simpa using this

set_option maxRecDepth 20000 in
theorem checkRP_sweep : checkSums goodRP sigSweep 1 = true :=
  checkSums_one (by decide) (by decide) fun y hy => (sigSweep_good y hy).1

set_option maxRecDepth 20000 in
theorem checkCP_sweep : checkSums goodCP (sigB ++ sigSweep) 1 = true :=
  checkSums_one (by decide) (by decide) fun y hy => (List.mem_append.1 hy).elim
    (sigB_good y) fun hy => (sigSweep_good y hy).2

/-- **ECRP and ECCP of the error correction of the Steane code through the backward sweep**
(`t = 1`; the statement of `Steane.ec_isFTEC_sigCheck`, with the single-fault signatures from one
backward sweep in place of one simulation per fault). -/
theorem ec_isFTEC_sweep : (ecFrag.ecGadget (ecTrack 0)).IsFTEC V 1 :=
  ec_isSynShift.isFTEC_of_check Steane713.code.hat_le_dual 1 cE cE_zero cE_add sigSweep
    mem_sigSweep sigB mem_sigB goodRP goodCP goodRP_sound (fun s x h => goodCP_sound s x h)
    checkRP_sweep checkCP_sweep

end FTQCLean.Tower.Steane
