/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Prep
import FTQCLean.FT.Tower.Steane.SweepCheck

/-!
# The preparation of the Steane `|0̄⟩` through the fault-set check and the backward sweep

An instance of `Frag.faultSets_of_check` for a preparation: the output of the verified
preparation of `|0̄⟩` of the Steane code with a branch `F` of faults is `ρ F + corr (σ F)`, with
`ρ` the residual error on the block and `σ` the outcomes of the two verification blocks. The
signatures `(σ, ρ)` of the single faults are produced by one backward sweep of the fragment
(`Reflect.sweepSigs`) for `16` functionals, and the test on them is the Steane test of
`Steane.Prep` read off the encoding.

The result is the field `prepZero_faultSets` of `CSS.ChecksT` at `t = 1` for the Steane code
(Gottesman, *Surviving as a Quantum Computer in a Classical World*, Ch. 10 and §13.1 for the
conditions PPP and PCP of a preparation; AGP arXiv:quant-ph/0504218, §8–§9).

## Main results

* `Steane.prep0Out_eq` — the output of a branch is `ρ F + corr (σ F)`.
* `Steane.prepZero_faultSets_sweep` — the fault-set conditions of the preparation of `|0̄⟩` for
  `t = 1`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The decomposition of the output -/

/-- The outcomes of the two verification blocks of the preparation of `|0̄⟩`. -/
abbrev SP : Type := (Fin 7 → F2) × (Fin 7 → F2)

/-- The outcomes of the two verification blocks, as an additive map of the faults. -/
def synP : ((numFrag .prep0).Loc → Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2) →+ SP :=
  ((strGHom .prep0 55).prod (strGHom .prep0 69)).comp (numFrag .prep0).faultFlipHom

/-- The residual error on the block, as an additive map of the faults. -/
def resP : ((numFrag .prep0).Loc → Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2) →+
    Symp (Fin 1 × Fin 7) F2 :=
  restrictHom.comp (numFrag .prep0).faultFrameHom

/-- The mask of the `X` correction from the outcomes of the two verification blocks. -/
def corrMask (u : SP) : ℕ := if cls u.1 = cls u.2 then repC (cls u.1) else 0

/-- The correction from the outcomes of the two verification blocks. -/
def corrP (u : SP) : Symp (Fin 1 × Fin 7) F2 := restrictInl ((numG .prep0).dec (corrMask u, 0))

theorem gateTrack_prep0_zero (ρ : (numFrag .prep0).Loc → F2) :
    gateTrack .prep0 0 ρ = prepCorr .prep0 ρ := by
  unfold gateTrack
  rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero, zero_add, Frag.flipIn_zero_zero,
    add_zero]

theorem prep0Out_eq (F : ((numFrag .prep0).Loc → Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2)) :
    steane.faultOut .prep0 F = resP F + corrP (synP F) := by
  change restrictInl ((numFrag .prep0).outFrame 0 F) +
    gateTrack .prep0 0 ((numFrag .prep0).flipIn 0 F) = _
  rw [gateTrack_prep0_zero]
  rfl

/-! ### The encoding and the test -/

/-- The encoding of a signature: the classes of the two verification blocks and the classes of
the two parts of the residual error. -/
def cP (x : SP × Symp (Fin 1 × Fin 7) F2) : ℕ :=
  pk 4 (cls x.1.1) (pk 4 (cls x.1.2) (pk 4 (cls (Symp.x (blockFrame x.2 0)))
    (cls (Symp.z (blockFrame x.2 0)))))

theorem cP_zero : cP 0 = 0 := by
  simp [cP]

theorem cP_add (x y : SP × Symp (Fin 1 × Fin 7) F2) : cP (x + y) = cP x ^^^ cP y := by
  simp only [cP, Prod.fst_add, Prod.snd_add, blockFrame_add, map_add, cls_add]
  rw [pk_xor (cls_lt' _) (cls_lt' _), pk_xor (cls_lt' _) (cls_lt' _),
    pk_xor (cls_lt' _) (cls_lt' _)]

/-- The classes of the corrected residual error, read from an encoding. -/
def wclsP (y : ℕ) : ℕ × ℕ :=
  let c1 := y % 2 ^ 4
  let y1 := y >>> 4
  let c2 := y1 % 2 ^ 4
  let y2 := y1 >>> 4
  let r := if c1 = c2 then repC c1 else 0
  (y2 % 2 ^ 4 ^^^ clsOf r.testBit, y2 >>> 4)

theorem x_corrP (u : SP) : Symp.x (blockFrame (corrP u) 0) = vec7 (corrMask u) := by
  funext b
  change b2f ((corrMask u).testBit (7 * 0 + b.val)) = _
  rw [Nat.mul_zero, Nat.zero_add]
  rfl

theorem z_corrP (u : SP) : Symp.z (blockFrame (corrP u) 0) = 0 := by
  funext b
  change b2f ((0 : ℕ).testBit (7 * 0 + b.val)) = 0
  simp

theorem wclsP_cP (x : SP × Symp (Fin 1 × Fin 7) F2) :
    wclsP (cP x) = (cls (Symp.x (blockFrame (x.2 + corrP x.1) 0)),
      cls (Symp.z (blockFrame (x.2 + corrP x.1) 0))) := by
  simp only [wclsP, cP, pk_mod _ (cls_lt' _), pk_shiftRight _ (cls_lt' _), blockFrame_add,
    map_add, cls_add, x_corrP, z_corrP, cls_zero, Nat.xor_zero, cls_vec7]
  rfl

/-- The test of a signature of `s` faults: the corrected residual error passes the `s`-filter
(`s ≤ 1`) and is at most one error away from the stabilizer space of `|0̄⟩`. -/
def goodP (s y : ℕ) : Bool :=
  (if s = 0 then (wclsP y).1 % 8 == 0 && (wclsP y).2 % 8 == 0 else S1 (wclsP y).1 (wclsP y).2) &&
    inT1 false (wclsP y).1 (wclsP y).2

theorem goodP_sound (s : ℕ) (x : SP × Symp (Fin 1 × Fin 7) F2) (h : goodP s (cP x) = true) :
    PassesFilter (blockHat 1 Steane713.css.toStabCode.hat) s (x.2 + corrP x.1) ∧
      Decodes (blockHat 1 (CSS.zeroSpace Steane713.css)) 1 (x.2 + corrP x.1) 0 := by
  rw [goodP, wclsP_cP, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨passesFilter_blockHat_one rfl 0 ?_, decodes_blockHat_one rfl 0 ?_⟩
  · split_ifs at h1 with hs
    · subst hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact passesFilter_zero_of _ h1.1 h1.2
    · exact (passesFilter_one_of _ h1).mono (by omega)
  · rw [blockFrame_zero]
    obtain ⟨f, hf, hm⟩ := exists_add_mem_T_of false _ h2
    exact ⟨f, hf, by rwa [add_zero]⟩

/-! ### The functionals of the sweep -/

/-- The block of a preparation. -/
def j0 : Fin Kind.prep0.arity := ⟨0, by decide⟩

/-- The qubits of the block read by the row `i` of the class. -/
def blkQ (i : Fin 4) : List (Fin Kind.prep0.arity × Fin 7 ⊕ Fin 14) :=
  (rowL i).map fun b => .inl (j0, b)

/-- The functionals reading the classes of the `X` part of the residual error. -/
def xFP : List Fn :=
  (List.finRange 4).map fun i => ((0, maskQ (numG .prep0) (blkQ i)), [])

/-- The functionals reading the classes of the `Z` part of the residual error. -/
def zFP : List Fn :=
  (List.finRange 4).map fun i => ((maskQ (numG .prep0) (blkQ i), 0), [])

/-- The `16` functionals of the signature of the preparation of `|0̄⟩`, in the order of `cP`. -/
def FsP : List Fn := clsF 55 ++ (clsF 69 ++ (xFP ++ zFP))

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q] (N : Num Q)

omit [DecidableEq Q] in
theorem _root_.FTQCLean.Tower.Reflect.Num.pairA_zero_maskQ (qs : List Q) (v : Symp Q F2) :
    N.pairA (0, maskQ N qs) v = (qs.map (Symp.x v)).sum := by
  classical
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, zero_add]
  exact dotProduct_decV_maskQ N qs (Symp.x v)

omit [DecidableEq Q] in
theorem _root_.FTQCLean.Tower.Reflect.Num.pairA_maskQ_zero (qs : List Q) (v : Symp Q F2) :
    N.pairA (maskQ N qs, 0) v = (qs.map (Symp.z v)).sum := by
  classical
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, add_zero]
  exact dotProduct_decV_maskQ N qs (Symp.z v)

omit [DecidableEq Q] in
theorem _root_.FTQCLean.Tower.Reflect.Num.pairA_zero_zero (v : Symp Q F2) :
    N.pairA (0, 0) v = 0 := by
  have h0 : (fun q : Q => b2f ((0 : ℕ).testBit (N.ι q))) = 0 := by funext q; simp
  unfold Num.pairA
  dsimp only
  rw [h0, zero_dotProduct, zero_dotProduct, add_zero]

end Generic

theorem sum_x_blk (v : Symp (Fin Kind.prep0.arity × Fin 7 ⊕ Fin 14) F2) (l : List (Fin 7)) :
    ((l.map fun b => (Sum.inl (j0, b) : Fin Kind.prep0.arity × Fin 7 ⊕ Fin 14)).map
      (Symp.x v)).sum = (l.map (Symp.x (blockFrame (restrictInl v) j0))).sum := by
  rw [List.map_map]; rfl

theorem sum_z_blk (v : Symp (Fin Kind.prep0.arity × Fin 7 ⊕ Fin 14) F2) (l : List (Fin 7)) :
    ((l.map fun b => (Sum.inl (j0, b) : Fin Kind.prep0.arity × Fin 7 ⊕ Fin 14)).map
      (Symp.z v)).sum = (l.map (Symp.z (blockFrame (restrictInl v) j0))).sum := by
  rw [List.map_map]; rfl

variable (F : (numFrag .prep0).Loc → Symp (Fin 1 × Fin 7 ⊕ Fin 14) F2)

theorem absValP_row (s : ℕ) (i : Fin 4) :
    (numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0) ((0, 0), rowPos s i) F =
      clsVec (strG .prep0 ((numFrag .prep0).flipIn 0 F) s) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_zero, zero_add, clsVec_apply, rowPos, List.map_map]
  rfl

theorem absValP_x (i : Fin 4) :
    (numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0)
        ((0, maskQ (numG .prep0) (blkQ i)), []) F =
      clsVec (Symp.x (blockFrame (restrictInl ((numFrag .prep0).outFrame 0 F)) j0)) i := by
  unfold Num.absVal
  rw [Num.pairA_zero_maskQ, List.map_nil, List.sum_nil, add_zero, clsVec_apply, blkQ, sum_x_blk]
  rfl

theorem absValP_z (i : Fin 4) :
    (numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0)
        ((maskQ (numG .prep0) (blkQ i), 0), []) F =
      clsVec (Symp.z (blockFrame (restrictInl ((numFrag .prep0).outFrame 0 F)) j0)) i := by
  unfold Num.absVal
  rw [Num.pairA_maskQ_zero, List.map_nil, List.sum_nil, add_zero, clsVec_apply, blkQ, sum_z_blk]
  rfl

theorem bitsOfP_clsF (s : ℕ) :
    bitsOf ((clsF s).map fun f =>
        decide ((numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0) f F = 1)) =
      cls (strG .prep0 ((numFrag .prep0).flipIn 0 F) s) := by
  unfold clsF
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absValP_row]

theorem bitsOfP_xF :
    bitsOf (xFP.map fun f =>
        decide ((numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0) f F = 1)) =
      cls (Symp.x (blockFrame (restrictInl ((numFrag .prep0).outFrame 0 F)) j0)) := by
  unfold xFP
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absValP_x]

theorem bitsOfP_zF :
    bitsOf (zFP.map fun f =>
        decide ((numG .prep0).absVal (gateOps .prep0) (valid_gateOps .prep0) f F = 1)) =
      cls (Symp.z (blockFrame (restrictInl ((numFrag .prep0).outFrame 0 F)) j0)) := by
  unfold zFP
  rw [List.map_map, cls_eq_n4, n4_eq_bitsOf]
  refine congrArg bitsOf (List.map_congr_left fun i _ => ?_)
  rw [Function.comp_apply, absValP_z]

set_option maxRecDepth 20000 in
/-- **The encoded signature of a branch is the encoding of the `16` functionals.** -/
theorem cP_sig :
    cP ((synP.prod resP) F) =
      (numG .prep0).absEnc (gateOps .prep0) (valid_gateOps .prep0) FsP F := by
  unfold Num.absEnc FsP
  have h4 : ∀ s, (clsF s).length = 4 := fun _ => by simp [clsF]
  have hx : xFP.length = 4 := by simp [xFP]
  rw [List.map_append, bitsOf_append, List.map_append, bitsOf_append, List.map_append,
    bitsOf_append, List.length_map, List.length_map, List.length_map, h4, h4, hx, bitsOfP_clsF,
    bitsOfP_clsF, bitsOfP_xF, bitsOfP_zF]
  rfl

/-! ### The check -/

theorem enum_numG0 : Enum (numG .prep0) (List.range 21) :=
  enum_range (numG .prep0) 21
    (fun q => by
      rcases q with ⟨j, b⟩ | a
      · have hj : j.val < 1 := j.isLt
        have := b.isLt
        change 7 * j.val + b.val < 21
        omega
      · have := a.isLt
        change 7 * 1 + a.val < 21
        omega)
    (by
      have : ∀ i < 21, (numG .prep0).ι ((numG .prep0).dq i) = i := by decide +kernel
      exact this)

/-- The encoded signatures of the single faults of the preparation of `|0̄⟩`, from one backward
sweep. -/
def sigPrep0 : List ℕ := sweepSigs FsP (gateOps .prep0)

theorem mem_sigPrep0 :
    ∀ x ∈ (steane.gate .prep0).singleSigs (synP.prod resP), cP x ∈ sigPrep0 :=
  (numG .prep0).mem_sweepSigs (gateOps .prep0) (valid_gateOps .prep0) enum_numG0 _ cP FsP cP_sig

theorem sigPrep0_good : ∀ y ∈ sigPrep0, goodP 1 y = true := by
  have : sigPrep0.all (goodP 1) = true := by decide +kernel
  simpa using this

theorem checkP : checkSums goodP sigPrep0 1 = true :=
  checkSums_one (by decide) (by decide) sigPrep0_good

/-- **The fault-set conditions of the preparation of `|0̄⟩` of the Steane code** (`t = 1`; the
field `prepZero_faultSets` of `CSS.ChecksT` for the Steane code), through
`Frag.faultSets_of_check` and one backward sweep. -/
theorem prepZero_faultSets_sweep : ∀ S : Finset (steane.gate .prep0).Loc, #S ≤ 1 →
    ∀ p, (steane.gate .prep0).IsFaultSet S p →
      PassesFilter (blockHat 1 Steane713.css.toStabCode.hat) #S
          (steane.faultOut .prep0 ((steane.gate .prep0).faultSet S p)) ∧
        Decodes (blockHat 1 (CSS.zeroSpace Steane713.css)) 1
          (steane.faultOut .prep0 ((steane.gate .prep0).faultSet S p)) 0 :=
  (steane.gate .prep0).faultSets_of_check (steane.faultOut .prep0) resP synP corrP prep0Out_eq
    _ _ 1 cP cP_zero cP_add sigPrep0 mem_sigPrep0 goodP goodP_sound checkP

end FTQCLean.Tower.Steane
