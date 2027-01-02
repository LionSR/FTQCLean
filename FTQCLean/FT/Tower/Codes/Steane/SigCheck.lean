/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.FrameCircuit
import FTQCLean.FT.Tower.Codes.Steane.Tracked
import FTQCLean.FT.Tower.Certificates.SigCheck
import FTQCLean.FT.Tower.Certificates.Reflect.Skip

/-!
# The error correction of the Steane code through the signature checker

A consistency check of the signature checker (`FTQCLean.FT.Tower.Certificates.SigCheck`): ECRP and
ECCP of the error-correction fragment of the Steane code for `t = 1` (`Steane.ec_isFTEC`, proved by
the single-fault reduction in `FTQCLean.FT.Tower.Codes.Steane.ECProof`) are derived again, through
the shifted-syndrome form and the Boolean check on signatures (`Frag.IsSynShift.isFTEC_of_check`).
The existing proof is not replaced.

* The rule of error correction (`Steane.ecRule`) decodes the syndrome group `Steane.SU`: the
  Hamming syndromes of the two syndrome blocks and the classes of the three verification blocks.
  An input error flips only the two syndromes (`Steane.synE`); the decoder satisfies the shift
  condition (`Steane.ecCorrOf_shift`), so error correction decodes a shifted syndrome
  (`Steane.ec_isSynShift`), although it is not syndrome-linear in the sense of
  `Frag.IsSynLinear` (the verification outcomes are not syndromes of input errors).
* A signature is encoded by the syndromes and the classes of the residual error
  (`Steane.cE`, 26 bits); the tests are the lookups `Steane.S1` and `Steane.inW1V`.
* The encoded signatures of the single faults are computed by the bit-mask simulation
  (`Reflect.Num.mem_sigList`) and checked by the kernel in six ranges of locations.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions
10.16–10.18, Sections 12.3 and 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main statements

* `FTQCLean.Tower.Steane.ec_isSynShift`: error correction decodes a shifted syndrome.
* `FTQCLean.Tower.Steane.ec_isFTEC_sigCheck`: ECRP and ECCP for `t = 1`, through the checker.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### Arithmetic of classes -/

theorem clsOf_xor (m n : ℕ) : clsOf (m ^^^ n).testBit = clsOf m.testBit ^^^ clsOf n.testBit := by
  simp only [clsOf, Nat.testBit_xor, FrameCircuit.ite_xor_xor, Nat.xor_assoc, Nat.xor_comm,
      Nat.xor_left_comm]

theorem n3_add (s s' : Fin 3 → F2) : n3 (s + s') = n3 s ^^^ n3 s' := by
  revert s s'; decide

theorem n3_lt (s : Fin 3 → F2) : n3 s < 2 ^ 3 := by
  revert s; decide

theorem n4_lt (s : Fin 4 → F2) : n4 s < 2 ^ 4 := by
  revert s; decide

theorem cls_lt' (v : Fin 7 → F2) : cls v < 2 ^ 4 := cls_lt v

@[simp] theorem n3_zero : n3 0 = 0 := rfl

@[simp] theorem n4_zero : n4 0 = 0 := rfl

/-! ### The shifted-syndrome form -/

/-- The syndrome group of the rule of error correction: the Hamming syndromes of the two syndrome
blocks and the classes of the three verification blocks. -/
abbrev SU : Type := (Fin 3 → F2) × (Fin 4 → F2) × (Fin 3 → F2) × (Fin 4 → F2) × (Fin 4 → F2)

/-- The `X` part, as an additive map. -/
def xHom : Symp (Fin 7) F2 →+ (Fin 7 → F2) := (Symp.x : Symp (Fin 7) F2 →ₗ[F2] _).toAddMonoidHom

/-- The `Z` part, as an additive map. -/
def zHom : Symp (Fin 7) F2 →+ (Fin 7 → F2) := (Symp.z : Symp (Fin 7) F2 →ₗ[F2] _).toAddMonoidHom

/-- The syndrome of an input error: the Hamming syndromes of its two parts, and no verification
outcome. -/
def synE : Symp (Fin 7) F2 →+ SU :=
  (synVec.comp xHom).prod ((0 : Symp (Fin 7) F2 →+ (Fin 4 → F2)).prod
    ((synVec.comp zHom).prod ((0 : Symp (Fin 7) F2 →+ (Fin 4 → F2)).prod 0)))

set_option maxRecDepth 20000 in
theorem ecRule_syn_rinE (e : Symp (Fin 7) F2) : ecRule.syn (rinE e) = synE e := by
  change (synVec (strV (rinE e) 53), clsVec (strV (rinE e) 39), synVec (strV (rinE e) 143),
    clsVec (strV (rinE e) 99), clsVec (strV (rinE e) 129)) = _
  rw [strV_rinE_53, strV_rinE_143, strV_rinE_zero e 39 (Or.inl (by norm_num)),
    strV_rinE_zero e 99 (Or.inr (by norm_num)), strV_rinE_zero e 129 (Or.inr (by norm_num)),
    map_zero]
  rfl

theorem cls_x_numB_add (v : Symp (Fin 7) F2) (s : ℕ × ℕ) :
    cls (Symp.x (v + numB.dec s)) = cls (Symp.x v) ^^^ clsOf s.1.testBit := by
  rw [map_add, cls_add, x_numB_dec, cls_vec7]

theorem cls_z_numB_add (v : Symp (Fin 7) F2) (s : ℕ × ℕ) :
    cls (Symp.z (v + numB.dec s)) = cls (Symp.z v) ^^^ clsOf s.2.testBit := by
  rw [map_add, cls_add, z_numB_dec, cls_vec7]

theorem shiftX_nat : ∀ c < 16, ∀ a < 8,
    (c ^^^ clsOf (decN (c % 8 ^^^ a)).testBit ^^^ clsOf (decN a).testBit) % 8 = 0 := by
  decide

theorem shiftZ_nat : ∀ c < 16, ∀ b < 8, ∀ a0 < 16,
    (c ^^^ clsOf (ecCorr 0 a0 (c % 8 ^^^ b) 0 0).2.testBit ^^^
      clsOf (ecCorr 0 a0 b 0 0).2.testBit) % 8 = 0 := by
  decide

/-- **The shift condition of the decoder of error correction**: shifting the syndromes by those
of an error `e` adds `e` modulo the normalizer. -/
theorem ecCorrOf_shift (e : Symp (Fin 7) F2) (u : SU) :
    e + ecCorrOf (synE e + u) + ecCorrOf u ∈ Symp.dual V := by
  rw [mem_dualV_iff]
  have hu : synE e + u = (synVec (Symp.x e) + u.1, u.2.1, synVec (Symp.z e) + u.2.2.1,
      u.2.2.2.1, u.2.2.2.2) := by
    change (synVec (Symp.x e) + u.1, 0 + u.2.1, synVec (Symp.z e) + u.2.2.1, 0 + u.2.2.2.1,
      0 + u.2.2.2.2) = _
    simp only [zero_add]
  simp only [hu, ecCorrOf, cls_x_numB_add, cls_z_numB_add, n3_add, ← cls_mod_eight]
  constructor
  · simp only [ecCorr, clsOf_xor]
    have h := shiftX_nat _ (cls_lt (Symp.x e)) _ (n3_lt u.1)
    generalize clsOf (if n4 u.2.2.2.1 = n4 u.2.2.2.2 then repC (n4 u.2.2.2.1) else 0).testBit = r
    rw [← h]
    congr 1
    simp only [Nat.xor_assoc, Nat.xor_comm r, Nat.xor_self, Nat.xor_zero]
  · have h := shiftZ_nat _ (cls_lt (Symp.z e)) _ (n3_lt u.2.2.1) _ (n4_lt u.2.1)
    simpa only [ecCorr, Nat.xor_assoc] using h

/-- **Error correction of the Steane code decodes a shifted syndrome** (`Frag.IsSynShift`), with
the rule `Steane.ecRule`. -/
theorem ec_isSynShift :
    ecFrag.IsSynShift (ecTrack 0) V synE ecCorrOf
      ((restrictHom.comp ecFrag.faultFrameHom) + (0 : (ecFrag.Loc → F2) →+ _).comp
        ecFrag.faultFlipHom) (ecRule.syn.comp ecFrag.faultFlipHom) :=
  Frag.isSynShift_of_rule (fun e => (ec_input e).1) 0 ecRule.syn
    (fun x => (ecTrack_zero x).trans (ecRule_eval x).symm)
    (fun e => (congrArg ecRule.syn (ec_input e).2).trans (ecRule_syn_rinE e))
    (fun _ => rfl) ecCorrOf_shift
    (fun n hn => by
      have hn' := (mem_dualV_iff n).1 hn
      have hx : synVec (Symp.x n) = 0 := by
        have : n3 (synVec (Symp.x n)) = 0 := by rw [← cls_mod_eight, hn'.1]
        revert this; generalize synVec (Symp.x n) = s; revert s; decide
      have hz : synVec (Symp.z n) = 0 := by
        have : n3 (synVec (Symp.z n)) = 0 := by rw [← cls_mod_eight, hn'.2]
        revert this; generalize synVec (Symp.z n) = s; revert s; decide
      change (synVec (Symp.x n), 0, synVec (Symp.z n), 0, 0) = 0
      rw [hx, hz]; rfl)

/-! ### The encoding of signatures -/

/-- The encoding of a signature: the two syndromes, the three classes of the verification
blocks, and the classes of the two parts of the residual error. -/
def enc (u : SU) (v : Symp (Fin 7) F2) : ℕ :=
  pk 3 (n3 u.1) (pk 4 (n4 u.2.1) (pk 3 (n3 u.2.2.1) (pk 4 (n4 u.2.2.2.1)
    (pk 4 (n4 u.2.2.2.2) (pk 4 (cls (Symp.x v)) (cls (Symp.z v)))))))

/-- The encoding of a signature, as a function of the pair. -/
def cE (x : SU × Symp (Fin 7) F2) : ℕ := enc x.1 x.2

theorem cE_zero : cE 0 = 0 := by
  simp [cE, enc]

theorem cE_add (x y : SU × Symp (Fin 7) F2) : cE (x + y) = cE x ^^^ cE y := by
  simp only [cE, enc, Prod.fst_add, Prod.snd_add, map_add, n3_add, n4_add, cls_add]
  rw [pk_xor (n3_lt _) (n3_lt _), pk_xor (n4_lt _) (n4_lt _), pk_xor (n3_lt _) (n3_lt _),
    pk_xor (n4_lt _) (n4_lt _), pk_xor (n4_lt _) (n4_lt _), pk_xor (cls_lt' _) (cls_lt' _)]

/-- The classes of the corrected residual error, read from an encoding. -/
def wcls (y : ℕ) : ℕ × ℕ :=
  let a := y % 2 ^ 3
  let y1 := y >>> 3
  let a0 := y1 % 2 ^ 4
  let y2 := y1 >>> 4
  let b := y2 % 2 ^ 3
  let y3 := y2 >>> 3
  let b0 := y3 % 2 ^ 4
  let y4 := y3 >>> 4
  let b1 := y4 % 2 ^ 4
  let y5 := y4 >>> 4
  (y5 % 2 ^ 4 ^^^ clsOf (ecCorr a a0 b b0 b1).1.testBit,
    y5 >>> 4 ^^^ clsOf (ecCorr a a0 b b0 b1).2.testBit)

theorem wcls_cE (x : SU × Symp (Fin 7) F2) :
    wcls (cE x) = (cls (Symp.x (x.2 + ecCorrOf x.1)), cls (Symp.z (x.2 + ecCorrOf x.1))) := by
  simp only [wcls, cE, enc, pk_mod _ (n3_lt _), pk_shiftRight _ (n3_lt _), pk_mod _ (n4_lt _),
    pk_shiftRight _ (n4_lt _), pk_mod _ (cls_lt' _), pk_shiftRight _ (cls_lt' _), ecCorrOf,
    cls_x_numB_add, cls_z_numB_add]

/-- The test of ECRP: the corrected residual error has the syndromes of an error of weight at
most `s` (`s ≤ 1`). -/
def goodRP (s y : ℕ) : Bool :=
  if s = 0 then (wcls y).1 % 8 == 0 && (wcls y).2 % 8 == 0 else S1 (wcls y).1 (wcls y).2

/-- The test of ECCP: the corrected residual error is at most one error away from the stabilizer
space. -/
def goodCP (_ y : ℕ) : Bool := inW1V (wcls y).1 (wcls y).2

theorem goodRP_sound (s : ℕ) (x : SU × Symp (Fin 7) F2) (h : goodRP s (cE x) = true) :
    PassesFilter V s (x.2 + ecCorrOf x.1) := by
  rw [goodRP, wcls_cE] at h
  split_ifs at h with hs
  · subst hs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact passesFilter_zero_of _ h.1 h.2
  · exact (passesFilter_one_of _ h).mono (by omega)

theorem goodCP_sound (s : ℕ) (x : SU × Symp (Fin 7) F2) (h : goodCP s (cE x) = true) :
    Decodes V 1 (x.2 + ecCorrOf x.1) 0 := by
  rw [goodCP, wcls_cE] at h
  obtain ⟨f, hf, hm⟩ := exists_add_mem_V_of _ h
  exact ⟨f, hf, by rwa [add_zero]⟩

/-! ### The signatures of the single faults -/

/-- The encoded signature of a simulated branch: the classes read from the flips and the classes
of the final data error. -/
def runEnc (r : (ℕ × ℕ) × List Bool) : ℕ :=
  match r with
  | ((x, z), bs) =>
    pk 3 (clsAt bs 53 % 8) (pk 4 (clsAt bs 39) (pk 3 (clsAt bs 143 % 8) (pk 4 (clsAt bs 99)
      (pk 4 (clsAt bs 129) (pk 4 (clsOf x.testBit) (clsOf z.testBit))))))

/-- The encoded signature of the single fault with mask `m` at the position `l`. -/
def fRun (l : ℕ) (m : ℕ × ℕ) : ℕ := runEnc (run (pairs ecOps (single l m)) (0, 0))

/-- The encoded signatures of the single faults of error correction. -/
def sigA : List ℕ := sigList ecOps fRun

set_option maxRecDepth 20000 in
theorem enc_ecRule_syn (r : Fin ecOps.length → F2) (v : Symp (Fin 7) F2) :
    enc (ecRule.syn r) v = pk 3 (cls (strV r 53) % 8) (pk 4 (cls (strV r 39))
      (pk 3 (cls (strV r 143) % 8) (pk 4 (cls (strV r 99)) (pk 4 (cls (strV r 129))
        (pk 4 (cls (Symp.x v)) (cls (Symp.z v))))))) := by
  simp only [enc, cls_mod_eight]
  rfl

/-- The signature map of error correction. -/
abbrev sigE : (ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) →+ SU × Symp (Fin 7) F2 :=
  Frag.sigHom ((restrictHom.comp ecFrag.faultFrameHom) +
    (0 : (ecFrag.Loc → F2) →+ _).comp ecFrag.faultFlipHom) (ecRule.syn.comp ecFrag.faultFlipHom)

set_option maxRecDepth 20000 in
theorem sigE_apply (F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2) :
    sigE F = (ecRule.syn (ecFrag.flipIn 0 F), restrictInl (ecFrag.outFrame 0 F)) := by
  simp [Frag.sigHom]
  rfl

set_option maxRecDepth 20000 in
theorem cE_single (l : Fin ecOps.length) (m : ℕ × ℕ) :
    cE (sigE fun i : Fin ecOps.length => numE.dec (single l.val m i.val)) = fRun l.val m := by
  set F : ecFrag.Loc → Symp (Fin 7 ⊕ Fin 35) F2 :=
    fun i : Fin ecOps.length => numE.dec (single l.val m i.val)
  obtain ⟨hs1, hs2⟩ := ec_sim (single l.val m) F (fun _ => rfl) (0, 0)
  rw [Num.dec_zero] at hs1 hs2
  have hlen : (run (pairs ecOps (single l.val m)) (0, 0)).2.length = 150 := by
    rw [length_run, length_pairs, length_ecOps]
  rw [fRun]
  generalize run (pairs ecOps (single l.val m)) (0, 0) = r at hs1 hs2 hlen
  obtain ⟨⟨x, z⟩, bs⟩ := r
  have hc := fun start (hs : start + 7 ≤ 150) =>
    cls_strV_of (ecFrag.flipIn 0 F) bs hlen hs2 start hs
  have hD : restrictInl (ecFrag.outFrame 0 F) = numB.dec (x, z) :=
    (congrArg restrictInl hs1).trans (restrictInl_numE_dec _)
  rw [sigE_apply, cE]
  refine (enc_ecRule_syn (ecFrag.flipIn 0 F) _).trans ?_
  rw [hD, cls_numB_x, cls_numB_z, hc 53 (by norm_num),
    hc 39 (by norm_num), hc 143 (by norm_num), hc 99 (by norm_num), hc 129 (by norm_num)]
  rfl

theorem mem_sigA : ∀ x ∈ ecFrag.sigs ((restrictHom.comp ecFrag.faultFrameHom) +
    (0 : (ecFrag.Loc → F2) →+ _).comp ecFrag.faultFlipHom) (ecRule.syn.comp ecFrag.faultFlipHom),
    cE x ∈ sigA :=
  numE.mem_sigList ecOps valid_ecOps _ cE fRun fun l m _ => cE_single l m

/-! ### The signatures of the input errors of weight one -/

/-- The encoded signature of the input error with masks `x`, `z` (supported on one qubit). -/
def inEnc (x z : ℕ) : ℕ :=
  pk 3 (clsOf x.testBit % 8) (pk 4 0 (pk 3 (clsOf z.testBit % 8) (pk 4 0 (pk 4 0
    (pk 4 (clsOf x.testBit) (clsOf z.testBit))))))

/-- The encoded signatures of the input errors of weight one. -/
def sigB : List ℕ :=
  (List.range 7).flatMap fun i => [false, true].flatMap fun a => [false, true].map fun b =>
    inEnc (setBit 0 i a) (setBit 0 i b)

theorem mem_sigB : ∀ x ∈ Frag.inSigs synE, cE x ∈ sigB := by
  rintro x ⟨g, hg, rfl⟩
  obtain ⟨i, a, b, rfl⟩ := numB.exists_mask_of_weight_le_one g hg.le
  simp only [sigB, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  refine ⟨i.val, i.isLt, a, by cases a <;> simp, b, by cases b <;> simp, ?_⟩
  change _ = enc (synVec (Symp.x _), 0, synVec (Symp.z _), 0, 0) _
  rw [enc, ← cls_mod_eight, ← cls_mod_eight, cls_numB_x, cls_numB_z]
  rfl

/-! ### The checks -/

/-! The kernel computes the signature of a single fault from its position on
(`Reflect.runBits`), with the flips as the bits of one number. -/

/-- The class of the block of seven outcomes from the step `start`, read off the bits of `N`. -/
def clsN (N start : ℕ) : ℕ := clsOf fun i => N.testBit (start + i)

/-- `runEnc` on the flips as the bits of a number. -/
def runEncN (r : (ℕ × ℕ) × ℕ) : ℕ :=
  match r with
  | ((x, z), N) =>
    pk 3 (clsN N 53 % 8) (pk 4 (clsN N 39) (pk 3 (clsN N 143 % 8) (pk 4 (clsN N 99)
      (pk 4 (clsN N 129) (pk 4 (clsOf x.testBit) (clsOf z.testBit))))))

/-- The encoded signature of the single fault with mask `m` at the position `l`, simulated from
`l` on. -/
def fRunN (l : ℕ) (m : ℕ × ℕ) : ℕ :=
  runEncN (runBits (pairsFrom (single l m) (ecOps.drop l) l) l (0, 0) 0)

theorem clsOf_congr {b b' : ℕ → Bool} (h : ∀ i < 7, b i = b' i) : clsOf b = clsOf b' := by
  simp only [clsOf, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num)]

theorem clsN_eq (bs : List Bool) (hbs : bs.length = 150) (N start : ℕ) (hs : start + 7 ≤ 150)
    (hN : ∀ j, N.testBit j = bs.reverse.getD j false) : clsN N start = clsAt bs start := by
  refine clsOf_congr fun i hi => ?_
  rw [hN, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_reverse' (j := 149 - (start + i)) (by omega)]

theorem fRunN_eq (l : ℕ) (m : ℕ × ℕ) (hl : l ≤ 150) : fRunN l m = fRun l m := by
  have hl' : l ≤ ecOps.length := by rw [length_ecOps]; exact hl
  have h1 := runBits_single_fst ecOps l m hl'
  have h2 := testBit_runBits_single ecOps l m hl'
  have hlen : (run (pairs ecOps (single l m)) (0, 0)).2.length = 150 := by
    rw [length_run, length_pairs, length_ecOps]
  rw [fRunN, fRun]
  generalize runBits (pairsFrom (single l m) (ecOps.drop l) l) l (0, 0) 0 = r at h1 h2
  generalize run (pairs ecOps (single l m)) (0, 0) = r' at h1 h2 hlen
  obtain ⟨⟨x, z⟩, N⟩ := r
  obtain ⟨⟨x', z'⟩, bs⟩ := r'
  simp only at h1 h2 hlen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  simp only [runEncN, runEnc, clsN_eq bs hlen N 53 (by norm_num) h2,
    clsN_eq bs hlen N 39 (by norm_num) h2, clsN_eq bs hlen N 143 (by norm_num) h2,
    clsN_eq bs hlen N 99 (by norm_num) h2, clsN_eq bs hlen N 129 (by norm_num) h2]

/-- Both tests on the single faults at the positions `lo, …, lo + n - 1`. -/
def sigChunkOK (lo n : ℕ) : Bool :=
  (List.range' lo n).all fun l =>
    (masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)).all fun m =>
      force (fRunN l m) fun y => goodRP 1 y && goodCP 1 y

theorem sigChunkOK_0 : sigChunkOK 0 15 = true := by decide +kernel

theorem sigChunkOK_15 : sigChunkOK 15 15 = true := by decide +kernel

theorem sigChunkOK_30 : sigChunkOK 30 15 = true := by decide +kernel

theorem sigChunkOK_45 : sigChunkOK 45 15 = true := by decide +kernel

theorem sigChunkOK_60 : sigChunkOK 60 15 = true := by decide +kernel

theorem sigChunkOK_75 : sigChunkOK 75 15 = true := by decide +kernel

theorem sigChunkOK_90 : sigChunkOK 90 15 = true := by decide +kernel

theorem sigChunkOK_105 : sigChunkOK 105 15 = true := by decide +kernel

theorem sigChunkOK_120 : sigChunkOK 120 15 = true := by decide +kernel

theorem sigChunkOK_135 : sigChunkOK 135 15 = true := by decide +kernel

theorem sigA_good (y : ℕ) (hy : y ∈ sigA) : goodRP 1 y = true ∧ goodCP 1 y = true := by
  simp only [sigA, Reflect.sigList, List.mem_flatMap, List.mem_range, List.mem_map,
    length_ecOps] at hy
  obtain ⟨l, hl, m, hm, rfl⟩ := hy
  have key : ∀ lo n, sigChunkOK lo n = true → lo ≤ l → l < lo + n →
      goodRP 1 (fRun l m) = true ∧ goodCP 1 (fRun l m) = true := by
    intro lo n h h1 h2
    simp only [sigChunkOK, List.all_eq_true, List.mem_range'_1, Bool.and_eq_true, force_eq] at h
    rw [← fRunN_eq l m (by omega)]
    exact h l ⟨h1, h2⟩ m hm
  have h : ∀ k < 10, sigChunkOK (15 * k) 15 = true := by
    intro k hk
    interval_cases k
    exacts [sigChunkOK_0, sigChunkOK_15, sigChunkOK_30, sigChunkOK_45, sigChunkOK_60,
      sigChunkOK_75, sigChunkOK_90, sigChunkOK_105, sigChunkOK_120, sigChunkOK_135]
  exact key (15 * (l / 15)) 15 (h _ (by omega)) (by omega) (by omega)

set_option maxRecDepth 20000 in
theorem sigB_good : ∀ y ∈ sigB, goodCP 1 y = true := by
  have : sigB.all (goodCP 1) = true := by decide +kernel
  simpa using this

set_option maxRecDepth 20000 in
theorem checkRP : checkSums goodRP sigA 1 = true :=
  checkSums_one (by decide) (by decide) fun y hy => (sigA_good y hy).1

set_option maxRecDepth 20000 in
theorem checkCP : checkSums goodCP (sigB ++ sigA) 1 = true :=
  checkSums_one (by decide) (by decide) fun y hy => (List.mem_append.1 hy).elim
    (sigB_good y) fun hy => (sigA_good y hy).2

/-- **ECRP and ECCP of the error correction of the Steane code through the signature checker**
(`t = 1`; the same statement as `Steane.ec_isFTEC`, proved independently by
`Frag.IsSynShift.isFTEC_of_check`). -/
theorem ec_isFTEC_sigCheck : (ecFrag.ecGadget (ecTrack 0)).IsFTEC V 1 :=
  ec_isSynShift.isFTEC_of_check Steane713.code.hat_le_dual 1 cE cE_zero cE_add sigA mem_sigA
    sigB mem_sigB goodRP goodCP goodRP_sound (fun s x h => goodCP_sound s x h) checkRP checkCP

end FTQCLean.Tower.Steane
