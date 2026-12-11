/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneMB

/-!
# `FT(C)` from a fault-tolerant protocol over an arbitrary code (Definition 10.6)

`FTQCLean.FT.ExRec.HilbertSteaneMB` builds `FT(C)` from a protocol of Definition 10.5
(`QCode.FTProtocol`) only for stabilizer codes whose ideal decoder is that of a frame. This file
removes the stabilizer hypothesis: the protocol may be over **any code** `C ⊆ ∀ i, X i` with
**any ideal decoder** (Definition 10.8, `QCode.IdealDecoder`), provided the decoder has a unitary
\*-decoder (Section 14.4.2), which is what the multi-block simulation `HilbertMB.MBSim` of
Lemma 14.5 runs on.

## The model

A block code `Q` (`HilbertMB.BlockCode`: a unitary `Q.D` from the physical register of a block to
logical times syndrome registers, and syndrome filters `Q.filt r`) is a **\*-decoder of the ideal
decoder** `D` (`HilbertMB.BlockCode.IsStarDecoderOf`) when
* the rows of `Q.D` of the syndrome `k` are the Kraus operator of `D` with the label `e k`, for a
  relabelling `e` of the syndromes by the Kraus labels of `D` (so `D` is the "decode then trace
  out the syndrome" channel of `Q.D`), and
* the `r`-filter of the code (`QCode.filterProj`, the projector on the states with at most `r`
  errors, Definition 10.7) is `1 ⊗ Q.filt r` in decoded coordinates.

These are the two facts the stabilizer case uses (`HilbertMB.Stab.gDec_mul_apply`,
`HilbertMB.Stab.gDec_conj_blockFilterProj`); for a stabilizer frame they hold
(`HilbertMB.Stab.blockCode_isStarDecoderOf`).

## Main statements

* `HilbertMB.BlockCode.IsStarDecoderOf.isGab_of_isFTGate`, `isECb_of_isFTEC`,
  `isGaMB_of_isFTBlockGate`: the gadget properties of Chapter 10 for an arbitrary code
  (Definitions 10.10, 10.11, 10.17, 10.18 and eqs. (10.12), (10.14) for several blocks) are the
  decoded properties of the multi-block simulation.
* `HilbertMB.BlockCode.protocol_ec_admissible'`, `protocol_gate₁_admissible'`,
  `protocol_gate_admissible'`, `protocol_storage_admissible'` (**Definition 10.6 for a protocol
  over an arbitrary code**): the EC, gate and storage gadgets of the protocol, placed on the blocks
  of the locations of `C`, are admissible gadgets of `mbSim`, so Theorem 14.1
  (`mbSim_correct`), Lemma 14.5, Theorem 14.2 and Theorem 14.6 (`mbSim_levelReduces`) hold for
  `FT(C)` built from the protocol.
* `HilbertMB.Stab.blockCode_isStarDecoderOf`: the stabilizer instance.

## Restrictions

* The ideal decoder must have a unitary \*-decoder: `|Lb| · |Rb| = |Y|` with the Kraus operators
  of the decoder as the row blocks. A general ideal decoder is only an isometry `Y → Lb × K`
  (Stinespring), which is unitary only when its Kraus rank is `|Y| / |Lb|`; the reordering of
  `FT(C)` in Lemma 14.5 (`HilbertMB.MBSim`) uses the unitarity of the \*-decoder.
* As in `HilbertSteaneMB`, the preparation and measurement gadgets of the protocol are not used
  (the strip circuit starts from the encoded input and reads the decoded output).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5–10.8, 10.10, 10.11, 10.17, 10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace BlockCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Lb Rb : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] {Cq : QCode (∀ i, X i)} {t : ℕ}

/-- **A block code is a \*-decoder of an ideal decoder** (Section 14.4.2 for an arbitrary code):
the row blocks of `Q.D` are the Kraus operators of the ideal decoder `D`, and the filters of the
code are the syndrome filters `1 ⊗ Q.filt r` in decoded coordinates. -/
structure IsStarDecoderOf (Q : BlockCode (∀ i, X i) Lb Rb) (D : QCode.IdealDecoder Cq t Lb) :
    Prop where
  rows : ∃ e : Rb ≃ D.dec.Index, ∀ k l y, Q.D (l, k) y = D.dec.op (e k) l y
  filt : ∀ r, Q.D * QCode.filterProj Cq r * Q.Dᴴ = (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r

namespace IsStarDecoderOf

variable {Q : BlockCode (∀ i, X i) Lb Rb} {D : QCode.IdealDecoder Cq t Lb}
  (hQ : Q.IsStarDecoderOf D)

theorem D_conj_mul (M N : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Q.D * (M * N) * Q.Dᴴ = (Q.D * M * Q.Dᴴ) * (Q.D * N * Q.Dᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q.Dᴴ Q.D, Q.D_isometry, Matrix.one_mul]

include hQ

/-- **The decoded form of ideal-decoder correctness** (Definition 10.11 and the ECCP in decoded
coordinates): an operator that the ideal decoder sees as `U` on `r`-filtered inputs acts on
`1 ⊗ Q.filt r` as `U` times an operator on the syndromes. -/
theorem exists_of_decodeCorrect {U : Matrix Lb Lb ℂ} {N : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {r : ℕ} (h : D.DecodeCorrect r U N) :
    ∃ A : Matrix Rb Rb ℂ, Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = U ⊗ₖ A := by
  obtain ⟨e, he⟩ := hQ.rows
  obtain ⟨A₀, hA₀⟩ := h
  set Pr := QCode.filterProj Cq r
  let A : Matrix Rb Rb ℂ := fun k k' => A₀ (e k) (e k')
  have hA : ∀ k, D.dec.op (e k) * N * Pr = ∑ k', A k k' • (U * D.dec.op (e k') * Pr) :=
    fun k => by
      rw [hA₀ (e k)]
      exact (Equiv.sum_comp e fun j => A₀ (e k) j • (U * D.dec.op j * Pr)).symm
  have hrow : ∀ {Z : Type} (M : Matrix (∀ i, X i) Z ℂ) (l : Lb) (k : Rb) (x : Z),
      (Q.D * M) (l, k) x = (D.dec.op (e k) * M) l x := by
    intro Z M l k x
    simp only [Matrix.mul_apply, he]
  have key : Q.D * (N * Pr) = (U ⊗ₖ A) * (Q.D * Pr) := by
    ext ⟨l, k⟩ x
    rw [hrow, ← Matrix.mul_assoc, hA k, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [hrow]
    ring
  refine ⟨A * Q.filt r, ?_⟩
  calc Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r)
      = Q.D * N * Q.Dᴴ * (Q.D * Pr * Q.Dᴴ) := by rw [hQ.filt]
    _ = Q.D * (N * Pr) * Q.Dᴴ := by rw [D_conj_mul]
    _ = (U ⊗ₖ A) * (Q.D * Pr * Q.Dᴴ) := by
        rw [key]
        simp only [Matrix.mul_assoc]
    _ = U ⊗ₖ (A * Q.filt r) := by
        rw [hQ.filt, ← mul_kronecker_mul, Matrix.mul_one]

/-- **The FT gate properties of an arbitrary code are the decoded gate properties of one block**
(Definitions 10.10, 10.11). -/
theorem isGab_of_isFTGate {U : Matrix Lb Lb ℂ} {N : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ}
    (h : D.IsFTGate U N s) : Q.IsGab t U N s := by
  refine ⟨fun r hr => ?_, fun r hr => hQ.exists_of_decodeCorrect (h.gcp r hr)⟩
  have h1 := QCode.mapsFilter_iff_filterProj.1 (h.gpp r hr)
  have h2 := congrArg (fun M => Q.D * M * Q.Dᴴ) h1
  rw [D_conj_mul, D_conj_mul, D_conj_mul, hQ.filt, hQ.filt] at h2
  exact h2

/-- **The ECRP and ECCP of an arbitrary code are the decoded EC properties of one block**
(Definitions 10.17, 10.18). -/
theorem isECb_of_isFTEC {N : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTEC N s) :
    Q.IsECb t N s := by
  refine ⟨fun hs => ?_, fun r hr => hQ.exists_of_decodeCorrect (h.eccp r hr)⟩
  have hN : QCode.filterProj Cq s * N = N :=
    PauliFrame.matrix_eq_of_forall_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec]
      exact QCode.filterProj_mulVec_eq_self_iff.2 (h.ecrp hs v)
  rw [← hQ.filt, ← D_conj_mul, hN]

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B]

omit hQ in
/-- **The rows of the \*-decoder of the blocks are the Kraus operators of the ideal decoder of the
blocks** (Definition 10.8 on several blocks). -/
theorem gDec_mul_apply {e : Rb ≃ D.dec.Index} (he : ∀ k l y, Q.D (l, k) y = D.dec.op (e k) l y)
    {Z : Type} (M : Matrix (B → ∀ i, X i) Z ℂ) (l : B → Lb) (k : B → Rb) (x : Z) :
    (Q.gDec B * M) (l, k) x = ((D.blockDec B).op (fun a => e (k a)) * M) l x := by
  have hrow : ∀ y, Q.gDec B (l, k) y = (D.blockDec B).op (fun a => e (k a)) l y := by
    intro y
    simp [BlockCode.gDec, piKronecker_apply, QCode.IdealDecoder.blockDec_op, he]
  simp only [Matrix.mul_apply, hrow]

/-- **The filters of the blocks in decoded coordinates.** -/
theorem gDec_conj_blockFilterProj (r : B → ℕ) :
    Q.gDec B * QCode.blockFilterProj (B := B) Cq r * (Q.gDec B)ᴴ =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt univ r := by
  rw [BlockCode.gDec_conj, BlockCode.one_kronecker_gFilt, QCode.blockFilterProj,
    conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
  congr 2
  funext b
  simp only [Finset.mem_univ, ↓reduceIte]
  exact hQ.filt (r b)

/-- **The multi-block GPP and GCP of an arbitrary code give the decoded multi-block properties**
(eqs. (10.12), (10.14)). -/
theorem isGaMB_of_isFTBlockGate {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTBlockGate U op s) :
    Q.IsGaMB t univ U op s := by
  obtain ⟨e, he⟩ := hQ.rows
  set Pr := QCode.blockFilterProj (B := B) Cq
  refine ⟨ManyBody.isSupportedOn_univ _, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := QCode.mapsBlockFilter_iff_blockFilterProj.1 (h.gpp r hr)
    have h2 := congrArg (fun M => Q.gDec B * M * (Q.gDec B)ᴴ) h1
    rw [BlockCode.gDec_conj_mul, BlockCode.gDec_conj_mul, BlockCode.gDec_conj_mul,
      hQ.gDec_conj_blockFilterProj, hQ.gDec_conj_blockFilterProj] at h2
    exact h2
  · obtain ⟨A₀, hA₀⟩ := h.gcp r hr
    let eB : (B → Rb) ≃ (B → D.dec.Index) := Equiv.piCongrRight fun _ => e
    let A : Matrix (B → Rb) (B → Rb) ℂ := fun k k' => A₀ (eB k) (eB k')
    have hA : ∀ k : B → Rb, (D.blockDec B).op (fun a => e (k a)) * op * Pr r =
        ∑ k' : B → Rb, A k k' • (U * (D.blockDec B).op (fun a => e (k' a)) * Pr r) := fun k => by
      rw [show (fun a => e (k a)) = eB k from rfl, hA₀ (eB k)]
      exact (Equiv.sum_comp eB fun j => A₀ (eB k) j • (U * (D.blockDec B).op j * Pr r)).symm
    have key : Q.gDec B * (op * Pr r) = (U ⊗ₖ A) * (Q.gDec B * Pr r) := by
      ext ⟨l, k⟩ x
      rw [gDec_mul_apply he, ← Matrix.mul_assoc, hA k, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [gDec_mul_apply he]
      ring
    refine ⟨A * Q.gFilt univ r, ?_⟩
    calc Q.gDec B * op * (Q.gDec B)ᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt univ r)
        = Q.gDec B * op * (Q.gDec B)ᴴ * (Q.gDec B * Pr r * (Q.gDec B)ᴴ) := by
          rw [hQ.gDec_conj_blockFilterProj]
      _ = Q.gDec B * (op * Pr r) * (Q.gDec B)ᴴ := by rw [BlockCode.gDec_conj_mul]
      _ = (U ⊗ₖ A) * (Q.gDec B * Pr r * (Q.gDec B)ᴴ) := by
          rw [key]
          simp only [Matrix.mul_assoc]
      _ = U ⊗ₖ (A * Q.gFilt univ r) := by
          rw [hQ.gDec_conj_blockFilterProj, ← mul_kronecker_mul, Matrix.mul_one]

end Blocks

end IsStarDecoderOf

/-! ### `FT(C)` from a protocol over an arbitrary code (Definition 10.6) -/

section Protocol

open HilbertStrip

variable {Q : BlockCode (∀ i, X i) Lb Rb} {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
  {Out : Type} {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Le Lg : Type}
  (P : QCode.FTProtocol Cq t Lb) (hQ : Q.IsStarDecoderOf P.dec)

include hQ

/-- **The EC gadget of a protocol over an arbitrary code is an admissible EC gadget of `FT(C)`**
(Definition 10.6: the EC gadget of the protocol on every link). -/
theorem protocol_ec_admissible' (k : Lk) {Fs : Finset Le} {K : KFam (B → ∀ i, X i)}
    (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.ec.Branch) (c : ℂ), P.ec.faults br ≤ Fs.card ∧
      K.op a = c • place1 (Λ.lblk k) (P.ec.op br)) :
    (Q.mbSim C Λ t Le Lg).admEC k Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  exact ⟨c • P.ec.op br, by rw [heq, place1_smul],
    ((hQ.isECb_of_isFTEC (P.ec_ft br)).mono hcard).smul c⟩

/-- **The single-block gate gadgets of a protocol over an arbitrary code are admissible gadgets
of `FT(C)`** (Definition 10.6). -/
theorem protocol_gate₁_admissible' {j : Fin (n + 2)} {b : B} (g : P.Gate₁)
    (hblk : Λ.blk j = {b}) (hj : C.gate j = place1 b (P.gate₁Logical g)) {Fs : Finset Lg}
    {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate₁ g).Branch) (c : ℂ), (P.gate₁ g).faults br ≤ Fs.card ∧
      K.op a = c • place1 b ((P.gate₁ g).op br)) :
    (Q.mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  change Q.IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hblk, hj, ← place1_smul]
  exact ((hQ.isGab_of_isFTGate (P.gate₁_ft g br)).smul c).isGaMB_place1 b |>.mono hcard

/-- **The multi-block gate gadgets of a protocol over an arbitrary code are admissible gadgets of
`FT(C)`** (Definition 10.6): the gadget of the protocol gate `g` on its `arity g` blocks, placed on
the blocks of the location through a labelling `e` of the blocks. -/
theorem protocol_gate_admissible' {j : Fin (n + 2)} (g : P.Gate)
    (e : Fin (P.arity g) ≃ {c // c ∈ Λ.blk j})
    (hj : C.gate j = ManyBody.place (X := fun _ => Lb) (Λ.blk j)
      ((P.gateLogical g).submatrix (blkEquiv e Lb) (blkEquiv e Lb)))
    {Fs : Finset Lg} {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate g).Branch) (c : ℂ), (P.gate g).faults br ≤ Fs.card ∧
      K.op a = c • ManyBody.place (X := fun _ => ∀ i, X i) (Λ.blk j)
        (((P.gate g).op br).submatrix (blkEquiv e (∀ i, X i)) (blkEquiv e (∀ i, X i)))) :
    (Q.mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  change Q.IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hj]
  exact (((hQ.isGaMB_of_isFTBlockGate (P.gate_ft g br)).relabel e).place.smul c).mono hcard

/-- **The storage gadget of a protocol over an arbitrary code is an admissible gadget of the wait
locations of one block** (Definition 10.6). -/
theorem protocol_storage_admissible' {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hj : C.gate j = 1) {Fs : Finset Lg} {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.storage.Branch) (c : ℂ), P.storage.faults br ≤ Fs.card ∧
      K.op a = c • place1 b (P.storage.op br)) :
    (Q.mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  have h' := ((hQ.isGab_of_isFTGate (P.storage_ft br)).smul c).isGaMB_place1 b
  rw [place1_one] at h'
  change Q.IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hblk, hj, ← place1_smul]
  exact h'.mono hcard

end Protocol

end BlockCode

/-! ### The stabilizer instance -/

namespace Stab

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} {t : ℕ}

/-- **The \*-decoder of a stabilizer frame is a \*-decoder of its ideal decoder**: the general
construction of `FT(C)` from a protocol applies to stabilizer codes. -/
theorem blockCode_isStarDecoderOf (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) :
    (blockCode F z).IsStarDecoderOf (F.toIdealDecoder z hMin hd) := by
  refine ⟨⟨Equiv.refl _, fun k l y => ?_⟩, fun r => ?_⟩
  · change _ = F.decodeKraus z k l y
    simp [F.decodeKraus_eq_submatrix z]
  · rw [← StabCode.projMatrix_errorSpace_eq_filterProj, F.projMatrix_errorSpace z]
    simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      F.conjTranspose_embed_mul_embed z, Matrix.one_mul]
    rw [Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z, Matrix.mul_one]

end Stab

end HilbertMB
