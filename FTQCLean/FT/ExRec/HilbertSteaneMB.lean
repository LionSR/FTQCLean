/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertBlockCode
import FTQCLean.FT.ExRec.HilbertCodeSim
import FTQCLean.FT.GeneralCode.Protocol

/-!
# Multi-block Steane simulations: Theorem 14.1 for the `CNOT` exRec, Theorem 14.6 for Clifford+`T`

`FTQCLean.FT.ExRec.HilbertCodeSim` proves Theorem 14.6 in Hilbert space for one block of the
Steane code (single-qubit circuits with `H` and `T`). This file instantiates the multi-block
simulation of `FTQCLean.FT.ExRec.HilbertBlockCode` with stabilizer codes and proves, for the
Steane code with `t = 1`, the two-block GPP and GCP of the transversal `CNOT`, Theorem 14.1 for
the `CNOT` exRec with the Hilbert-space Steane EC circuits, and Lemma 14.5, Theorem 14.2 and
Theorem 14.6 with all hypotheses discharged for universal multi-qubit Clifford+`T` circuits.

## The model

* **Stabilizer block codes** (`HilbertMB.Stab.blockCode`): the \*-decoder `(F.embed z)†` and the
  syndrome filters of a frame `F`, for any stabilizer code and any number of logical qubits per
  block; the stabilizer gadget properties are the decoded ones (`isGab_of_isGa`,
  `isECb_of_isFTECH`), and so are the multi-block properties of an arbitrary code
  (`QCode.IdealDecoder.IsFTBlockGate`, for the ideal decoder of the frame:
  `isGaMB_of_isFTBlockGate`).
* **The transversal `CNOT`** from the block `b₁` to the block `b₂` (`cxGad`): `CNOT` on the
  `i`-th qubits of the two blocks followed by an arbitrary operator `Fo i` on them (a Kraus
  operator of a CP fault at the pair `i`; `Fo i = 1` off the fault path). Its logical gate is the
  `CNOT` of the encoded qubits (`blkCX_mul_encoder`, for every frame with `X̄ = X^⊗7`,
  `Z̄ = Z^⊗7`).
* **The multi-block Steane simulation** (`steaneMB`): `HilbertMB.BlockCode.mbSim` for the Steane
  code, `t = 1`, EC gadgets of 49 locations, gadgets of 28 locations; the circuits are
  `HilbertStrip.StripCircuit`s on the logical register `B → Fin 1 → F2` (one Steane block per
  qubit) with the layout `HilbertMB.Layout.ofBlocks`.

## Main statements

* `HilbertMB.Stab.transversal_isGaMB` (**Proposition 11.1 for `m` blocks in decoded
  coordinates**), `HilbertMB.Stab.steaneCX_isGaMB` (**two-block GPP and GCP of the transversal
  `CNOT`**, eqs. (10.12), (10.14), arbitrary faults by Theorem 10.1), `steaneT_isGaMB`,
  `steaneH_isGaMB`, `steaneWait_isGaMB`, `steaneEC_isECb` (the other Steane gadgets on a block).
* `HilbertMB.Stab.steaneCXExRec_correct` (**Theorem 14.1 for the `CNOT` exRec**: leading and
  trailing Steane EC circuits on both blocks, the transversal `CNOT`, arbitrary CP faults, at most
  one fault).
* `HilbertMB.Stab.steaneMB_correct` (`MBSim.Correct` with `t = 1`), `steaneMB_levelReduces`
  (**Theorem 14.6**, `A = 98 |B| + 28`), `steaneMB_statDist_le` (eq. (14.59), one level).
* `HilbertMB.Stab.steaneMB_ec_admissible`, `steaneMB_T_admissible`, `steaneMB_H_admissible`,
  `steaneMB_CX_admissible`, `steaneMB_wait_admissible`: the concrete noisy gadgets are admissible;
  `steaneMB_nonempty`: realizations exist for every Clifford+`T` circuit (`IsCliffordTLoc`).
* `HilbertMB.Stab.protocol_ec_admissible`, `protocol_gate₁_admissible`,
  `protocol_gate_admissible`, `protocol_storage_admissible` (**Definition 10.6 for a protocol of
  Definition 10.5**, `QCode.FTProtocol`, over a stabilizer code with the ideal decoder of a
  frame): the gadgets of the protocol, placed on the blocks of the locations of `C`, are
  admissible gadgets of the multi-block simulation, so Theorem 14.1 (`mbSim_correct`) and
  Theorem 14.6 (`mbSim_levelReduces`) hold for `FT(C)` built from the protocol, with any number of
  logical qubits per block.
* `HilbertMB.Stab.steaneMB_universal` (**Lemma 14.5, Theorem 14.2 and Theorem 14.6 with all
  hypotheses discharged for universal multi-qubit Clifford+`T` circuits at one level**) and the
  example `HilbertMB.Stab.Example.htCnot_levelReduces` (`H`, `T` and `CNOT` on two encoded
  qubits).

## Explicit hypotheses and restrictions

* No persistent environment (as in `HilbertCodeSim`); faults are arbitrary CP maps at the faulty
  locations of each gadget.
* The magic ancilla of the `T` gadget is the ideal encoded `T̄ |+̄⟩` followed by a fault location
  on each qubit (`FTQCLean.FT.ExRec.HilbertTInjection`); its fault-tolerant preparation is not
  constructed.
* The admissible EC maps used for non-vacuity are the ideal-syndrome EC gadgets; trace
  preservation of the noisy Steane EC circuit family is not proved (its Kraus operators are
  admissible, `steaneMB_ec_admissible`).
* The preparation and the measurement are single locations acting on all blocks (the circuit
  model of `HilbertStrip.StripCircuit`), so the exRec size bound `A = 98 |B| + 28` depends on the
  number of blocks; one level of concatenation only.
* `FT(C)` from a protocol: only for protocols over stabilizer codes whose ideal decoder is that of
  a frame (the multi-block simulation needs a unitary \*-decoder, which a general
  `QCode.IdealDecoder` does not provide); the preparation and measurement gadgets of the protocol
  are not used (the simulation starts from the encoded input and reads the decoded output).

## Remarks on the book

* Theorem 14.1 is proved in the book for one block, the multi-block case being "extremely
  similar". The multi-block chain (14.9)–(14.14) indeed goes through with product filters: the
  leading EC gadgets of the input blocks produce filters `s_b`, the gadget's GPP (10.12) bounds
  every output block by `∑ s_b + s`, and the ECCP of the trailing EC of an output block `b` needs
  `∑ s_b + s + s'_b ≤ t`, implied by goodness. It needs every block entering the gadget to carry
  a leading EC gadget (`HilbertMB.Layout.Fed`).
* The two-block GPP of the transversal `CNOT` (eq. (10.12)) is proved here from Proposition 11.1
  for the stabilizer ideal decoder; the book's filters are the separate filters of the two blocks,
  as here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, 10.17, 10.18 (eqs. (10.12), (10.14)), Theorem 10.1,
Proposition 11.1, Section 11.3, Sections 12.3.1, 13.2, Theorem 14.1, Corollary 14.4, Lemma 14.5,
Theorems 14.2 and 14.6, eqs. (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace Stab

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι}

/-! ### A stabilizer code as a block code -/

omit [DecidableEq ι] [DecidableEq lam] in
theorem syndromeFilter_mono (F : S.Frame lam κ) {r r' : ℕ} (h : r ≤ r') :
    Pauli.syndromeFilter F.gen r' * Pauli.syndromeFilter F.gen r =
      Pauli.syndromeFilter F.gen r := by
  rw [Pauli.syndromeFilter, Pauli.syndromeFilter, diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases h1 : ∃ E : Pauli ι, E.weight ≤ r ∧ Pauli.syndrome F.gen E = s
  · obtain ⟨E, hE, hs⟩ := h1
    rw [ite_eq_left ⟨E, hE.trans h, hs⟩, ite_eq_left ⟨E, hE, hs⟩, one_mul]
  · rw [ite_eq_right h1, mul_zero]

omit [DecidableEq ι] [DecidableEq lam] in
theorem syndromeFilter_mulVec_single (F : S.Frame lam κ) (r : ℕ) :
    Pauli.syndromeFilter F.gen r *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext s
  rw [Pauli.syndromeFilter, mulVec_diagonal]
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left ⟨1, by simp, by simp⟩, one_mul]
  · simp [hs0]

/-- **One block of a stabilizer code as a block code**: the \*-decoder `(F.embed z)†`
(Section 14.4.2) and the syndrome filters `Pauli.syndromeFilter F.gen r` (Definition 10.7 in
decoded coordinates, `StabCode.Frame.projMatrix_errorSpace`). -/
noncomputable def blockCode (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) :
    BlockCode (ι → F2) (lam → F2) (κ → F2) where
  D := (F.embed z)ᴴ
  D_isometry := by rw [conjTranspose_conjTranspose, F.embed_mul_conjTranspose z]
  D_unitary := by rw [conjTranspose_conjTranspose, F.conjTranspose_embed_mul_embed z]
  filt := Pauli.syndromeFilter F.gen
  filt_isHermitian := Pauli.isHermitian_syndromeFilter _
  filt_mono _ _ h := syndromeFilter_mono F h
  zero := 0
  filt_zero := syndromeFilter_mulVec_single F

variable (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) {t : ℕ}

@[simp]
theorem blockCode_D : (blockCode F z).D = (F.embed z)ᴴ :=
  rfl

@[simp]
theorem blockCode_filt (r : ℕ) : (blockCode F z).filt r = Pauli.syndromeFilter F.gen r :=
  rfl

variable {F z}

/-- **The stabilizer GPP and GCP are the block-code properties** (Definitions 10.10, 10.11 in
decoded coordinates, `Gadget.mapsErrorSpace_iff_starPasses`,
`Gadget.idealDecodeCorrect_iff_starCorrect`). -/
theorem isGab_of_isGa {U : Matrix (lam → F2) (lam → F2) ℂ} {N : Matrix (ι → F2) (ι → F2) ℂ}
    {s : ℕ} (h : Gadget.IsGa F z t U N s) : (blockCode F z).IsGab t U N s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := (Gadget.mapsErrorSpace_iff_starPasses F z).1 (h.prop r hr)
    simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose]
    exact h1
  · have h1 := (Gadget.idealDecodeCorrect_iff_starCorrect F z).1 (h.correct r hr)
    simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose]
    exact h1

/-- **The stabilizer ECRP and ECCP are the block-code properties** (Definitions 10.17, 10.18 in
decoded coordinates). -/
theorem isECb_of_isFTECH {N : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ}
    (h : Gadget.IsFTECH F z t N s) : (blockCode F z).IsECb t N s := by
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · have h1 := Gadget.filter_mul_starDecode_of_forall_mem F z (h.ecrp hs)
    simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc, h1]
  · have h1 := (Gadget.idealDecodeCorrect_iff_starCorrect F z).1 (h.eccp r hr)
    simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose]
    exact h1

/-! ### From the multi-block properties of an arbitrary code to decoded coordinates -/

section Bridge

variable (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) {B : Type} [Fintype B] [DecidableEq B]

include hMin hd in
/-- **The rows of the \*-decoder of the blocks are the Kraus operators of the ideal decoder of the
blocks** (Definition 10.8 on several blocks): the row of the syndromes `k` of the product
decoder is `⨂ a, decodeKraus (k a)`. -/
theorem gDec_mul_apply {Z : Type} (M : Matrix (B → ι → F2) Z ℂ) (l : B → lam → F2)
    (k : B → κ → F2) (x : Z) :
    ((blockCode F z).gDec B * M) (l, k) x =
      (((F.toIdealDecoder z hMin hd).blockDec B).op k * M) l x := by
  have hrow : ∀ y, (blockCode F z).gDec B (l, k) y =
      ((F.toIdealDecoder z hMin hd).blockDec B).op k l y := by
    intro y
    change _ = (piKronecker fun a => F.decodeKraus z (k a)) l y
    simp [BlockCode.gDec, piKronecker_apply, F.decodeKraus_eq_submatrix z]
  simp only [Matrix.mul_apply, hrow]

/-- **The filters of the blocks in decoded coordinates**: `⨂ a, Π_{r a}` is `1 ⊗ ⨂ a, f (r a)`
after the \*-decoder of the blocks (`StabCode.Frame.projMatrix_errorSpace` on every block). -/
theorem gDec_conj_blockFilterProj (r : B → ℕ) :
    (blockCode F z).gDec B * QCode.blockFilterProj (X := fun _ : ι => F2) S.codeSpace r *
        ((blockCode F z).gDec B)ᴴ =
      (1 : Matrix (B → lam → F2) (B → lam → F2) ℂ) ⊗ₖ (blockCode F z).gFilt univ r := by
  rw [BlockCode.gDec_conj, BlockCode.one_kronecker_gFilt, QCode.blockFilterProj,
    conjTranspose_piKronecker, piKronecker_mul, piKronecker_mul]
  congr 2
  funext b
  rw [← StabCode.projMatrix_errorSpace_eq_filterProj, F.projMatrix_errorSpace z]
  simp only [blockCode_D, blockCode_filt, conjTranspose_conjTranspose, Finset.mem_univ,
    ↓reduceIte, ← Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z, Matrix.one_mul]
  rw [Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z, Matrix.mul_one]

include hMin hd in
/-- **The multi-block GPP and GCP of an arbitrary code give the decoded multi-block properties**
(Gottesman, eqs. (10.12), (10.14) for the stabilizer ideal decoder): a gate branch on the blocks
`B` satisfying `QCode.IdealDecoder.IsFTBlockGate` for the ideal decoder of the frame satisfies
`IsGaMB` on all of `B`. -/
theorem isGaMB_of_isFTBlockGate {U : Matrix (B → lam → F2) (B → lam → F2) ℂ}
    {op : Matrix (B → ι → F2) (B → ι → F2) ℂ} {s : ℕ}
    (h : (F.toIdealDecoder z hMin hd).IsFTBlockGate U op s) :
    (blockCode F z).IsGaMB t univ U op s := by
  set Q := blockCode F z
  set Pr := QCode.blockFilterProj (B := B) (X := fun _ : ι => F2) S.codeSpace
  refine ⟨ManyBody.isSupportedOn_univ _, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := QCode.mapsBlockFilter_iff_blockFilterProj.1 (h.gpp r hr)
    have h2 := congrArg (fun M => Q.gDec B * M * (Q.gDec B)ᴴ) h1
    rw [BlockCode.gDec_conj_mul, BlockCode.gDec_conj_mul, BlockCode.gDec_conj_mul,
      gDec_conj_blockFilterProj, gDec_conj_blockFilterProj] at h2
    exact h2
  · obtain ⟨A₀, hA₀⟩ := h.gcp r hr
    let A : Matrix (B → κ → F2) (B → κ → F2) ℂ := A₀
    have hA : ∀ k : B → κ → F2, ((F.toIdealDecoder z hMin hd).blockDec B).op k * op * Pr r =
        ∑ j : B → κ → F2, A k j •
          (U * ((F.toIdealDecoder z hMin hd).blockDec B).op j * Pr r) := hA₀
    have key : Q.gDec B * (op * Pr r) = (U ⊗ₖ A) * (Q.gDec B * Pr r) := by
      ext ⟨l, k⟩ x
      rw [gDec_mul_apply hMin hd, ← Matrix.mul_assoc, hA k, Matrix.mul_apply,
        Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [gDec_mul_apply hMin hd]
      ring
    refine ⟨A * Q.gFilt univ r, ?_⟩
    calc Q.gDec B * op * (Q.gDec B)ᴴ *
          ((1 : Matrix (B → lam → F2) (B → lam → F2) ℂ) ⊗ₖ Q.gFilt univ r)
        = Q.gDec B * op * (Q.gDec B)ᴴ * (Q.gDec B * Pr r * (Q.gDec B)ᴴ) := by
          rw [gDec_conj_blockFilterProj]
      _ = Q.gDec B * (op * Pr r) * (Q.gDec B)ᴴ := by rw [BlockCode.gDec_conj_mul]
      _ = (U ⊗ₖ A) * (Q.gDec B * Pr r * (Q.gDec B)ᴴ) := by
          rw [key]
          simp only [Matrix.mul_assoc]
      _ = U ⊗ₖ (A * Q.gFilt univ r) := by
          rw [gDec_conj_blockFilterProj, ← mul_kronecker_mul, Matrix.mul_one]

include hMin hd in
/-- **Proposition 11.1 for `m` blocks in decoded coordinates** (Gottesman, p. 180, with
Theorem 10.1): a transversal gadget `⨂ i, Fᵢ Vᵢ` on the blocks `B` (unitary `Vᵢ` on the `i`-th
qubits of all blocks implementing the logical gate `U`, arbitrary operators `Fᵢ` after `Vᵢ` on
the fault path `Φ`, `#Φ ≤ s`) satisfies the decoded multi-block GPP and GCP. -/
theorem transversal_isGaMB {V Fo : ι → Matrix (B → F2) (B → F2) ℂ} (hV : ∀ i, (V i)ᴴ * V i = 1)
    {U : Matrix (B → lam → F2) (B → lam → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : ι => F2) V *
      piKronecker (fun _ : B => F.encoderMatrix z) = piKronecker (fun _ : B => F.encoderMatrix z) *
          U)
    {Φ : Finset ι} {s : ℕ} (hΦ : Φ.card ≤ s) (hF : ∀ i ∉ Φ, Fo i = 1) :
    (blockCode F z).IsGaMB t univ U (QCode.transversalOp (X := fun _ : ι => F2)
      fun i => Fo i * V i) s :=
  isGaMB_of_isFTBlockGate hMin hd
    ((F.toIdealDecoder z hMin hd).transversal_isFTBlockGate hV hU hΦ hF)

end Bridge

/-! ### `FT(C)` from a fault-tolerant protocol (Definition 10.6) -/

section Protocol

open HilbertStrip BlockCode

variable {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t : ℕ} {hMin : F.IsMinWeight}
  {hd : S.DistGE (2 * t + 1)} {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → lam → F2) Out} {Lk : Type} {Λ : Layout n B Lk} {Le Lg : Type}
  (P : QCode.FTProtocol (X := fun _ : ι => F2) S.codeSpace t (lam → F2))
  (hP : P.dec = F.toIdealDecoder z hMin hd)

include hP

/-- **The EC gadget of a protocol is an admissible EC gadget of `FT(C)`** (Definition 10.6: the
EC gadget of the protocol on every link): a trace-preserving map whose Kraus operators are
multiples of EC branches of the protocol `P` (Definition 10.5, for a stabilizer code with the
ideal decoder of the frame) on the block of the link, with at most as many faults as faulty
locations. -/
theorem protocol_ec_admissible (k : Lk) {Fs : Finset Le} {K : KFam (B → ι → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.ec.Branch) (c : ℂ), P.ec.faults br ≤ Fs.card ∧
      K.op a = c • place1 (Λ.lblk k) (P.ec.op br)) :
    ((blockCode F z).mbSim C Λ t Le Lg).admEC k Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  have h := P.ec_ft br
  rw [hP] at h
  have h' := isECb_of_isFTECH ((Gadget.isFTECH_iff_isFTEC F z hMin hd).2 h)
  exact ⟨c • P.ec.op br, by rw [heq, place1_smul], (h'.mono hcard).smul c⟩

/-- **The single-block gate gadgets of a protocol are admissible gadgets of `FT(C)`**
(Definition 10.6: the gadget of the protocol for the gate of the location). -/
theorem protocol_gate₁_admissible {j : Fin (n + 2)} {b : B} (g : P.Gate₁)
    (hblk : Λ.blk j = {b}) (hj : C.gate j = place1 b (P.gate₁Logical g)) {Fs : Finset Lg}
    {K : KFam (B → ι → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate₁ g).Branch) (c : ℂ), (P.gate₁ g).faults br ≤ Fs.card ∧
      K.op a = c • place1 b ((P.gate₁ g).op br)) :
    ((blockCode F z).mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  have h := P.gate₁_ft g br
  rw [hP] at h
  change (blockCode F z).IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hblk, hj, ← place1_smul]
  exact ((isGab_of_isGa ((Gadget.isGa_iff_isFTGate F z hMin hd).2 h)).smul c).isGaMB_place1 b
    |>.mono hcard

/-- **The multi-block gate gadgets of a protocol are admissible gadgets of `FT(C)`**
(Definition 10.6): the gadget of the protocol gate `g` on its `arity g` blocks, placed on the
blocks of the location through a labelling `e` of the blocks, for the placed logical gate. -/
theorem protocol_gate_admissible {j : Fin (n + 2)} (g : P.Gate)
    (e : Fin (P.arity g) ≃ {c // c ∈ Λ.blk j})
    (hj : C.gate j = ManyBody.place (X := fun _ => lam → F2) (Λ.blk j)
      ((P.gateLogical g).submatrix (blkEquiv e (lam → F2)) (blkEquiv e (lam → F2))))
    {Fs : Finset Lg} {K : KFam (B → ι → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate g).Branch) (c : ℂ), (P.gate g).faults br ≤ Fs.card ∧
      K.op a = c • ManyBody.place (X := fun _ => ι → F2) (Λ.blk j)
        (((P.gate g).op br).submatrix (blkEquiv e (ι → F2)) (blkEquiv e (ι → F2)))) :
    ((blockCode F z).mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  have h := P.gate_ft g br
  rw [hP] at h
  change (blockCode F z).IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hj]
  exact (((isGaMB_of_isFTBlockGate hMin hd h).relabel e).place.smul c).mono hcard

/-- **The storage gadget of a protocol is an admissible gadget of the wait locations of one block**
(Definition 10.6). -/
theorem protocol_storage_admissible {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hj : C.gate j = 1) {Fs : Finset Lg} {K : KFam (B → ι → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.storage.Branch) (c : ℂ), P.storage.faults br ≤ Fs.card ∧
      K.op a = c • place1 b (P.storage.op br)) :
    ((blockCode F z).mbSim C Λ t Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  have h := P.storage_ft br
  rw [hP] at h
  have h' := ((isGab_of_isGa ((Gadget.isGa_iff_isFTGate F z hMin hd).2 h)).smul c).isGaMB_place1 b
  rw [place1_one] at h'
  change (blockCode F z).IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  rw [heq, hblk, hj, ← place1_smul]
  exact h'.mono hcard

end Protocol


/-! ### The transversal `CNOT` between two blocks -/

section CNOT

variable {J : Type} [Fintype J] [DecidableEq J] (j₁ j₂ : J)

/-- The values of the blocks `J` after `CNOT` from the block `j₁` to the block `j₂`. -/
def blkCXBits {A : Type} [Add A] (y : J → A) : J → A :=
  Function.update y j₂ (y j₂ + y j₁)

omit [Fintype J] in
theorem blkCXBits_blkCXBits {A : Type} [AddMonoid A] (h2 : ∀ a : A, a + a = 0) (hj : j₁ ≠ j₂)
    (y : J → A) : blkCXBits j₁ j₂ (blkCXBits j₁ j₂ y) = y := by
  funext a
  simp only [blkCXBits, Function.update_self, Function.update_of_ne hj, add_assoc, h2, add_zero]
  by_cases ha : a = j₂
  · subst ha
    simp
  · simp [ha]

/-- **The `CNOT` from the block `j₁` to the block `j₂`**, a permutation matrix on `J → A`. -/
def blkCX (A : Type) [Add A] [DecidableEq A] : Matrix (J → A) (J → A) ℂ :=
  Matrix.of fun x y => if x = blkCXBits j₁ j₂ y then 1 else 0

variable {j₁ j₂} {A : Type} [AddMonoid A] [Fintype A] [DecidableEq A]

theorem blkCX_mul_apply (h2 : ∀ a : A, a + a = 0) (hj : j₁ ≠ j₂) {Z : Type}
    (M : Matrix (J → A) Z ℂ) (x : J → A) (l : Z) :
    (blkCX j₁ j₂ A * M) x l = M (blkCXBits j₁ j₂ x) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (blkCXBits j₁ j₂ x)]
  · rw [blkCX, Matrix.of_apply, blkCXBits_blkCXBits j₁ j₂ h2 hj, ite_eq_left rfl, one_mul]
  · intro y _ hy
    rw [blkCX, Matrix.of_apply, ite_eq_right, zero_mul]
    intro hxy
    exact hy (by rw [hxy, blkCXBits_blkCXBits j₁ j₂ h2 hj])
  · simp

theorem mul_blkCX_apply {Z : Type} (M : Matrix Z (J → A) ℂ) (x : Z) (l : J → A) :
    (M * blkCX j₁ j₂ A) x l = M x (blkCXBits j₁ j₂ l) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (blkCXBits j₁ j₂ l)]
  · rw [blkCX, Matrix.of_apply, ite_eq_left rfl, mul_one]
  · intro y _ hy
    rw [blkCX, Matrix.of_apply, ite_eq_right hy, mul_zero]
  · simp

/-- The `CNOT` between two blocks is unitary. -/
theorem blkCX_unitary (h2 : ∀ a : A, a + a = 0) (hj : j₁ ≠ j₂) :
    (blkCX j₁ j₂ A)ᴴ * blkCX j₁ j₂ A = 1 := by
  ext x y
  rw [mul_blkCX_apply, conjTranspose_apply, blkCX, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : ¬ blkCXBits j₁ j₂ y = blkCXBits j₁ j₂ x := fun h => hxy (by
      rw [← blkCXBits_blkCXBits j₁ j₂ h2 hj x, ← h, blkCXBits_blkCXBits j₁ j₂ h2 hj y])
    rw [ite_eq_right hne, ite_eq_right hxy, star_zero]

omit [AddMonoid A] [Fintype A] in
/-- **The transversal `CNOT` between two blocks**: the `CNOT` from `j₁` to `j₂` on the `i`-th
qubits of the blocks, for every `i` (Definition 11.1), is the `CNOT` of the blocks. -/
theorem transversalOp_blkCX {ι : Type} [Fintype ι] :
    QCode.transversalOp (X := fun _ : ι => F2) (fun _ => blkCX j₁ j₂ F2) =
      blkCX j₁ j₂ (ι → F2) := by
  ext x y
  rw [QCode.transversalOp_apply]
  simp only [blkCX, Matrix.of_apply]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  simp only [Finset.mem_univ, forall_const, funext_iff, blkCXBits, Function.update_apply]
  constructor
  · intro h a i
    have := h i a
    split_ifs at this ⊢ with ha
    · exact this
    · exact this
  · intro h i a
    have := h a i
    split_ifs at this ⊢ with ha
    · rw [this]
      rfl
    · exact this

end CNOT

/-! ### The transversal `CNOT` of the Steane code -/

section SteaneCNOT

open Steane713 Hamming743 PauliFrame.TInjection HilbertStrip.CodeSim

variable {J : Type} [Fintype J] [DecidableEq J] {j₁ j₂ : J}

theorem parity_add (a b : Fin 7 → F2) : parity (a + b) = parity a + parity b := by
  simp only [parity, Pi.add_apply, Finset.sum_add_distrib]

/-- **The transversal `CNOT` is the logical `CNOT` of the Steane code** (Gottesman,
Section 11.3): `CNOT^⊗7` between two blocks maps the encoded basis state `|l₁⟩|l₂⟩` to
`|l₁⟩|l₁ + l₂⟩`, for every frame with the transversal logical operators `X̄ = X^⊗7`,
`Z̄ = Z^⊗7`. -/
theorem blkCX_mul_encoder {κ : Type} (F : Steane713.code.Frame (Fin 1) κ)
    (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX) (z : F.toLogicalFrame.ZeroState)
    (hj : j₁ ≠ j₂) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun _ => blkCX j₁ j₂ F2) *
        piKronecker (fun _ : J => F.encoderMatrix z) =
      piKronecker (fun _ : J => F.encoderMatrix z) * blkCX j₁ j₂ (Fin 1 → F2) := by
  rw [transversalOp_blkCX]
  ext x l
  rw [blkCX_mul_apply PauliFrame.f2_add_self hj, mul_blkCX_apply, piKronecker_apply,
      piKronecker_apply]
  have h₂ : j₂ ∈ (univ : Finset J) := Finset.mem_univ _
  have h₁ : j₁ ∈ (univ : Finset J).erase j₂ := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h₂, ← Finset.mul_prod_erase _ _ h₁,
    ← Finset.mul_prod_erase _ (fun a => F.encoderMatrix z (x a) (blkCXBits j₁ j₂ l a)) h₂,
    ← Finset.mul_prod_erase _ (fun a => F.encoderMatrix z (x a) (blkCXBits j₁ j₂ l a)) h₁]
  have hrest : ∏ a ∈ ((univ : Finset J).erase j₂).erase j₁,
      F.encoderMatrix z (blkCXBits j₁ j₂ x a) (l a) =
        ∏ a ∈ ((univ : Finset J).erase j₂).erase j₁,
          F.encoderMatrix z (x a) (blkCXBits j₁ j₂ l a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha2 : a ≠ j₂ := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
    simp only [blkCXBits, Function.update_of_ne ha2]
  rw [hrest, ← mul_assoc, ← mul_assoc]
  refine congrArg (· * _) ?_
  simp only [blkCXBits, Function.update_self, Function.update_of_ne hj,
    encoderMatrix_apply F hZ hX z, Pi.add_apply]
  by_cases h1 : checkMatrix *ᵥ x j₁ = 0 ∧ parity (x j₁) = l j₁ 0
  · rw [ite_eq_left h1]
    have hiff : (checkMatrix *ᵥ (x j₂ + x j₁) = 0 ∧ parity (x j₂ + x j₁) = l j₂ 0) ↔
        (checkMatrix *ᵥ x j₂ = 0 ∧ parity (x j₂) = l j₂ 0 + l j₁ 0) := by
      rw [Matrix.mulVec_add, h1.1, add_zero, parity_add, h1.2]
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        rw [← hb, add_assoc, PauliFrame.f2_add_self, add_zero]
      · rintro ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        rw [hb, add_assoc, PauliFrame.f2_add_self, add_zero]
    rw [if_congr hiff rfl rfl]
  · rw [ite_eq_right h1]
    ring

end SteaneCNOT

/-! ### The Steane gadgets on several blocks -/

section SteaneGadgets

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit HilbertStrip.CodeSim
  BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {κ : Type} [Fintype κ] [DecidableEq κ]
  (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)

/-- The two blocks `b₁`, `b₂` of a two-block gate. -/
abbrev pairBlocks (b₁ b₂ : B) : Finset B := {b₁, b₂}

omit [Fintype B] in
theorem mem_pairBlocks_left (b₁ b₂ : B) : b₁ ∈ pairBlocks b₁ b₂ := Finset.mem_insert_self _ _

omit [Fintype B] in
theorem mem_pairBlocks_right (b₁ b₂ : B) : b₂ ∈ pairBlocks b₁ b₂ :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- **The logical `CNOT` from the qubit of block `b₁` to the qubit of block `b₂`** on the logical
register `B → Fin 1 → F2` of the encoded circuit. -/
noncomputable def cxL (b₁ b₂ : B) : Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ :=
  ManyBody.place (X := fun _ => Fin 1 → F2) (pairBlocks b₁ b₂)
    (blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ (Fin 1 → F2))

/-- **The noisy transversal `CNOT` gadget** from the block `b₁` to the block `b₂`: the `CNOT` on
the `i`-th qubits of the two blocks followed by the operator `Fo i` on these two qubits, for every
`i` (a Kraus operator of the gadget with arbitrary CP faults on the pairs where `Fo i ≠ 1`). -/
noncomputable def cxGad (b₁ b₂ : B)
    (Fo : Fin 7 → Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2) ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ) :
    Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ :=
  ManyBody.place (X := fun _ => Fin 7 → F2) (pairBlocks b₁ b₂) (QCode.transversalOp
    (X := fun _ : Fin 7 => F2) fun i =>
      Fo i * blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2)

variable {F z}

/-- **GPP and GCP of the transversal `CNOT` gadget of the Steane code between two blocks**
(Gottesman, eqs. (10.12), (10.14), Proposition 11.1 with Theorem 10.1, in decoded coordinates of
all blocks, `t = 1`): with arbitrary operators after the `CNOT`s of the pairs of `Φ`, `#Φ ≤ s`,
the gadget satisfies the multi-block properties on `{b₁, b₂}` for the logical `CNOT`. -/
theorem steaneCX_isGaMB (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) {b₁ b₂ : B} (hb : b₁ ≠ b₂) {Φ : Finset (Fin 7)} {s : ℕ}
    (hΦ : Φ.card ≤ s)
    {Fo : Fin 7 → Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2) ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ}
    (hF : ∀ i ∉ Φ, Fo i = 1) :
    (blockCode F z).IsGaMB 1 (pairBlocks b₁ b₂) (cxL b₁ b₂) (cxGad b₁ b₂ Fo) s := by
  have hj : (⟨b₁, mem_pairBlocks_left b₁ b₂⟩ : {c // c ∈ pairBlocks b₁ b₂}) ≠
      ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ := fun h => hb (congrArg Subtype.val h)
  exact IsGaMB.place (transversal_isGaMB hMin distGE_code
    (fun _ => blkCX_unitary PauliFrame.f2_add_self hj) (blkCX_mul_encoder F hZ hX z hj) hΦ hF)

/-- **The noisy transversal wait gadget on the blocks `S`** (operators `Fo i` on the `i`-th qubits
of the blocks of `S` on the fault path `Φ`) satisfies the multi-block properties for the logical
identity. -/
theorem steaneWait_isGaMB (hMin : F.IsMinWeight) (S : Finset B) {Φ : Finset (Fin 7)} {s : ℕ}
    (hΦ : Φ.card ≤ s) {Fo : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ}
    (hF : ∀ i ∉ Φ, Fo i = 1) :
    (blockCode F z).IsGaMB 1 S 1 (ManyBody.place (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) Fo)) s := by
  have h := IsGaMB.place (S := S) (transversal_isGaMB (z := z) (t := 1) (V := fun _ => 1)
    (Fo := Fo) hMin distGE_code (fun _ => by rw [conjTranspose_one, Matrix.one_mul])
    (U := 1) (by rw [QCode.transversalOp_one, Matrix.one_mul, Matrix.mul_one]) hΦ hF)
  simp only [Matrix.mul_one, ManyBody.place_one] at h
  exact h

/-- **The Steane EC gadget on one block** (Theorem 12.5, `t = 1`, arbitrary CP faults) satisfies
the decoded ECRP and ECCP. -/
theorem steaneEC_isECb (hMin : F.IsMinWeight) (mA mB : Fin 7 → F2)
    {Φ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))} {A : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type}
    {Kr : ∀ l, A l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    (hKr : (steaneEC mA mB).IsKrausFault Φ Kr) (a : ∀ l, A l) :
    (blockCode F z).IsECb 1 ((steaneEC mA mB).krausOp Kr a) Φ.card :=
  isECb_of_isFTECH (steaneEC_isFTECH F z hMin mA mB hKr a)

/-- **The `T` gadget by magic-state injection on the block `b`** (`t = 1`, arbitrary CP faults)
satisfies the multi-block properties on `{b}` for the logical `T` of `b`. -/
theorem steaneT_isGaMB (hZ : F.zbar 0 = logicalZ) (hMin : F.IsMinWeight) (b : B)
    (m : Fin 7 → F2) {Ψ : Finset (TLoc (Fin 7) (Fin 7))} {N : TLoc (Fin 7) (Fin 7) → Matrix _ _ ℂ}
    (hN : (steaneT m).IsFaultFamily Ψ N) :
    (blockCode F z).IsGaMB 1 {b} (place1 b (Clifford.tGate (0 : Fin 1)))
      (place1 b ((steaneT m).eval N)) Ψ.card :=
  (isGab_of_isGa (steaneT_isGa F hZ z hMin m hN)).isGaMB_place1 b

/-- **The transversal Hadamard gadget on the block `b`** (`t = 1`, arbitrary CP faults) satisfies
the multi-block properties on `{b}` for the logical Hadamard of `b`. -/
theorem steaneH_isGaMB (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) (b : B) {Ψ : Finset (Fin 7)}
    {N : Fin 7 → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (hN : hCircuit.IsFaultFamily Ψ N) :
    (blockCode F z).IsGaMB 1 {b} (place1 b (Clifford.hadamard (0 : Fin 1)))
      (place1 b (hCircuit.eval N)) Ψ.card :=
  (isGab_of_isGa (steaneH_isGa F hZ hX z hMin hN)).isGaMB_place1 b

end SteaneGadgets

/-! ### Theorem 14.1 for the `CNOT` exRec of the Steane code -/

section CXExRec

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit HilbertStrip.CodeSim
  BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {κ : Type} [Fintype κ] [DecidableEq κ]
  {F : Steane713.code.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}

/-- Operators on two different blocks form a product operator. -/
theorem place1_mul_place1 {Y : Type} [Fintype Y] [DecidableEq Y] {b₁ b₂ : B} (hb : b₁ ≠ b₂)
    (N₁ N₂ : Matrix Y Y ℂ) :
    place1 b₁ N₁ * place1 b₂ N₂ =
      piKronecker fun c => if c = b₁ then N₁ else if c = b₂ then N₂ else 1 := by
  rw [show place1 b₂ N₂ = piKronecker (Function.update (fun _ => (1 : Matrix Y Y ℂ)) b₂ N₂) from
      rfl,
    place1_mul_piKron]
  congr 1
  funext c
  by_cases h1 : c = b₁
  · subst h1
    simp [hb]
  · by_cases h2 : c = b₂
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- **Theorem 14.1 for the `CNOT` exRec of the Steane code** (Gottesman, Theorem 14.1 and
Definition 14.5 for a two-block exRec, Figure 14.1, `t = 1`, in Hilbert space under arbitrary CP
faults). The exRec of a transversal `CNOT` from the block `b₁` to the block `b₂` consists of
leading Steane EC gadgets on both blocks (Kraus operators `N₁`, `N₂` with the fault paths `Φ₁`,
`Φ₂`), the transversal `CNOT` with arbitrary operators after the `CNOT`s of the pairs of `Ψ`, and
trailing Steane EC gadgets on both blocks (`N₃`, `N₄`, fault paths `Φ₃`, `Φ₄`); all other blocks
are idle. If the exRec is good, `#Φ₁ + #Φ₂ + #Ψ + #Φ₃ + #Φ₄ ≤ 1`, the rectangle is correct after
the leading EC gadgets: in decoded coordinates of all blocks it acts on their output as the
logical `CNOT` times an operator on the syndrome register. -/
theorem steaneCXExRec_correct (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) {b₁ b₂ : B} (hb : b₁ ≠ b₂) (mA mB : Fin 4 → Fin 7 → F2)
    {Φ : Fin 4 → Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))}
    {A : Fin 4 → SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type}
    {Kr : ∀ i l, A i l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ}
    (hKr : ∀ i, (steaneEC (mA i) (mB i)).IsKrausFault (Φ i) (Kr i)) (a : ∀ i l, A i l)
    {Ψ : Finset (Fin 7)}
    {Fo : Fin 7 → Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2) ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ}
    (hF : ∀ i ∉ Ψ, Fo i = 1)
    (hgood : (Φ 0).card + (Φ 1).card + Ψ.card + (Φ 2).card + (Φ 3).card ≤ 1) :
    ∃ Asyn : Matrix (B → κ → F2) (B → κ → F2) ℂ,
      (blockCode F z).gDec B *
          ((place1 b₁ ((steaneEC (mA 2) (mB 2)).krausOp (Kr 2) (a 2)) *
            place1 b₂ ((steaneEC (mA 3) (mB 3)).krausOp (Kr 3) (a 3))) * cxGad b₁ b₂ Fo *
          (place1 b₁ ((steaneEC (mA 0) (mB 0)).krausOp (Kr 0) (a 0)) *
            place1 b₂ ((steaneEC (mA 1) (mB 1)).krausOp (Kr 1) (a 1)))) *
          ((blockCode F z).gDec B)ᴴ =
        (cxL b₁ b₂ ⊗ₖ Asyn) * ((blockCode F z).gDec B *
          (place1 b₁ ((steaneEC (mA 0) (mB 0)).krausOp (Kr 0) (a 0)) *
            place1 b₂ ((steaneEC (mA 1) (mB 1)).krausOp (Kr 1) (a 1))) *
          ((blockCode F z).gDec B)ᴴ) := by
  set N : Fin 4 → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ := fun i =>
    (steaneEC (mA i) (mB i)).krausOp (Kr i) (a i) with hN
  have hEC : ∀ i, (blockCode F z).IsECb 1 (N i) (Φ i).card := fun i =>
    steaneEC_isECb hMin (mA i) (mB i) (hKr i) (a i)
  have hb₁ : b₁ ∈ pairBlocks b₁ b₂ := mem_pairBlocks_left b₁ b₂
  have hb₂ : b₂ ∈ pairBlocks b₁ b₂ := mem_pairBlocks_right b₁ b₂
  have hlayer : ∀ i₁ i₂ : Fin 4, ∀ c, (c ∈ pairBlocks b₁ b₂ → (blockCode F z).IsECb 1
      ((fun c => if c = b₁ then N i₁ else if c = b₂ then N i₂ else 1) c)
      ((fun c => if c = b₁ then (Φ i₁).card else if c = b₂ then (Φ i₂).card else 0) c)) ∧
      (c ∉ pairBlocks b₁ b₂ →
        (fun c => if c = b₁ then N i₁ else if c = b₂ then N i₂ else 1) c = 1) := by
    intro i₁ i₂ c
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases Finset.mem_insert.1 hc with h | h
      · subst h
        simpa using hEC i₁
      · rw [Finset.mem_singleton] at h
        subst h
        simpa [Ne.symm hb] using hEC i₂
    · have h1 : c ≠ b₁ := fun h => hc (h ▸ hb₁)
      have h2 : c ≠ b₂ := fun h => hc (h ▸ hb₂)
      simp [h1, h2]
  have hsum : ∀ i₁ i₂ : Fin 4, ∑ c ∈ pairBlocks b₁ b₂,
      (fun c => if c = b₁ then (Φ i₁).card else if c = b₂ then (Φ i₂).card else 0) c =
        (Φ i₁).card + (Φ i₂).card := by
    intro i₁ i₂
    rw [Finset.sum_pair hb]
    simp [Ne.symm hb]
  have hG := steaneCX_isGaMB (z := z) hZ hX hMin hb (le_refl Ψ.card) hF
  obtain ⟨Asyn, hA⟩ := (blockCode F z).exRec_correct hG _ _ _ _ (hlayer 0 1) (hlayer 2 3)
    (by rw [hsum, hsum]; omega)
  refine ⟨Asyn, ?_⟩
  rw [place1_mul_place1 hb, place1_mul_place1 hb]
  exact hA

end CXExRec

/-! ### The multi-block Steane simulation: Theorem 14.6 for Clifford+`T` circuits -/

section SteaneSim

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit HilbertStrip
  HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Fin 1 → F2) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  (Λ : Layout n B Lk) {κ : Type} [Fintype κ] [DecidableEq κ]
  (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)

/-- **The multi-block Steane simulation `FT(C)`**, `t = 1`: every qubit of `C` is a block of the
Steane code, decoded by `(F.embed z)†`; EC gadgets of 49 locations (the Steane EC circuit) and
gadgets of 28 locations; admissible maps are those whose Kraus operators satisfy the decoded
gadget properties (`BlockCode.mbSim`). -/
noncomputable abbrev steaneMB :
    MBSim C Λ (fun _ : B => Fin 7 → F2) (B → κ → F2) SteaneLe SteaneLg :=
  (blockCode F z).mbSim C Λ 1 SteaneLe SteaneLg

/-- **Theorem 14.1 for the multi-block Steane simulation**: every good exRec (at most one fault)
is correct, for every circuit whose preparation acts on all blocks. -/
theorem steaneMB_correct (hfed : Λ.Fed) :
    (steaneMB C Λ F z).Correct
      (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1) :=
  (blockCode F z).mbSim_correct C Λ hfed

/-- The bound on the number of locations of an exRec of the multi-block Steane simulation: at
most two EC gadgets per block and one gadget. -/
abbrev steaneMBA (B : Type) [Fintype B] : ℕ :=
  2 * Fintype.card B * Fintype.card SteaneLe + Fintype.card SteaneLg

/-! #### The concrete noisy gadgets are admissible -/

variable {C Λ F z}

omit [Fintype Lk] [DecidableEq Lk] in
/-- **The noisy Steane EC circuits are admissible EC gadgets**: a trace-preserving map on the
blocks whose Kraus operators are multiples of Kraus operators of the Steane EC circuit (any
records) on the block of the link, with arbitrary CP maps at the locations of `Φ`. -/
theorem steaneMB_ec_admissible (hMin : F.IsMinWeight) (k : Lk) {Φ : Finset SteaneLe}
    {K : KFam (B → Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (mA mB : Fin 7 → F2) (A : SteaneLe → Type)
      (Kr : ∀ l, A l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ) (b : ∀ l, A l)
      (c : ℂ), (steaneEC mA mB).IsKrausFault Φ Kr ∧
        K.op a = c • place1 (Λ.lblk k) ((steaneEC mA mB).krausOp Kr b)) :
    (steaneMB C Λ F z).admEC k Φ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨mA, mB, A, Kr, b, c, hKr, heq⟩ := hK a
  exact ⟨c • (steaneEC mA mB).krausOp Kr b, by rw [heq, place1_smul],
    (steaneEC_isECb hMin mA mB hKr b).smul c⟩

omit [Fintype Lk] [DecidableEq Lk] in
/-- **The noisy `T` gadgets are admissible gadgets of the `T` locations** (location `j` with the
gate `T` on the block `b` and blocks `{b}`). -/
theorem steaneMB_T_admissible (hZ : F.zbar 0 = logicalZ) (hMin : F.IsMinWeight)
    {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hj : C.gate j = place1 b (Clifford.tGate (0 : Fin 1))) {Ψ : Finset SteaneLg}
    {K : KFam (B → Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (m : Fin 7 → F2) (A : SteaneLg → Type)
      (Kr : ∀ l, A l → Matrix (Fin 2 × Fin 7 → F2) (Fin 2 × Fin 7 → F2) ℂ) (bb : ∀ l, A l)
      (c : ℂ), (steaneT m).IsKrausFault Ψ Kr ∧ K.op a = c • place1 b ((steaneT m).krausOp Kr bb)) :
    (steaneMB C Λ F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨m, A, Kr, bb, c, hKr, heq⟩ := hK a
  change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (K.op a) Ψ.card
  rw [heq, hblk, hj]
  exact (steaneT_isGaMB hZ hMin b m (hKr bb)).smul c

omit [Fintype Lk] [DecidableEq Lk] in
/-- **The noisy transversal Hadamard gadgets are admissible gadgets of the Hadamard locations**,
with at most as many faulty qubits as faulty locations of the gadget. -/
theorem steaneMB_H_admissible (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hj : C.gate j = place1 b (Clifford.hadamard (0 : Fin 1))) {Ψ : Finset SteaneLg}
    {K : KFam (B → Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (Ψ' : Finset (Fin 7)) (A : Fin 7 → Type)
      (Kr : ∀ l, A l → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (bb : ∀ l, A l) (c : ℂ),
      Ψ'.card ≤ Ψ.card ∧ hCircuit.IsKrausFault Ψ' Kr ∧
        K.op a = c • place1 b (hCircuit.krausOp Kr bb)) :
    (steaneMB C Λ F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨Ψ', A, Kr, bb, c, hcard, hKr, heq⟩ := hK a
  change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (K.op a) Ψ.card
  rw [heq, hblk, hj]
  exact ((steaneH_isGaMB hZ hX hMin b (hKr bb)).smul c).mono hcard

omit [Fintype Lk] [DecidableEq Lk] in
/-- **The noisy transversal `CNOT` gadgets are admissible gadgets of the `CNOT` locations**
(location `j` with the logical `CNOT` from `b₁` to `b₂` and blocks `{b₁, b₂}`): Kraus operators
that are multiples of the transversal `CNOT` with arbitrary operators on the faulty pairs `Ψ'`,
with at most as many faulty pairs as faulty locations of the gadget. -/
theorem steaneMB_CX_admissible (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) {j : Fin (n + 2)} {b₁ b₂ : B} (hb : b₁ ≠ b₂)
    (hblk : Λ.blk j = pairBlocks b₁ b₂) (hj : C.gate j = cxL b₁ b₂) {Ψ : Finset SteaneLg}
    {K : KFam (B → Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (Ψ' : Finset (Fin 7))
      (Fo : Fin 7 → Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2) ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ)
      (c : ℂ), Ψ'.card ≤ Ψ.card ∧ (∀ i ∉ Ψ', Fo i = 1) ∧ K.op a = c • cxGad b₁ b₂ Fo) :
    (steaneMB C Λ F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨Ψ', Fo, c, hcard, hF, heq⟩ := hK a
  change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (K.op a) Ψ.card
  rw [heq, hblk, hj]
  exact (steaneCX_isGaMB hZ hX hMin hb hcard hF).smul c

omit [Fintype Lk] [DecidableEq Lk] in
/-- **The noisy transversal wait gadgets are admissible gadgets of the wait locations** (in
particular the preparation and the measurement, whose gate is the identity on all blocks). -/
theorem steaneMB_wait_admissible (hMin : F.IsMinWeight) {j : Fin (n + 2)} (hj : C.gate j = 1)
    {Ψ : Finset SteaneLg} {K : KFam (B → Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (Ψ' : Finset (Fin 7))
      (Fo : Fin 7 → Matrix ({c // c ∈ Λ.blk j} → F2) ({c // c ∈ Λ.blk j} → F2) ℂ) (c : ℂ),
      Ψ'.card ≤ Ψ.card ∧ (∀ i ∉ Ψ', Fo i = 1) ∧
        K.op a = c • ManyBody.place (X := fun _ => Fin 7 → F2) (Λ.blk j)
          (QCode.transversalOp (X := fun _ : Fin 7 => F2) Fo)) :
    (steaneMB C Λ F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨Ψ', Fo, c, hcard, hF, heq⟩ := hK a
  change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (K.op a) Ψ.card
  rw [heq, hj]
  exact (steaneWait_isGaMB hMin (Λ.blk j) hcard hF).smul c

/-! #### Realizations exist for universal circuits -/

variable (C Λ) in
/-- **The location `j` of `C` is a Clifford+`T` location** with the matching blocks: the identity
(preparation, measurement, wait), a Hadamard or a `T` on one block, or a `CNOT` between two
blocks. These gates are universal for the logical qubits (`H`, `T` and `CNOT`). -/
def IsCliffordTLoc (j : Fin (n + 2)) : Prop :=
  C.gate j = 1 ∨
    (∃ b, Λ.blk j = {b} ∧ (C.gate j = place1 b (Clifford.hadamard (0 : Fin 1)) ∨
      C.gate j = place1 b (Clifford.tGate (0 : Fin 1)))) ∨
    ∃ b₁ b₂, b₁ ≠ b₂ ∧ Λ.blk j = pairBlocks b₁ b₂ ∧ C.gate j = cxL b₁ b₂

omit [Fintype Lk] in
/-- **Realizations of the noisy multi-block Steane `FT(C)` exist** for every circuit made of
Clifford+`T` locations and every fault path: the ideal-syndrome EC gadgets on the blocks and the
fault-free wait, Hadamard, `T` and `CNOT` gadgets are admissible (with any set of faulty
locations). -/
theorem steaneMB_nonempty (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) (hC : ∀ j, IsCliffordTLoc C Λ j)
    (Φ : Finset (Site n Lk SteaneLe SteaneLg)) :
    Nonempty ((steaneMB C Λ F z).Realization Φ) := by
  classical
  have hgad : ∀ j, ∃ K : KFam (B → Fin 7 → F2),
      (steaneMB C Λ F z).admGad j (gadFaults Φ j) K := by
    intro j
    rcases hC j with h1 | ⟨b, hb, hH | hT⟩ | ⟨b₁, b₂, hne, hb, hcx⟩
    · refine ⟨KFam.one, KFam.isTP_one, fun a => ?_⟩
      change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) 1 _
      rw [h1]
      exact isGaMB_one _ _
    · refine ⟨placeFam1 b hFam, placeFam1_isTP b hFam_isTP, fun a => ?_⟩
      change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (place1 b hadMat) _
      have h := steaneH_isGaMB (z := z) hZ hX hMin b (isFaultFamily_empty_one hCircuit)
      have heval : hCircuit.eval (fun _ => 1) = hadMat := by
        change PauliFrame.prodML (Fin 7) (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (fun _ => 1) * hadMat
          = _
        rw [prodML_one, Matrix.one_mul]
      rw [heval, Finset.card_empty] at h
      rw [hb, hH]
      exact h.mono (Nat.zero_le _)
    · refine ⟨placeFam1 b tFam, placeFam1_isTP b tFam_isTP, fun a => ?_⟩
      change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j)
        (place1 b ((1 / 4 : ℂ) • (steaneT a).eval fun _ => 1)) _
      have h := steaneT_isGaMB (z := z) hZ hMin b a (isFaultFamily_empty_one (steaneT a))
      rw [Finset.card_empty] at h
      rw [hb, hT, place1_smul]
      exact (h.smul _).mono (Nat.zero_le _)
    · have hcxTP : (placeFamOn (pairBlocks b₁ b₂) ⟨Unit, fun _ => QCode.transversalOp
          (X := fun _ : Fin 7 => F2) fun i => (1 : Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2)
            ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ) * blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩
              ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2⟩).IsTP := by
        refine placeFamOn_isTP _ ?_
        have hj : (⟨b₁, mem_pairBlocks_left b₁ b₂⟩ : {c // c ∈ pairBlocks b₁ b₂}) ≠
            ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ := fun h => hne (congrArg Subtype.val h)
        change ∑ _a : Unit, _ = _
        simp only [Matrix.one_mul, transversalOp_blkCX, Finset.univ_unique, Finset.sum_singleton]
        exact blkCX_unitary PauliFrame.f2_add_self hj
      refine ⟨_, hcxTP, fun a => ?_⟩
      change (blockCode F z).IsGaMB 1 (Λ.blk j) (C.gate j) (cxGad b₁ b₂ fun _ => 1) _
      rw [hb, hcx]
      exact steaneCX_isGaMB hZ hX hMin hne (Φ := ∅) (Nat.zero_le _) fun _ _ => rfl
  choose gad hgad using hgad
  exact ⟨{ ec := fun k => placeFam1 (Λ.lblk k) (idealECFam F z)
           gad := gad
           ec_adm := fun k => ⟨placeFam1_isTP _ (idealECFam_isTP F z), fun a =>
             ⟨_, rfl, isECb_of_isFTECH (idealECFam_isFTECH F z hMin distGE_code _ a)⟩⟩
           gad_adm := hgad }⟩

variable (C Λ F z)

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 14.6 for multi-qubit circuits encoded in the Steane code** (Gottesman, Theorem 14.6
and eq. (14.49), `t = 1`, one level, Hilbert space, arbitrary CP faults at the faulty locations):
adversarial local stochastic noise of rate at most `q` on the multi-block Steane `FT(C)` is
simulated, with the same outcome distribution, by adversarial local stochastic noise of rate at
most `A.choose 2 * q ^ 2` on `C`, with `A = 98 |B| + 28`. -/
theorem steaneMB_levelReduces (hfed : Λ.Fed) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((steaneMB C Λ F z).ftNoisy _ (steaneMB_correct C Λ F z hfed)
      MBSim.not_countBad_empty) (C.noisy (B → κ → F2)) q
      ((steaneMBA B).choose (1 + 1) * q ^ (1 + 1)) :=
  (blockCode F z).mbSim_levelReduces hfed (fun j => Λ.card_exRec_le j _) I hq

/-- **One level of the threshold theorem for multi-qubit circuits encoded in the Steane code**
(Gottesman, Theorem 10.4 and eq. (14.59), one level). -/
theorem steaneMB_statDist_le (hfed : Λ.Fed) {I : Type*} [Fintype I]
    (ν : AdvNoise ((steaneMB C Λ F z).ftNoisy _ (steaneMB_correct C Λ F z hfed)
      MBSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * ((steaneMBA B).choose (1 + 1) * q ^ (1 + 1)) :=
  (blockCode F z).mbSim_statDist_le hfed (fun j => Λ.card_exRec_le j _) ν hq hν

end SteaneSim

/-! ### All hypotheses discharged: universal multi-qubit circuits -/

section Universal

open HilbertStrip HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B]

theorem place1_isometry {U : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ) (b : B) :
    (place1 b U)ᴴ * place1 b U = 1 := by
  rw [place1_conjTranspose, place1_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.1 hU, place1_one]

theorem cxL_isometry {b₁ b₂ : B} (hb : b₁ ≠ b₂) : (cxL b₁ b₂)ᴴ * cxL b₁ b₂ = 1 := by
  have hj : (⟨b₁, mem_pairBlocks_left b₁ b₂⟩ : {c // c ∈ pairBlocks b₁ b₂}) ≠
      ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ := fun h => hb (congrArg Subtype.val h)
  rw [cxL, ← ManyBody.place_conjTranspose, ← ManyBody.place_mul,
    blkCX_unitary PauliFrame.f2_add_self hj, ManyBody.place_one]

variable {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Lemma 14.5, Theorem 14.2 and Theorem 14.6 with all hypotheses discharged for universal
multi-qubit circuits encoded in the Steane code** (Gottesman, Theorems 14.1, 14.2, 14.6,
Lemma 14.5, `t = 1`, one level). Let `C` be a circuit on the logical qubits `B` whose locations
are Clifford+`T` locations (`H`, `T` on one block, `CNOT` between two blocks, identities), laid out
by the blocks of its locations with the preparation and the measurement acting on all blocks.
Then there are a frame and an encoded zero state of the Steane code for which the good exRecs of
the multi-block Steane `FT(C)` are correct (Theorem 14.1), realizations of the noisy `FT(C)` exist
for every fault path, and adversarial local stochastic noise of rate at most `q` on `FT(C)` is
simulated by noise of rate at most `A.choose 2 * q ^ 2` on `C`, `A = 98 |B| + 28`. -/
theorem steaneMB_universal (C : StripCircuit n (B → Fin 1 → F2) Out)
    (blk : Fin (n + 2) → Finset B) (hfirst : ∀ b, b ∈ blk 0)
    (hlast : ∀ b, b ∈ blk (Fin.last (n + 1)))
    (hC : ∀ j, IsCliffordTLoc C (Layout.ofBlocks blk hlast) j) :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMB C (Layout.ofBlocks blk hlast) F z).Correct
        (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1)),
      (∀ Φ, Nonempty ((steaneMB C (Layout.ofBlocks blk hlast) F z).Realization Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMB C (Layout.ofBlocks blk hlast) F z).ftNoisy _ hP
          MBSim.not_countBad_empty) (C.noisy (B → Fin Steane713.code.rank → F2)) q
          ((steaneMBA B).choose (1 + 1) * q ^ (1 + 1)) := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  have hfed := Layout.ofBlocks_fed blk hlast hfirst
  exact ⟨F, z, steaneMB_correct C _ F z hfed, fun Φ => steaneMB_nonempty hZ hX hMin hC Φ,
    fun I _ q hq => steaneMB_levelReduces C _ F z hfed I hq⟩

end Universal

/-! ### Example: `H`, `T` and `CNOT` on two encoded qubits -/

namespace Example

open HilbertStrip BlockCode

/-- The two-qubit circuit `|00⟩ → H on 0 → T on 0 → CNOT 0 → 1 → measurement`, the qubits
encoded in two blocks of the Steane code (locations `0, …, 4`). -/
noncomputable def htCnot : StripCircuit 3 (Fin 2 → Fin 1 → F2) (Fin 2 → Fin 1 → F2) where
  gate j := if j.val = 1 then place1 0 (Clifford.hadamard (0 : Fin 1))
    else if j.val = 2 then place1 0 (Clifford.tGate (0 : Fin 1))
    else if j.val = 3 then cxL 0 1 else 1
  gate_isometry j := by
    split_ifs
    · exact place1_isometry (Clifford.hadamard_mem_unitaryGroup 0) 0
    · exact place1_isometry (Clifford.tGate_mem_unitaryGroup 0) 0
    · exact cxL_isometry (by decide)
    · rw [conjTranspose_one, Matrix.one_mul]
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read x := x

/-- The blocks of the locations of `htCnot`. -/
def htCnotBlk : Fin 5 → Finset (Fin 2) :=
  fun j => if j.val = 1 ∨ j.val = 2 then {0} else if j.val = 3 then pairBlocks 0 1 else univ

theorem htCnotBlk_last (b : Fin 2) : b ∈ htCnotBlk (Fin.last (3 + 1)) := by
  simp [htCnotBlk, Fin.last]

theorem htCnot_isCliffordTLoc (j : Fin 5) :
    IsCliffordTLoc htCnot (Layout.ofBlocks htCnotBlk htCnotBlk_last) j := by
  change htCnot.gate j = 1 ∨ (∃ b, htCnotBlk j = {b} ∧ _) ∨ ∃ b₁ b₂, b₁ ≠ b₂ ∧ htCnotBlk j = _ ∧ _
  fin_cases j
  · exact Or.inl (by simp [htCnot])
  · exact Or.inr (Or.inl ⟨0, by simp [htCnotBlk], Or.inl (by simp [htCnot])⟩)
  · exact Or.inr (Or.inl ⟨0, by simp [htCnotBlk], Or.inr (by simp [htCnot])⟩)
  · exact Or.inr (Or.inr ⟨0, 1, by decide, by simp [htCnotBlk], by simp [htCnot]⟩)
  · exact Or.inl (by simp [htCnot])

/-- **Theorem 14.6 for `H`, `T` and `CNOT` on two qubits encoded in the Steane code, with every
hypothesis discharged** (non-vacuity of `steaneMB_universal`). -/
theorem htCnot_levelReduces :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMB htCnot (Layout.ofBlocks htCnotBlk htCnotBlk_last) F z).Correct
        (DagExRec.Wiring.countBad (Le := HilbertStrip.CodeSim.SteaneLe)
          (Lg := fun _ => HilbertStrip.CodeSim.SteaneLg) 1)),
      (∀ Φ, Nonempty ((steaneMB htCnot (Layout.ofBlocks htCnotBlk htCnotBlk_last) F z).Realization
        Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMB htCnot (Layout.ofBlocks htCnotBlk htCnotBlk_last) F z).ftNoisy _
          hP MBSim.not_countBad_empty) (htCnot.noisy (Fin 2 → Fin Steane713.code.rank → F2)) q
          ((steaneMBA (Fin 2)).choose (1 + 1) * q ^ (1 + 1)) :=
  steaneMB_universal htCnot htCnotBlk (fun b => by simp [htCnotBlk]) htCnotBlk_last
    htCnot_isCliffordTLoc

end Example

end Stab

end HilbertMB
