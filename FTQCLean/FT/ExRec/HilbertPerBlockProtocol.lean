/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertPerBlockCode
import FTQCLean.FT.ExRec.HilbertProtocolSim

/-!
# Per-block preparation for the Steane code and for protocols: constant `A`, and `FT(C)` as a
circuit

This file instantiates the per-block simulation `HilbertMB.BlockCode.mbSimP` of
`FTQCLean.FT.ExRec.HilbertPerBlockCode`:

* for the **Steane code** (`t = 1`), where it replaces the bound `A = 98 |B| + 28` of
  `HilbertMB.Stab.steaneMB_levelReduces` by the constant `A = 224` for every universal
  Clifford+`T` circuit whose locations act on at most two blocks;
* for a **fault-tolerant protocol of Definition 10.5 over an arbitrary code** with a unitary
  \*-decoder (`QCode.FTProtocol`, `HilbertMB.BlockCode.IsStarDecoderOf`), where the preparation
  gadget of the protocol becomes an admissible gadget of the location at which a block is prepared
  (`protocol_prep_admissibleP`), and `FT(C)` is assembled as an explicit realization from the
  gadgets of the protocol (`FTSpec.ftSim`), with its overheads.

## Main statements

* `HilbertMB.Stab.steaneMBP_universal` (**Lemma 14.5, Theorems 14.1, 14.2 and 14.6 with all
  hypotheses discharged, per-block preparation and measurement, `A = 224`**): for every circuit of
  `H`, `T`, `CNOT` and identity locations on Steane-encoded qubits, each location acting on at most
  two blocks, blocks prepared before their first use and measured after their last
  (`HilbertMB.Layout.ofUses`), noise of rate `q` on `FT(C)` is simulated by noise of rate
  `C(224, 2) q²` on `C`, independently of the number of qubits. Example:
  `HilbertMB.Stab.Example.htCnot_levelReducesP`.
* `HilbertMB.BlockCode.IsStarDecoderOf.isGabP_prep` (**Definitions 10.13 and 10.14 in decoded
  coordinates**): a branch `|ψ⟩⟨y|` of a preparation gadget satisfying the PPP and PCP for the
  logical state `α v` has the one-block properties of the identity on the inputs in the logical
  state `v`, whatever was on the block before (a reset followed by the preparation).
* `HilbertMB.BlockCode.protocol_prep_admissibleP`, `protocol_ec_admissibleP`,
  `protocol_storage_admissibleP`, `protocol_gate₁_admissibleP`, `protocol_gate_admissibleP`
  (**Definition 10.6 with per-block preparation**): every gadget of the protocol, placed on the
  blocks of its location, is admissible in `mbSimP`.
* `HilbertMB.BlockCode.FTSpec`, `FTSpec.ftSim` (**`FT(C)` as a circuit**): from a circuit `C`
  whose every location runs a gadget of the protocol (`GadKind`: preparation, storage,
  single-block gate, multi-block gate, or nothing) with a noisy realization of it (`NoisyGadget`,
  `NoisyPrep`), the realization of the noisy `FT(C)` for every fault path;
  `FTSpec.ftSim_out_eq_ideal` (Theorem 14.2), `FTSpec.ftSim_simReal_out` (Lemma 14.5),
  `FTSpec.ftSim_levelReduces` (Theorem 14.6, `A = 2 m |Le| + |Lg|`). Overheads:
  `HilbertMB.BlockCode.card_site` (`|Lk| |Le| + (n + 2) |Lg|` physical locations),
  `HilbertMB.BlockCode.card_site_ofUses_le` (at most `(n + 2) (m |Le| + |Lg|)` with per-block
  links), `HilbertMB.Layout.card_exRec_le_of_card_blk` (exRec size `2 m |Le| + |Lg|`).
* `HilbertMB.BlockCode.FTSpec.idealMemory` (non-vacuity of `FTSpec`): the ideal protocol of any
  code with an ideal decoder on a circuit of identity locations, every block prepared at its first
  location and stored at its later ones (`idealPrepNoisy`, `idealStorageNoisy`, `idealECNoisy`).

## Restrictions

* The measurement gadget of the protocol is not a gadget of `mbSimP`: the final readout is the
  readout of the decoded logical register, after the last location of each block. Its logical
  action is a projective measurement, not a unitary, and the circuit model
  (`HilbertStrip.StripCircuit`) has unitary locations only.
* The noisy channels of the gadgets (`FTSpec`) are data: `QCode.FTProtocol` records Kraus branches
  of its gadgets without their trace-preserving completions. The trace preservation of the noisy
  Steane EC circuit family (the hypothesis `hTP` of `HilbertMB.Stab.steaneMB_ec_admissible`) is
  not discharged.
* As before, a unitary \*-decoder is required (`IsStarDecoderOf`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 10.10–10.18, Theorem 14.1, Lemma 14.5, Theorems 14.2 and
14.6, eq. (14.49).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

/-! ### The Steane code with per-block preparation and measurement -/

namespace Stab

section SteanePB

open Steane713 Hamming743 HilbertStrip HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Fin 1 → F2) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  (Λ : Layout n B Lk) {κ : Type} [Fintype κ] [DecidableEq κ]
  (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)

/-- **The multi-block Steane simulation `FT(C)` with per-block preparation**, `t = 1`: as
`steaneMB`, the blocks prepared lazily (no assumption on their input state, `pin = 1`). -/
noncomputable abbrev steaneMBP :
    MBSim C Λ (fun _ : B => Fin 7 → F2) (B → κ → F2) SteaneLe SteaneLg :=
  (blockCode F z).mbSimP C Λ 1 (fun _ => 1) SteaneLe SteaneLg

/-- **Theorem 14.1 for the multi-block Steane simulation with per-block preparation**: every good
exRec (at most one fault) is correct, for every layout in which each block of a location is fed
by a link or fresh. -/
theorem steaneMBP_correct (hff : Λ.FedOrFresh) :
    (steaneMBP C Λ F z).CorrectF
      (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1) :=
  (blockCode F z).mbSimP_correct' hff (isPrepSpec_one C)

/-- The constant bound on the exRecs of the Steane simulation with per-block preparation, for
locations acting on at most two blocks: two EC gadgets per block and one gadget. -/
abbrev steanePBA : ℕ :=
  2 * 2 * Fintype.card SteaneLe + Fintype.card SteaneLg

theorem steanePBA_eq : steanePBA = 224 := by
  simp only [steanePBA, SteaneLe, SteaneLg]
  rfl

variable {C Λ F z}

omit [Fintype Lk] in
/-- **Realizations of the noisy multi-block Steane `FT(C)` with per-block preparation exist** for
every circuit of Clifford+`T` locations and every fault path. -/
theorem steaneMBP_nonempty (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) (hC : ∀ j, IsCliffordTLoc C Λ j)
    (Φ : Finset (Site n Lk SteaneLe SteaneLg)) :
    Nonempty ((steaneMBP C Λ F z).Realization Φ) :=
  let ⟨r⟩ := steaneMB_nonempty hZ hX hMin hC Φ
  ⟨BlockCode.Realization.toP (blockCode F z) r⟩

variable [Fintype Out] [DecidableEq Out]

/-- **Lemma 14.5, Theorems 14.1, 14.2 and 14.6 with all hypotheses discharged, per-block
preparation and measurement, and a constant exRec size** (Gottesman, Theorems 14.1, 14.2, 14.6,
Lemma 14.5, `t = 1`, one level). Let `C` be a circuit on the logical qubits `B` whose locations are
Clifford+`T` locations (`H`, `T` on one block, `CNOT` between two blocks, identities), each acting
on at most two blocks, laid out with per-block preparation and measurement (`Layout.ofUses`: a
block enters `FT(C)` at its first location and leaves it after its last; the first and the last
location of `C` may act on no block). Then for a frame and an encoded zero state of the Steane
code, the good exRecs of the multi-block Steane `FT(C)` are correct, realizations exist for every
fault path, and adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated by
noise of rate at most `C(224, 2) q²` on `C`, **independently of the number of qubits**. -/
theorem steaneMBP_universal (C : StripCircuit n (B → Fin 1 → F2) Out)
    (blk : Fin (n + 2) → Finset B) (hblk : ∀ j, (blk j).card ≤ 2)
    (hC : ∀ j, IsCliffordTLoc C (Layout.ofUses blk) j) :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMBP C (Layout.ofUses blk) F z).CorrectF
        (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1)),
      (∀ Φ, Nonempty ((steaneMBP C (Layout.ofUses blk) F z).Realization Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMBP C (Layout.ofUses blk) F z).ftNoisyF _ hP
          MBSim.not_countBad_empty) (C.noisy (B → Fin Steane713.code.rank → F2)) q
          ((224 : ℕ).choose 2 * q ^ 2) := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  have hff := Layout.ofUses_fedOrFresh blk
  refine ⟨F, z, steaneMBP_correct C _ F z hff, fun Φ => steaneMBP_nonempty hZ hX hMin hC Φ,
    fun I _ q hq => ?_⟩
  have h := (blockCode F z).mbSimP_levelReduces (C := C) (t := 1) (pin := fun _ => 1)
    (Le := SteaneLe) (Lg := SteaneLg) hff (isPrepSpec_one C) hblk I hq
  rw [← steanePBA_eq]
  exact h

end SteanePB

/-! ### Example: `H`, `T` and `CNOT` on two qubits with per-block preparation -/

namespace Example

open HilbertStrip BlockCode

/-- The blocks of the locations of `htCnot` with per-block preparation and measurement: the first
and the last location act on no block, block `1` is prepared at the `CNOT`. -/
def htCnotBlkP : Fin 5 → Finset (Fin 2) :=
  fun j => if j.val = 1 ∨ j.val = 2 then {0} else if j.val = 3 then pairBlocks 0 1 else ∅

theorem htCnotBlkP_card (j : Fin 5) : (htCnotBlkP j).card ≤ 2 := by
  fin_cases j <;> simp [htCnotBlkP, pairBlocks]

theorem htCnot_isCliffordTLocP (j : Fin 5) :
    IsCliffordTLoc htCnot (Layout.ofUses htCnotBlkP) j := by
  change htCnot.gate j = 1 ∨ (∃ b, htCnotBlkP j = {b} ∧ _) ∨
    ∃ b₁ b₂, b₁ ≠ b₂ ∧ htCnotBlkP j = _ ∧ _
  fin_cases j
  · exact Or.inl (by simp [htCnot])
  · exact Or.inr (Or.inl ⟨0, by simp [htCnotBlkP], Or.inl (by simp [htCnot])⟩)
  · exact Or.inr (Or.inl ⟨0, by simp [htCnotBlkP], Or.inr (by simp [htCnot])⟩)
  · exact Or.inr (Or.inr ⟨0, 1, by decide, by simp [htCnotBlkP], by simp [htCnot]⟩)
  · exact Or.inl (by simp [htCnot])

/-- **Theorem 14.6 for `H`, `T` and `CNOT` on two Steane-encoded qubits with per-block preparation
and measurement and `A = 224`, every hypothesis discharged** (non-vacuity of
`steaneMBP_universal`). -/
theorem htCnot_levelReducesP :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMBP htCnot (Layout.ofUses htCnotBlkP) F z).CorrectF
        (DagExRec.Wiring.countBad (Le := HilbertStrip.CodeSim.SteaneLe)
          (Lg := fun _ => HilbertStrip.CodeSim.SteaneLg) 1)),
      (∀ Φ, Nonempty ((steaneMBP htCnot (Layout.ofUses htCnotBlkP) F z).Realization Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMBP htCnot (Layout.ofUses htCnotBlkP) F z).ftNoisyF _ hP
          MBSim.not_countBad_empty) (htCnot.noisy (Fin 2 → Fin Steane713.code.rank → F2)) q
          ((224 : ℕ).choose 2 * q ^ 2) :=
  steaneMBP_universal htCnot htCnotBlkP htCnotBlkP_card htCnot_isCliffordTLocP

end Example

end Stab

/-! ### Protocols over an arbitrary code with per-block preparation -/

namespace BlockCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {Lb Rb : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] {Cq : QCode (∀ i, X i)} {t : ℕ}

namespace IsStarDecoderOf

variable {Q : BlockCode (∀ i, X i) Lb Rb} {D : QCode.IdealDecoder Cq t Lb}
  (hQ : Q.IsStarDecoderOf D)

include hQ

/-- **A preparation branch in decoded coordinates** (Gottesman, Definitions 10.13 and 10.14, PPP
and PCP, eqs. (10.19), (10.20)): the operator `|ψ⟩⟨y|` (discard the block, here the arbitrary
covector `y`, and prepare `ψ`) of a branch `ψ` of a preparation gadget for the logical state
`α v` with `s` faults has the one-block properties of the logical identity on the inputs in the
logical state `v`: it outputs `s`-filtered states, and on `|v⟩⟨v| ⊗ (filter)` it acts as
`|v⟩⟨v|` times an operator on the syndrome. -/
theorem isGabP_prep {w : Lb → ℂ} {ψ : (∀ i, X i) → ℂ} {s : ℕ} (h : D.IsFTPrep w ψ s)
    {v : Lb → ℂ} {α : ℂ} (hw : w = α • v) (y : (∀ i, X i) → ℂ) :
    Q.IsGabP t (vecMulVec v (star v)) 1 (vecMulVec ψ y) s := by
  have hX : Q.D * vecMulVec ψ y * Q.Dᴴ = vecMulVec (Q.D *ᵥ ψ) (y ᵥ* Q.Dᴴ) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · -- the PPP: the output passes the `s`-filter, hence the `(r + s)`-filter
    have hs : s ≤ t := by omega
    have hψ : QCode.filterProj Cq s *ᵥ ψ = ψ := QCode.filterProj_mulVec_eq_self_iff.2 (h.ppp hs)
    have h1 : ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt s) *ᵥ (Q.D *ᵥ ψ) = Q.D *ᵥ ψ := by
      rw [← hQ.filt s, mulVec_mulVec, Matrix.mul_assoc (Q.D * QCode.filterProj Cq s),
        Q.D_isometry, Matrix.mul_one, ← mulVec_mulVec, hψ]
    have h2 : ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) *ᵥ (Q.D *ᵥ ψ) = Q.D *ᵥ ψ := by
      calc ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) *ᵥ (Q.D *ᵥ ψ)
          = (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt s)) *ᵥ
              (Q.D *ᵥ ψ) := by rw [← mulVec_mulVec, h1]
        _ = Q.D *ᵥ ψ := by
          rw [← mul_kronecker_mul, Matrix.one_mul, Q.filt_mono s (r + s) (by omega), h1]
    rw [hX, Matrix.mul_vecMulVec, h2]
  · -- the PCP: the decoded output is `v` times a syndrome vector
    obtain ⟨e, he⟩ := hQ.rows
    choose c hc using h.pcp (by omega)
    have hDψ : Q.D *ᵥ ψ = fun p => v p.1 * (α * c (e p.2)) := by
      funext ⟨l, k⟩
      have h3 := congrFun (hc (e k)) l
      have h4 : (Q.D *ᵥ ψ) (l, k) = (D.dec.op (e k) *ᵥ ψ) l := by
        simp only [mulVec, dotProduct, he]
      rw [h4, h3, hw]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨fun k k' => α * c (e k) * ∑ x : Lb × Rb, (y ᵥ* Q.Dᴴ) x * v x.1 * Q.filt r x.2 k',
      ?_⟩
    rw [hX, hDψ, Matrix.one_mul]
    ext ⟨l, k⟩ ⟨l', k'⟩
    simp only [Matrix.mul_apply, kroneckerMap, of_apply, vecMulVec_apply, Pi.star_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

end IsStarDecoderOf

section ProtocolP

open HilbertStrip

variable {Q : BlockCode (∀ i, X i) Lb Rb} {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}
  {Out : Type} {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Le Lg : Type}
  {pin : B → Matrix Lb Lb ℂ} (P : QCode.FTProtocol Cq t Lb) (hQ : Q.IsStarDecoderOf P.dec)

include hQ

/-- **The EC gadget of a protocol is an admissible EC gadget of `FT(C)` with per-block
preparation** (Definition 10.6). -/
theorem protocol_ec_admissibleP (k : Lk) {Fs : Finset Le} {K : KFam (B → ∀ i, X i)}
    (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.ec.Branch) (c : ℂ), P.ec.faults br ≤ Fs.card ∧
      K.op a = c • place1 (Λ.lblk k) (P.ec.op br)) :
    (Q.mbSimP C Λ t pin Le Lg).admEC k Fs K :=
  protocol_ec_admissible' (C := C) (Lg := Lg) P hQ k hTP hK

/-- **The preparation gadget of a protocol is an admissible gadget of the location at which a
block is prepared** (Definitions 10.6, 10.13, 10.14, with per-block preparation): at a location
`j` acting on the single block `b`, fresh at `j` (no earlier location acts on `b`), with the
logical identity and the lazily prepared state `v` of `b` (`pin b = |v⟩⟨v|`, the prepared logical
state of the protocol proportional to `v`), every trace-preserving map whose Kraus operators are
multiples of `|ψ⟩⟨y|` on `b` for branches `ψ` of the preparation gadget with at most `#Fs` faults
and arbitrary covectors `y` (a reset followed by the preparation) is admissible. -/
theorem protocol_prep_admissibleP {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hfr : Λ.Fresh j b) (hj : C.gate j = 1) {v : Lb → ℂ} (hpin : pin b = vecMulVec v (star v))
    {α : ℂ} (hv : P.prepState = α • v) {Fs : Finset Lg} {K : KFam (B → ∀ i, X i)}
    (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.prep.Branch) (y : (∀ i, X i) → ℂ) (c : ℂ), P.prep.faults br ≤ Fs.card ∧
      K.op a = c • place1 b (vecMulVec (P.prep.op br) y)) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, y, c, hcard, heq⟩ := hK a
  change Q.IsGaMBP t (Λ.blk j) (freshProj Λ pin j) (C.gate j) (K.op a) Fs.card
  rw [freshProj_singleton Λ pin hblk hfr, hblk, hj, heq, hpin, ← place1_smul,
    ← place1_one (B := B) (Y := Lb) b]
  exact (((hQ.isGabP_prep (P.prep_ft br) hv y).smul c).isGaMBP_place1 b).mono hcard

/-- **The storage gadget of a protocol is admissible at the wait locations of one block, with
per-block preparation** (Definition 10.6). -/
theorem protocol_storage_admissibleP {j : Fin (n + 2)} {b : B} (hblk : Λ.blk j = {b})
    (hj : C.gate j = 1) {Fs : Finset Lg} {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : P.storage.Branch) (c : ℂ), P.storage.faults br ≤ Fs.card ∧
      K.op a = c • place1 b (P.storage.op br)) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs K :=
  Q.mbSimP_admGad_of_admGad (protocol_storage_admissible' P hQ hblk hj hTP hK)

/-- **The single-block gate gadgets of a protocol are admissible, with per-block preparation**
(Definition 10.6). -/
theorem protocol_gate₁_admissibleP {j : Fin (n + 2)} {b : B} (g : P.Gate₁)
    (hblk : Λ.blk j = {b}) (hj : C.gate j = place1 b (P.gate₁Logical g)) {Fs : Finset Lg}
    {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate₁ g).Branch) (c : ℂ), (P.gate₁ g).faults br ≤ Fs.card ∧
      K.op a = c • place1 b ((P.gate₁ g).op br)) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs K :=
  Q.mbSimP_admGad_of_admGad (protocol_gate₁_admissible' P hQ g hblk hj hTP hK)

/-- **The multi-block gate gadgets of a protocol are admissible, with per-block preparation**
(Definition 10.6): the gadget of the gate `g` placed on the blocks `S` of the location through a
labelling `e`. -/
theorem protocol_gate_admissibleP {j : Fin (n + 2)} (g : P.Gate) {S : Finset B}
    (hblk : Λ.blk j = S) (e : Fin (P.arity g) ≃ {c // c ∈ S})
    (hj : C.gate j = ManyBody.place (X := fun _ => Lb) S
      ((P.gateLogical g).submatrix (blkEquiv e Lb) (blkEquiv e Lb)))
    {Fs : Finset Lg} {K : KFam (B → ∀ i, X i)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (br : (P.gate g).Branch) (c : ℂ), (P.gate g).faults br ≤ Fs.card ∧
      K.op a = c • ManyBody.place (X := fun _ => ∀ i, X i) S
        (((P.gate g).op br).submatrix (blkEquiv e (∀ i, X i)) (blkEquiv e (∀ i, X i)))) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨br, c, hcard, heq⟩ := hK a
  change Q.IsGaMBP t (Λ.blk j) (freshProj Λ pin j) (C.gate j) (K.op a) Fs.card
  rw [hblk, heq, hj]
  exact ((((hQ.isGaMB_of_isFTBlockGate (P.gate_ft g br)).relabel e).place.smul c).mono
    hcard).isGaMBP _

end ProtocolP

/-! ### `FT(C)` as a circuit -/

section FTCircuit

open HilbertStrip

/-- **A noisy realization of a gadget of a protocol** (Definition 10.9): for every set `Fs` of
faulty locations of the gadget, a trace-preserving map whose Kraus operators are multiples of
branches of the gadget with at most `#Fs` faults. -/
structure NoisyGadget {W : Type} [Fintype W] [DecidableEq W]
    (G : QCode.BranchGadget (Matrix W W ℂ)) (L : Type) where
  /-- The map of the gadget with the faulty locations `Fs`. -/
  ch : Finset L → KFam W
  tp : ∀ Fs, (ch Fs).IsTP
  branch : ∀ Fs a, ∃ (br : G.Branch) (c : ℂ), G.faults br ≤ Fs.card ∧ (ch Fs).op a = c • G.op br

/-- **A noisy realization of a preparation gadget** (Definition 10.9): for every set `Fs` of
faulty locations, a trace-preserving map whose Kraus operators are multiples of `|ψ⟩⟨y|` for
branches `ψ` with at most `#Fs` faults (the block is discarded, then prepared). -/
structure NoisyPrep {W : Type} [Fintype W] [DecidableEq W] (G : QCode.BranchGadget (W → ℂ))
    (L : Type) where
  /-- The map of the gadget with the faulty locations `Fs`. -/
  ch : Finset L → KFam W
  tp : ∀ Fs, (ch Fs).IsTP
  branch : ∀ Fs a, ∃ (br : G.Branch) (y : W → ℂ) (c : ℂ), G.faults br ≤ Fs.card ∧
    (ch Fs).op a = c • vecMulVec (G.op br) y

/-- A Kraus family relabelled by a bijection of its register. -/
def reindexFam {W W' : Type} (f : W' ≃ W) (K : KFam W) : KFam W' :=
  ⟨K.idx, fun a => (K.op a).submatrix f f⟩

theorem reindexFam_isTP {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (f : W' ≃ W) {K : KFam W} (hK : K.IsTP) : (reindexFam f K).IsTP := by
  have h : ∑ a, (K.op a)ᴴ * K.op a = 1 := hK
  change ∑ a, ((K.op a).submatrix f f)ᴴ * (K.op a).submatrix f f = 1
  ext x y
  have h1 := congrFun (congrFun h (f x)) (f y)
  simp only [conjTranspose_submatrix, submatrix_mul_equiv, Matrix.sum_apply,
    submatrix_apply] at h1 ⊢
  rw [h1]
  simp [Matrix.one_apply]

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}

/-- **The gadget run at a location of `FT(C)`**, with its noisy realization: nothing (`idle`),
the preparation of a block, the storage of a block, a single-block gate, or a gate on the blocks
`S` labelled by `e`. -/
inductive GadKind (P : QCode.FTProtocol Cq t Lb) (B Lg : Type)
  | idle
  | prep (b : B) (N : NoisyPrep P.prep Lg)
  | storage (b : B) (N : NoisyGadget P.storage Lg)
  | gate₁ (g : P.Gate₁) (b : B) (N : NoisyGadget (P.gate₁ g) Lg)
  | gate (g : P.Gate) (S : Finset B) (e : Fin (P.arity g) ≃ {c // c ∈ S})
      (N : NoisyGadget (P.gate g) Lg)

namespace GadKind

variable {P : QCode.FTProtocol Cq t Lb} {Lg : Type}

/-- **The gadget fits the location `j` of `C`**: its blocks are those of the location, its logical
action is the gate of the location, and a block is prepared only at its first location. -/
def Fits {Lk : Type} (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (j : Fin (n + 2)) :
    GadKind P B Lg → Prop
  | idle => C.gate j = 1
  | prep b _ => Λ.blk j = {b} ∧ Λ.Fresh j b ∧ C.gate j = 1
  | storage b _ => Λ.blk j = {b} ∧ C.gate j = 1
  | gate₁ g b _ => Λ.blk j = {b} ∧ C.gate j = place1 b (P.gate₁Logical g)
  | gate g S e _ => Λ.blk j = S ∧ C.gate j = ManyBody.place (X := fun _ => Lb) S
      ((P.gateLogical g).submatrix (blkEquiv e Lb) (blkEquiv e Lb))

/-- **The map of the gadget** on all blocks, with the faulty locations `Fs`: the noisy
realization placed on its blocks. -/
noncomputable def chan : GadKind P B Lg → Finset Lg → KFam (B → ∀ i, X i)
  | idle, _ => KFam.one
  | prep b N, Fs => placeFam1 b (N.ch Fs)
  | storage b N, Fs => placeFam1 b (N.ch Fs)
  | gate₁ _ b N, Fs => placeFam1 b (N.ch Fs)
  | gate _ S e N, Fs => placeFamOn S (reindexFam (blkEquiv e (∀ i, X i)) (N.ch Fs))

/-- **Every gadget fitting its location is admissible** in the simulation with per-block
preparation (Definition 10.6), the lazily prepared state of every block being the normalized
logical state `v` prepared by the protocol. -/
theorem chan_admissible {Q : BlockCode (∀ i, X i) Lb Rb} (hQ : Q.IsStarDecoderOf P.dec)
    {Lk Le : Type} {C : StripCircuit n (B → Lb) Out} {Λ : Layout n B Lk} {j : Fin (n + 2)}
    {pin : B → Matrix Lb Lb ℂ} {v : Lb → ℂ} {α : ℂ} (hpin : ∀ b, pin b = vecMulVec v (star v))
    (hv : P.prepState = α • v) {k : GadKind P B Lg} (hk : k.Fits C Λ j) (Fs : Finset Lg) :
    (Q.mbSimP C Λ t pin Le Lg).admGad j Fs (k.chan Fs) := by
  cases k with
  | idle =>
    refine ⟨KFam.isTP_one, fun _ => ?_⟩
    change Q.IsGaMBP t (Λ.blk j) (freshProj Λ pin j) (C.gate j) 1 Fs.card
    rw [show C.gate j = 1 from hk]
    exact (Q.isGaMB_one (Λ.blk j) Fs.card).isGaMBP _
  | prep b N =>
    obtain ⟨hblk, hfr, hj⟩ := hk
    refine protocol_prep_admissibleP P hQ hblk hfr hj (hpin b) hv (placeFam1_isTP b (N.tp Fs))
      fun a => ?_
    obtain ⟨br, y, c, h1, h2⟩ := N.branch Fs a
    exact ⟨br, y, c, h1, by
      change place1 b ((N.ch Fs).op a) = _
      rw [h2, place1_smul]⟩
  | storage b N =>
    obtain ⟨hblk, hj⟩ := hk
    refine protocol_storage_admissibleP P hQ hblk hj (placeFam1_isTP b (N.tp Fs)) fun a => ?_
    obtain ⟨br, c, h1, h2⟩ := N.branch Fs a
    exact ⟨br, c, h1, by
      change place1 b ((N.ch Fs).op a) = _
      rw [h2, place1_smul]⟩
  | gate₁ g b N =>
    obtain ⟨hblk, hj⟩ := hk
    refine protocol_gate₁_admissibleP P hQ g hblk hj (placeFam1_isTP b (N.tp Fs)) fun a => ?_
    obtain ⟨br, c, h1, h2⟩ := N.branch Fs a
    exact ⟨br, c, h1, by
      change place1 b ((N.ch Fs).op a) = _
      rw [h2, place1_smul]⟩
  | gate g S e N =>
    obtain ⟨hblk, hj⟩ := hk
    refine protocol_gate_admissibleP P hQ g hblk e hj
      (placeFamOn_isTP S (reindexFam_isTP _ (N.tp Fs))) fun a => ?_
    obtain ⟨br, c, h1, h2⟩ := N.branch Fs a
    refine ⟨br, c, h1, ?_⟩
    change ManyBody.place (X := fun _ => ∀ i, X i) S (((N.ch Fs).op a).submatrix _ _) = _
    rw [h2, ← ManyBody.place_smul]
    congr 1

end GadKind

/-- **`FT(C)` as a circuit** (Gottesman, Definition 10.6 and Procedure 14.1): for the circuit `C`
laid out by `Λ`, the noisy EC gadget of the protocol on every link and, at every location, a noisy
gadget of the protocol fitting the location; the blocks are lazily prepared in the normalized
logical state `v` prepared by the protocol. -/
structure FTSpec (P : QCode.FTProtocol Cq t Lb) {Lk : Type} (C : StripCircuit n (B → Lb) Out)
    (Λ : Layout n B Lk) (Le Lg : Type) where
  /-- The normalized logical state prepared by the protocol. -/
  v : Lb → ℂ
  v_norm : star v ⬝ᵥ v = 1
  /-- The norm of the state prepared by the protocol. -/
  α : ℂ
  prepState_eq : P.prepState = α • v
  /-- The noisy EC gadget, on every link. -/
  ec : NoisyGadget P.ec Le
  /-- The gadget of every location. -/
  kind : Fin (n + 2) → GadKind P B Lg
  fits : ∀ j, (kind j).Fits C Λ j

namespace FTSpec

variable {P : QCode.FTProtocol Cq t Lb} {Lk : Type} {C : StripCircuit n (B → Lb) Out}
  {Λ : Layout n B Lk} {Le Lg : Type} (S : FTSpec P C Λ Le Lg)

/-- The lazily prepared state of every block: the projector on `v`. -/
def pin : B → Matrix Lb Lb ℂ :=
  fun _ => vecMulVec S.v (star S.v)

/-- The inputs of `C` with every block in the prepared state `v` satisfy the hypotheses of the
simulation with per-block preparation. -/
theorem isPrepSpec (hin : ∀ b, place1 b (vecMulVec S.v (star S.v)) *ᵥ C.input = C.input) :
    IsPrepSpec C S.pin where
  herm _ := by
    change (vecMulVec S.v (star S.v))ᴴ = vecMulVec S.v (star S.v)
    rw [conjTranspose_vecMulVec, star_star]
  idem _ := by
    change vecMulVec S.v (star S.v) * vecMulVec S.v (star S.v) = vecMulVec S.v (star S.v)
    rw [vecMulVec_mul_vecMulVec, S.v_norm, one_smul]
  input := hin

variable {Q : BlockCode (∀ i, X i) Lb Rb} (hQ : Q.IsStarDecoderOf P.dec)

/-- **The realization of the noisy `FT(C)` on the fault path `Φ`**: the noisy EC gadget of the
protocol with the faulty locations of `Φ` on every link, the noisy gadget of every location with
the faulty locations of `Φ`, all placed on their blocks. -/
noncomputable def ftSim [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le]
    [Fintype Lg] [DecidableEq Lg]
    (Φ : Finset (Site n Lk Le Lg)) : (Q.mbSimP C Λ t S.pin Le Lg).Realization Φ where
  ec k := placeFam1 (Λ.lblk k) (S.ec.ch (ecFaults Φ k))
  gad j := (S.kind j).chan (gadFaults Φ j)
  ec_adm k := protocol_ec_admissibleP P hQ k (placeFam1_isTP _ (S.ec.tp _)) fun a => by
    obtain ⟨br, c, h1, h2⟩ := S.ec.branch (ecFaults Φ k) a
    exact ⟨br, c, h1, by
      change place1 (Λ.lblk k) ((S.ec.ch _).op a) = _
      rw [h2, place1_smul]⟩
  gad_adm j := GadKind.chan_admissible hQ (fun _ => rfl) S.prepState_eq (S.fits j) _

variable [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [DecidableEq Out]

/-- **Lemma 14.5 for `FT(C)` built from a protocol**: the noisy `FT(C)` on every fault path has
the outcome distribution of a realization of `C` confined to the bad locations. -/
theorem ftSim_simReal_out (hff : Λ.FedOrFresh)
    (hin : ∀ b, place1 b (vecMulVec S.v (star S.v)) *ᵥ C.input = C.input)
    (Φ : Finset (Site n Lk Le Lg)) :
    ((S.ftSim hQ Φ).simRealF _ (Q.mbSimP_correct' hff (S.isPrepSpec hin))).out =
      (S.ftSim hQ Φ).out :=
  Q.mbSimP_simReal_out hff (S.isPrepSpec hin) _

/-- **Theorem 14.2 for `FT(C)` built from a protocol**: on a fault path without bad exRecs, the
noisy `FT(C)` has the outcome distribution of the ideal `C`. -/
theorem ftSim_out_eq_ideal (hff : Λ.FedOrFresh)
    (hin : ∀ b, place1 b (vecMulVec S.v (star S.v)) *ᵥ C.input = C.input)
    {Φ : Finset (Site n Lk Le Lg)}
    (h : Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) Φ = ∅) :
    (S.ftSim hQ Φ).out = C.ideal :=
  Q.mbSimP_out_eq_ideal hff (S.isPrepSpec hin) _ h

variable [Fintype Out]

/-- **Theorem 14.6 for `FT(C)` built from a protocol, with a constant exRec size**: the noisy
`FT(C)` exists on every fault path (`ftSim`), and adversarial local stochastic noise of rate at
most `q` on it is simulated by noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`, with
`A = 2 m |Le| + |Lg|` when every location acts on at most `m` blocks. -/
theorem ftSim_levelReduces (hff : Λ.FedOrFresh)
    (hin : ∀ b, place1 b (vecMulVec S.v (star S.v)) *ᵥ C.input = C.input) {m : ℕ}
    (hm : ∀ j, (Λ.blk j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSimP C Λ t S.pin Le Lg).ftNoisyF _
      (Q.mbSimP_correct' hff (S.isPrepSpec hin)) MBSim.not_countBad_empty)
      (C.noisy (B → Rb)) q
      ((2 * m * Fintype.card Le + Fintype.card Lg).choose (t + 1) * q ^ (t + 1)) :=
  Q.mbSimP_levelReduces hff (S.isPrepSpec hin) hm I hq

end FTSpec

/-! ### Overheads -/

omit [DecidableEq B] in
/-- **The number of physical locations of `FT(C)`**: `|Le|` per link and `|Lg|` per location. -/
theorem card_site (Lk Le Lg : Type) [Fintype Lk] [Fintype Le] [Fintype Lg] :
    Fintype.card (Site n Lk Le Lg) =
      Fintype.card Lk * Fintype.card Le + (n + 2) * Fintype.card Lg := by
  simp [Site, DagExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]

/-- **The number of physical locations of `FT(C)` with per-block preparation and measurement**
(`Layout.ofUses`): at most `(n + 2) (m |Le| + |Lg|)` when every location acts on at most `m`
blocks, linear in the size of `C`. -/
theorem card_site_ofUses_le (blk : Fin (n + 2) → Finset B) {m : ℕ} (hm : ∀ j, (blk j).card ≤ m)
    (Le Lg : Type) [Fintype Le] [Fintype Lg] :
    Fintype.card (Site n (Layout.ULink blk) Le Lg) ≤
      (n + 2) * (m * Fintype.card Le + Fintype.card Lg) := by
  rw [card_site]
  have h1 : Fintype.card (Layout.ULink blk) ≤ (n + 2) * m := by
    refine (Layout.card_ulink_le blk).trans ?_
    calc ∑ j, (blk j).card ≤ ∑ _j : Fin (n + 2), m := Finset.sum_le_sum fun j _ => hm j
      _ = (n + 2) * m := by simp
  have h2 := Nat.mul_le_mul_right (Fintype.card Le) h1
  nlinarith

/-! ### Non-vacuity: the ideal protocol on a memory circuit -/

section Ideal

variable [Nonempty Lb] (D : QCode.IdealDecoder Cq t Lb)

/-- The noisy EC gadget of the ideal protocol: the ideal recovery, whatever the faults. -/
noncomputable def idealECNoisy (Le : Type) : NoisyGadget (QCode.FTProtocol.ideal D none).ec Le where
  ch _ := ⟨D.dec.Index, fun k => D.enc.toMatrix * D.dec.op k⟩
  tp _ := by
    change ∑ k, (D.enc.toMatrix * D.dec.op k)ᴴ * (D.enc.toMatrix * D.dec.op k) = 1
    have h : ∑ k, (D.dec.op k)ᴴ * D.dec.op k = 1 := D.isTP
    simp only [conjTranspose_mul]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.enc.toMatrixᴴ), D.enc.isometry, Matrix.one_mul]
  branch _ a := ⟨a, 1, Nat.zero_le _, (one_smul ℂ _).symm⟩

/-- The noisy storage gadget of the ideal protocol: the identity. -/
def idealStorageNoisy (Lg : Type) : NoisyGadget (QCode.FTProtocol.ideal D none).storage Lg where
  ch _ := KFam.one
  tp _ := KFam.isTP_one
  branch _ _ := ⟨(), 1, Nat.zero_le _, (one_smul ℂ _).symm⟩

theorem sum_vecMulVec_single {W : Type} [Fintype W] [DecidableEq W] :
    ∑ x : W, vecMulVec (Pi.single x (1 : ℂ)) (Pi.single x 1) = 1 := by
  ext u w
  simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]

/-- The noisy preparation gadget of the ideal protocol: discard the block, prepare the encoded
basis state. -/
noncomputable def idealPrepNoisy (Lg : Type) :
    NoisyPrep (QCode.FTProtocol.ideal D none).prep Lg where
  ch _ := ⟨∀ i, X i, fun x => vecMulVec
    (D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary Lb) 1) (Pi.single x 1)⟩
  tp _ := by
    change ∑ x, (vecMulVec (D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary Lb) 1)
      (Pi.single x 1))ᴴ * vecMulVec (D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary Lb) 1)
      (Pi.single x 1) = 1
    have hn : star (D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary Lb) (1 : ℂ)) ⬝ᵥ
        (D.enc.toMatrix *ᵥ Pi.single (Classical.arbitrary Lb) 1) = 1 := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, D.enc.isometry, vecMul_one]
      simp
    simp only [conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, hn, one_smul]
    rw [← sum_vecMulVec_single]
    simp
  branch _ x := ⟨(), Pi.single x 1, 1, Nat.zero_le _, (one_smul ℂ _).symm⟩

/-- **`FT(C)` for a memory circuit with the ideal protocol** (non-vacuity of `FTSpec`): for every
circuit `C` of identity locations on the blocks `blk` laid out with per-block preparation and
measurement, the ideal protocol of any code with an ideal decoder gives an `FTSpec`: a block is
prepared at its first location, stored at its later locations acting on it alone, and the other
locations are idle. With `IsStarDecoderOf` (for example `HilbertMB.Stab.blockCode_isStarDecoderOf`
for stabilizer codes) it gives the realizations `FTSpec.ftSim`. -/
noncomputable def FTSpec.idealMemory {Out : Type} (C : StripCircuit n (B → Lb) Out)
    (hC : ∀ j, C.gate j = 1) (blk : Fin (n + 2) → Finset B) (Le Lg : Type) :
    FTSpec (QCode.FTProtocol.ideal D none) C (Layout.ofUses blk) Le Lg where
  v := Pi.single (Classical.arbitrary Lb) 1
  v_norm := by simp
  α := 1
  prepState_eq := (one_smul ℂ _).symm
  ec := idealECNoisy D Le
  kind j := if h : ∃ b, blk j = {b} then
      if (Layout.ofUses blk).Fresh j h.choose then .prep h.choose (idealPrepNoisy D Lg)
      else .storage h.choose (idealStorageNoisy D Lg)
    else .idle
  fits j := by
    split_ifs with h hf
    · exact ⟨by simpa using h.choose_spec, hf, hC j⟩
    · exact ⟨by simpa using h.choose_spec, hC j⟩
    · exact hC j

end Ideal

end FTCircuit

end BlockCode

end HilbertMB
