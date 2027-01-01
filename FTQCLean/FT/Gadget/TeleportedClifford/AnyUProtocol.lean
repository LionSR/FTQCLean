/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUMagic
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUUniversal

/-!
# Theorem 13.3 with any gate of the third level of the Clifford hierarchy

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3): every
stabilizer code of distance at least `2 t + 1` has a universal fault-tolerant protocol. As in the
proof in the book, the gates are

* **all Clifford gates** on the logical qubits of any number of blocks, teleported through
  ancillas prepared from verified cat states (Theorem 13.2);
* **one gate `U ∈ C₃ ∖ C₂`** of the third level of the Clifford hierarchy that is not a Clifford
  gate, teleported through the ancilla `(I ⊗ Ū)|Φ̄⟩` that is prepared by the deterministic clause of
  Lemma 13.5, with the correction `U P U† ∈ C₂` (`StabProtocol.Multi.Magic133.Det.ECUBranch`).

Here `U` is any such gate on the logical qubits of a block, or on some of them, for example a
one-qubit gate on the logical qubit `j`. The set of gates is universal by Theorem 6.9, whatever
`U` is. Error correction is that of any fault-tolerant family, in particular Shor error correction
(Theorem 12.3) and Knill error correction (Theorem 12.6), and it is used as the error correction
of the protocol, between the rounds of the measurements, and in the preparation of the magic
ancilla. A gate on the logical qubits of several blocks is treated in
`FTQCLean.FT.Gadget.TeleportedClifford.AnyUBlocks`.

A gadget is given by its Kraus branches, each with its number of faults; a branch covers every
choice of the measurement outcomes and arbitrary completely positive maps at its faulty locations.
The only outcomes that are discarded are those of the verification of the cat states, which are
prepared again when a check fails, as in Section 12.1.3.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.BlockFrame`: a frame of least weight for several blocks.
* `StabProtocol.Multi.Magic133.Det.cliffordBlockGadget`: the gadget of a Clifford gate on several
  blocks.
* `StabProtocol.Multi.Magic133.Det.protocolGate`: the protocol for the gate `U`.

## Main statements

* `StabProtocol.Multi.Magic133.Det.exists_protocol_gate`: Theorem 13.3 for every gate
  `U ∈ C₃ ∖ C₂` on the logical qubits of a block, every fault-tolerant family of error-correction
  gadgets, and every number of time steps of storage.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_gate_shor`,
  `StabProtocol.Multi.Magic133.Det.exists_protocol_gate_knill`: the same with Shor and with Knill
  error correction.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_gate_embU`: Theorem 13.3 for a gate
  `U ∈ C₃ ∖ C₂` on some of the logical qubits of a block.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_gate_qubit`: Theorem 13.3 for a one-qubit gate
  `U ∈ C₃ ∖ C₂` on the logical qubit `j`.
-/

open Finset Matrix QCode CliffordCat CompilingEmbedded

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {lam κ : Type} [Fintype lam]
  [DecidableEq lam]

/-! ### Clifford gates on several blocks -/

/-- **A frame for `m` blocks of the code** (Section 11.2.2): the logical operators are those of
the blocks, and the decoder is of least weight. -/
structure BlockFrame (F : S.Frame lam κ) (m : ℕ) where
  /-- The frame of the code of `m` blocks. -/
  Fm : (S.blockPower (Fin m)).Frame (Fin m × lam) (Fin (S.blockPower (Fin m)).rank)
  /-- An encoded zero state of `m` blocks. -/
  zm : Fm.toLogicalFrame.ZeroState
  /-- The decoder of the frame is of least weight. -/
  hMin : Fm.IsMinWeight
  /-- The logical operators are those of the blocks. -/
  hF : Fm.toLogicalFrame = F.toLogicalFrame.blockPower (Fin m)

omit [DecidableEq lam] in
/-- Every frame of a code has a frame of `m` blocks. -/
theorem nonempty_blockFrame (F : S.Frame lam κ) (m : ℕ) : Nonempty (BlockFrame F m) := by
  obtain ⟨Fm, hF, hMin⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin m)
  obtain ⟨zm⟩ := StabCode.LogicalFrame.nonempty_zeroState Fm.toLogicalFrame
  exact ⟨⟨Fm, zm, hMin, hF⟩⟩

variable [Nonempty ι] {F : S.Frame lam κ} {t : ℕ}

/-- **The gadget of a Clifford gate on `n + 1` blocks** (Theorem 13.2): gate teleportation for the
code of `n + 1` blocks, with an ancilla prepared from verified cat states. -/
noncomputable def cliffordBlockGadget {n : ℕ} (B : BlockFrame F (n + 1))
    (C : _root_.Clifford (Fin (n + 1) × lam)) (t : ℕ) :
    BranchGadget (Matrix (Fin (n + 1) → ι → F2) (Fin (n + 1) → ι → F2) ℂ) :=
  ⟨CliffBranch B.Fm B.zm C t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin (n + 1)) ι).symm (qubitBlocks (Fin (n + 1)) ι).symm,
    CliffBranch.faults⟩

variable [Fintype κ] [DecidableEq κ]

/-- **The Clifford gates on several blocks are fault-tolerant** (Theorem 13.2, with the
properties of Definitions 10.10 and 10.11 for each block, eqs. (10.12) and (10.14)). -/
theorem cliffordBlockGadget_isFTBlockGate (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) {n : ℕ} (B : BlockFrame F (n + 1))
    (C : _root_.Clifford (Fin (n + 1) × lam)) (b : (cliffordBlockGadget B C t).Branch) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (cliffordBlocks C)
      ((cliffordBlockGadget B C t).op b) ((cliffordBlockGadget B C t).faults b) :=
  verTele_blocks_isFTBlockGate S hd (n + 1) F z hMin B.Fm B.zm B.hMin B.hF C b.1.r b.1.mx b.1.mz
    (A := fun _ => Unit) (fun _ => b.2.isFault) _

end Gadgets

/-! ### The protocol -/

section Protocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ} [NeZero k]
  {κ : Type} [Fintype κ] [DecidableEq κ] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
  {t : ℕ} (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

/-- **The protocol of Theorem 13.3 with the gate `U`** (Definition 10.5), for a stabilizer code
with `k ≥ 1` logical qubits per block, a gate `U` on them of the third level of the Clifford
hierarchy that is not a Clifford gate, a fault-tolerant family `𝔈` of error-correction gadgets and
`m` time steps of storage. The gates are all Clifford gates of a block (`Sum.inl C`), `U`
(`Sum.inr ()`), and all Clifford gates on any number of blocks. -/
noncomputable def protocolGate (𝔈 : ECFamily t) (m : ℕ) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (B : AncFrame F z) (Bs : ∀ n, BlockFrame F (n + 1)) {U : Matrix.unitaryGroup (Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin k)) :
    FTProtocol S.codeSpace t (Fin k → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single 0 1
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩
  prep_ft b := VerZeroBranch.isFTPrep F z hMin hd b
  Outcome := Fin k → F2
  measProj o := Matrix.single o o 1
  measProj_isHermitian o := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self o := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := Matrix.sum_single_one
  Residual := ι → F2
  meas := ⟨ECMeasBranch 𝔈 S, ECMeasBranch.outcome f, ECMeasBranch.op k (zWs F),
    ECMeasBranch.faults k⟩
  meas_ft b := ECMeasBranch.isFTMeas F z hMin hd hf b
  Gate₁ := _root_.Clifford (Fin k) ⊕ Unit
  gate₁Logical g := match g with
    | Sum.inl C => ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)
    | Sum.inr _ => (U : Matrix (Fin k → F2) (Fin k → F2) ℂ)
  gate₁ g := match g with
    | Sum.inl C => ⟨CliffBranch F z C t, fun b => b.2.op, CliffBranch.faults⟩
    | Sum.inr _ => ⟨ECUBranch 𝔈 B hd hU, fun b => b.2.op, ECUBranch.faults⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => CliffBranch.isFTGate F z hMin hd b
    | Sum.inr _, b => ECUBranch.isFTGate hMin hd b
  Gate := Σ n : ℕ, _root_.Clifford (Fin (n + 1) × Fin k)
  arity g := g.1 + 1
  gateLogical g := cliffordBlocks g.2
  gate g := cliffordBlockGadget (Bs g.1) g.2 t
  gate_ft g b := cliffordBlockGadget_isFTBlockGate z hMin hd (Bs g.1) g.2 b
  universal := isUniversal_cliffordBlocks
    (fun n C => ⟨⟨n, C⟩, Function.Embedding.refl _, (applyOnBlocks_refl _).symm⟩) hUC
    ⟨Sum.inr (), rfl⟩
  storage := waitGadget ι m
  storage_ft b := waitGadget_isFTGate F z hMin hd m b
  ec := 𝔈.gadget S
  ec_ft b := 𝔈.isFTEC F z hMin hd b
  switch := none

end Protocol

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂`**: let `S` be a stabilizer code with
`k ≥ 1` logical qubits and distance at least `2 t + 1`, `U` a gate on its logical qubits of the
third level of the Clifford hierarchy that is not a Clifford gate, `𝔈` a family of fault-tolerant
error-correction gadgets, and `m` a number of time steps. There is a universal fault-tolerant
protocol for `S` whose gates are the Clifford gates on any number of blocks (Theorem 13.2) and
`U`. The gate `U` is teleported through the ancilla `(I ⊗ Ū)|Φ̄⟩`, prepared by the deterministic
clause of Lemma 13.5 with the error correction of `𝔈` for two blocks of the code, and the correction
is a teleported Clifford gate `U P U†`. The error correction is that of `𝔈`, the storage is `m`
time steps of wait locations, and the measurement interleaves verified cat measurements of the
`Z̄_j` with the error correction of `𝔈`. The other ancillas of the gadgets are prepared from
verified cat states, and no outcome is discarded except in the verification of the cat states. -/
theorem exists_protocol_gate (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ)
    {U : Matrix.unitaryGroup (Fin k → F2) ℂ} (hU : U ∈ Clifford.hierarchy (Fin k) 3)
    (hUC : U ∉ _root_.Clifford (Fin k)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (B : AncFrame F z) (Bs : ∀ n, BlockFrame F (n + 1))
      (P : FTProtocol S.codeSpace t (Fin k → F2)) (g : P.Gate₁),
        P = protocolGate F z hMin hd 𝔈 m hf B Bs hU hUC ∧
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.prep = ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩ ∧
        P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        (∀ g', g' ≠ g → ∃ C : _root_.Clifford (Fin k), P.gate₁Logical g' =
          ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ) ∧
          P.gate₁ g' = ⟨CliffBranch F z C t, fun b => b.2.op, CliffBranch.faults⟩) ∧
        P.gate₁Logical g = (U : Matrix (Fin k → F2) (Fin k → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch 𝔈 B hd hU, fun b => b.2.op, ECUBranch.faults⟩ := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨B⟩ := nonempty_ancFrame F z
  choose Bs _ using fun n => exists_true_iff_nonempty.2 (nonempty_blockFrame F (n + 1))
  refine ⟨hι, F, z, hMin, f, hf, B, Bs, protocolGate F z hMin hd 𝔈 m hf B Bs hU hUC,
    Sum.inr (), rfl, rfl, rfl, rfl, rfl, fun g' hg' => ?_, rfl, rfl⟩
  match g', hg' with
  | Sum.inl C, _ => exact ⟨C, rfl, rfl⟩
  | Sum.inr (), h => exact absurd rfl h

/-- **Theorem 13.3 (Gottesman) with Shor error correction** (Theorem 12.3), for every gate
`U ∈ C₃ ∖ C₂` on the logical qubits of a block: the error correction of the protocol, also inside
its measurement and inside the deterministic preparation of its magic ancillas, is Shor error
correction with verified cat states. -/
theorem exists_protocol_gate_shor (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (m : ℕ) {U : Matrix.unitaryGroup (Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin k)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : AncFrame F z) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.ec = ⟨VerShorECBranch S t, fun b => b.2.op, VerShorECBranch.faults⟩ ∧
        P.storage = waitGadget ι m ∧
        P.gate₁Logical g = (U : Matrix (Fin k → F2) (Fin k → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch (shorEC t) B hd hU, fun b => b.2.op, ECUBranch.faults⟩ := by
  obtain ⟨hι, F, z, hMin, -, -, B, -, P, g, -, hdec, -, hec, hst, -, hU₁, hU₂⟩ :=
    exists_protocol_gate S hk hd (shorEC t) m hU hUC
  exact ⟨hι, F, z, hMin, B, P, g, hdec, hec, hst, hU₁, hU₂⟩

/-- **Theorem 13.3 (Gottesman) with Knill error correction** (Theorem 12.6), for every gate
`U ∈ C₃ ∖ C₂` on the logical qubits of a block: the same protocol, with Knill error correction
through Bell pairs prepared from verified cat states. -/
theorem exists_protocol_gate_knill (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (m : ℕ) {U : Matrix.unitaryGroup (Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin k)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : AncFrame F z) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.ec = ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩ ∧
        P.storage = waitGadget ι m ∧
        P.gate₁Logical g = (U : Matrix (Fin k → F2) (Fin k → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch (knillEC t) B hd hU, fun b => b.2.op, ECUBranch.faults⟩ := by
  obtain ⟨hι, F, z, hMin, -, -, B, -, P, g, -, hdec, -, hec, hst, -, hU₁, hU₂⟩ :=
    exists_protocol_gate S hk hd (knillEC t) m hU hUC
  exact ⟨hι, F, z, hMin, B, P, g, hdec, hec, hst, hU₁, hU₂⟩

/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂` on some of the logical qubits of a
block**: the gate `U` acts on the logical qubits `e q`, for an injection `e` of its qubits, and as
the identity on the other logical qubits of the block. The other gates are the Clifford gates, and
the error correction, the storage and the preparations are as in `exists_protocol_gate`. -/
theorem exists_protocol_gate_embU (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) {q : Type} [Fintype q]
    [DecidableEq q] {e : q → Fin k} (he : Function.Injective e)
    {U : Matrix.unitaryGroup (q → F2) ℂ} (hU : U ∈ Clifford.hierarchy q 3)
    (hUC : U ∉ _root_.Clifford q) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : AncFrame F z) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧ P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        (∀ g', g' ≠ g → ∃ C : _root_.Clifford (Fin k), P.gate₁Logical g' =
          ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)) ∧
        P.gate₁Logical g = embMat e (U : Matrix (q → F2) (q → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch 𝔈 B hd (Clifford.embU_mem_hierarchy_three he hU),
          fun b => b.2.op, ECUBranch.faults⟩ := by
  obtain ⟨hι, F, z, hMin, -, -, B, -, P, g, -, hdec, -, hec, hst, hC, hU₁, hU₂⟩ :=
    exists_protocol_gate S hk hd 𝔈 m (Clifford.embU_mem_hierarchy_three he hU)
      ((Clifford.embU_mem_clifford_iff he).not.2 hUC)
  exact ⟨hι, F, z, hMin, B, P, g, hdec, hec, hst,
    fun g' hg' => (hC g' hg').imp fun _ h => h.1, hU₁, hU₂⟩

/-- **Theorem 13.3 (Gottesman) for every one-qubit gate `U ∈ C₃ ∖ C₂` on the logical qubit `j`**,
for example `R_{π/8}`: the gate `U` on the logical qubit `j` of a block is teleported, and it is
the only gate of the protocol that is not a Clifford gate. -/
theorem exists_protocol_gate_qubit (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) (j : Fin k)
    {U : Matrix.unitaryGroup (Unit → F2) ℂ} (hU : U ∈ Clifford.hierarchy Unit 3)
    (hUC : U ∉ _root_.Clifford Unit) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : AncFrame F z) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧ P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        (∀ g', g' ≠ g → ∃ C : _root_.Clifford (Fin k), P.gate₁Logical g' =
          ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)) ∧
        P.gate₁Logical g = embMat (fun _ : Unit => j) (U : Matrix (Unit → F2) (Unit → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch 𝔈 B hd
          (Clifford.embU_mem_hierarchy_three (e := fun _ : Unit => j)
            (Function.injective_of_subsingleton _) hU),
          fun b => b.2.op, ECUBranch.faults⟩ :=
  exists_protocol_gate_embU S hk hd 𝔈 m (e := fun _ : Unit => j)
    (Function.injective_of_subsingleton _) hU hUC

end Existence

end StabProtocol.Multi.Magic133.Det
