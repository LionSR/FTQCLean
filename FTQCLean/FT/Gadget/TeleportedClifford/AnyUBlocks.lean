/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUProtocol

/-!
# Theorem 13.3 with a gate of the third level on the logical qubits of several blocks

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3). The gate
`U ∈ C₃ ∖ C₂` of the proof may act on several logical qubits, for example the Toffoli gate. When a
block has fewer logical qubits than the gate, `U` acts on the logical qubits of `r` blocks. It is
teleported as in one block, for the code of the `r` blocks: the ancilla `(I ⊗ Ū)|Φ̄⟩` is a state of
`2 r` blocks, prepared by the deterministic clause of Lemma 13.5, and the correction `U P U†` is a
teleported Clifford gate on `r` blocks. The gadget is fault-tolerant for each block.

There are two statements of the theorem.

* `exists_protocol_blockGate`: the protocol for the code itself, with `U` among the gates on
  several blocks. The definition of a universal set of gates in the library asks for every number
  `N` of logical blocks, and on `N < r` blocks the gate `U` cannot be applied, so that only
  Clifford gates are left. The protocol therefore also has a gate of the third level on one block,
  the gate `T` on the first logical qubit. The statement adds that this gate is not needed on
  `N ≥ r` blocks: there the Clifford gates and `U` alone are universal.
* `exists_protocol_gate_blockPower`: the protocol for the code of `r` blocks, whose only gate that
  is not a Clifford gate is `U`.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.blockGateGadget`: the gadget of a gate `U` of the third level
  on several blocks.
* `StabProtocol.Multi.Magic133.Det.protocolBlockGate`: the protocol for the code itself.

## Main statements

* `StabProtocol.Multi.Magic133.Det.blockGateGadget_isFTBlockGate`: the gadget of `U` is
  fault-tolerant for each block.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_blockGate`,
  `StabProtocol.Multi.Magic133.Det.exists_protocol_gate_blockPower`: Theorem 13.3 for a gate
  `U ∈ C₃ ∖ C₂` on the logical qubits of `r` blocks, for every fault-tolerant family of
  error-correction gadgets.
-/

open Finset Matrix QCode CliffordCat CompilingEmbedded

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget

/-! ### The gadget of a gate on several blocks -/

section Gadget

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {lam κ : Type}
  [Fintype lam] [DecidableEq lam] {F : S.Frame lam κ} {t r : ℕ} [NeZero r]
  {U : Matrix.unitaryGroup (Fin r × lam → F2) ℂ}

/-- **The gadget of a gate `U` of the third level of the Clifford hierarchy on the logical qubits
of `r` blocks** (Theorem 13.3): the gadget of `U` for the code of `r` blocks, read on the
blocks. -/
noncomputable def blockGateGadget (𝔈 : ECFamily t) {Bm : BlockFrame F r}
    (B : AncFrame Bm.Fm Bm.zm) (hd : S.DistGE (2 * t + 1))
    (hU : U ∈ Clifford.hierarchy (Fin r × lam) 3) :
    BranchGadget (Matrix (Fin r → ι → F2) (Fin r → ι → F2) ℂ) :=
  ⟨ECUBranch 𝔈 B (distGE_blockPower hd r) hU,
    fun b => b.2.op.submatrix (qubitBlocks (Fin r) ι).symm (qubitBlocks (Fin r) ι).symm,
    ECUBranch.faults⟩

variable [Fintype κ] [DecidableEq κ]

/-- **The gadget of a gate of the third level on `r` blocks is fault-tolerant for each block**
(Theorem 13.3, Definitions 10.10 and 10.11, eqs. (10.12) and (10.14)). -/
theorem blockGateGadget_isFTBlockGate (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) {Bm : BlockFrame F r}
    (B : AncFrame Bm.Fm Bm.zm) (hU : U ∈ Clifford.hierarchy (Fin r × lam) 3)
    (b : (blockGateGadget 𝔈 B hd hU).Branch) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate
      ((U : Matrix (Fin r × lam → F2) (Fin r × lam → F2) ℂ).submatrix
        (qubitBlocks (Fin r) lam).symm (qubitBlocks (Fin r) lam).symm)
      ((blockGateGadget 𝔈 B hd hU).op b) ((blockGateGadget 𝔈 B hd hU).faults b) := by
  obtain ⟨c, hc, henc⟩ := StabCode.LogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z
    Bm.Fm.toLogicalFrame (fun p => by rw [Bm.hF]; rfl) (fun p => by rw [Bm.hF]; rfl) Bm.zm
  exact (F.toIdealDecoder z hMin hd).isFTBlockGate_of_isFTGate
    (Bm.Fm.toIdealDecoder Bm.zm Bm.hMin (distGE_blockPower hd r)) hc henc U.property
    (ECUBranch.isFTGate Bm.hMin (distGE_blockPower hd r) b)

end Gadget

/-! ### The protocol for the code itself -/

section Protocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ} [NeZero k]
  {κ : Type} [Fintype κ] [DecidableEq κ] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
  {t : ℕ} (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

/-- **The protocol of Theorem 13.3 with a gate `U` on `r` blocks** (Definition 10.5), for a
stabilizer code with `k ≥ 1` logical qubits per block. The gates on one block are all Clifford
gates and a gate `V`, and the gates on several blocks are all Clifford gates on any number of
blocks and `U` (`Sum.inr ()`); `U` and `V` are of the third level of the Clifford hierarchy and `V`
is not a Clifford gate. The rest is as in the protocol for a gate on one block. -/
noncomputable def protocolBlockGate (𝔈 : ECFamily t) (m : ℕ) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (B₁ : AncFrame F z) (Bs : ∀ n, BlockFrame F (n + 1))
    {V : Matrix.unitaryGroup (Fin k → F2) ℂ} (hV : V ∈ Clifford.hierarchy (Fin k) 3)
    (hVC : V ∉ _root_.Clifford (Fin k)) {r : ℕ} [NeZero r] {Bm : BlockFrame F r}
    (B : AncFrame Bm.Fm Bm.zm) {U : Matrix.unitaryGroup (Fin r × Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin r × Fin k) 3) : FTProtocol S.codeSpace t (Fin k → F2) :=
  { protocolGate F z hMin hd 𝔈 m hf B₁ Bs hV hVC with
    Gate := (Σ n : ℕ, _root_.Clifford (Fin (n + 1) × Fin k)) ⊕ Unit
    arity := fun g => match g with
      | Sum.inl g => g.1 + 1
      | Sum.inr _ => r
    gateLogical := fun g => match g with
      | Sum.inl g => cliffordBlocks g.2
      | Sum.inr _ => (U : Matrix (Fin r × Fin k → F2) (Fin r × Fin k → F2) ℂ).submatrix
          (qubitBlocks (Fin r) (Fin k)).symm (qubitBlocks (Fin r) (Fin k)).symm
    gate := fun g => match g with
      | Sum.inl g => cliffordBlockGadget (Bs g.1) g.2 t
      | Sum.inr _ => blockGateGadget 𝔈 B hd hU
    gate_ft := fun g b => match g, b with
      | Sum.inl g, b => cliffordBlockGadget_isFTBlockGate z hMin hd (Bs g.1) g.2 b
      | Sum.inr _, b => blockGateGadget_isFTBlockGate z hMin hd 𝔈 B hU b
    universal := isUniversal_cliffordBlocks
      (fun n C => ⟨Sum.inl ⟨n, C⟩, Function.Embedding.refl _, (applyOnBlocks_refl _).symm⟩) hVC
      ⟨Sum.inr (), rfl⟩ }

end Protocol

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂` on the logical qubits of `r` blocks**:
let `S` be a stabilizer code with `k ≥ 1` logical qubits and distance at least `2 t + 1`, `U` a gate
on the logical qubits of `r ≥ 1` blocks of the third level of the Clifford hierarchy that is not a
Clifford gate, for example the Toffoli gate on three blocks with one logical qubit, `𝔈` a family
of fault-tolerant error-correction gadgets, and `m` a number of time steps. There is a
universal fault-tolerant protocol for `S` whose gates on several blocks are the Clifford gates and
the gate `U`, teleported through the ancilla `(I ⊗ Ū)|Φ̄⟩` of `2 r` blocks prepared by the
deterministic clause of Lemma 13.5. On `N ≥ r` blocks these gates alone are universal: their
products approximate every unitary on the logical qubits of the `N` blocks to any accuracy. On
`N < r` blocks the gate `U` cannot be applied; the protocol has the gate `T` on the first logical
qubit of a block for them. -/
theorem exists_protocol_blockGate (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) {r : ℕ} [NeZero r]
    {U : Matrix.unitaryGroup (Fin r × Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin r × Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin r × Fin k)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (B₁ : AncFrame F z) (Bs : ∀ n, BlockFrame F (n + 1)) (Bm : BlockFrame F r)
      (B : AncFrame Bm.Fm Bm.zm) (P : FTProtocol S.codeSpace t (Fin k → F2)) (g : P.Gate)
      (hg : P.arity g = r),
        P = protocolBlockGate F z hMin hd 𝔈 m hf B₁ Bs (Clifford.tGate_mem_hierarchy_three 0)
          (Clifford.tGate_notMem_clifford 0) B hU ∧
        P.dec = F.toIdealDecoder z hMin hd ∧ P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        (∀ σ τ, P.gateLogical g σ τ = (U : Matrix (Fin r × Fin k → F2) (Fin r × Fin k → F2) ℂ)
          (fun p => σ (Fin.cast hg.symm p.1) p.2) (fun p => τ (Fin.cast hg.symm p.1) p.2)) ∧
        ∀ N, r ≤ N → ∀ W ∈ Matrix.unitaryGroup (Fin N → Fin k → F2) ℂ, ∀ ε : ℝ, 0 < ε →
          ∃ V ∈ Submonoid.closure {M | ∃ (g : P.Gate) (f : Fin (P.arity g) ↪ Fin N),
            M = applyOnBlocks f (P.gateLogical g)}, ‖V - W‖ < ε := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨B₁⟩ := nonempty_ancFrame F z
  choose Bs _ using fun n => exists_true_iff_nonempty.2 (nonempty_blockFrame F (n + 1))
  obtain ⟨Bm⟩ := nonempty_blockFrame F r
  obtain ⟨B⟩ := nonempty_ancFrame Bm.Fm Bm.zm
  refine ⟨hι, F, z, hMin, f, hf, B₁, Bs, Bm, B, protocolBlockGate F z hMin hd 𝔈 m hf B₁ Bs
    (Clifford.tGate_mem_hierarchy_three 0) (Clifford.tGate_notMem_clifford 0) B hU, Sum.inr (),
    rfl, rfl, rfl, rfl, rfl, fun σ τ => rfl, fun N hN W hW ε hε => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := NeZero.pos r; omega)
  have key : ∀ (P : FTProtocol S.codeSpace t (Fin k → F2)) (g : P.Gate)
      (e : Fin (P.arity g) ↪ Fin (n + 1)), applyOnBlocks e (P.gateLogical g) ∈
        Submonoid.closure {M | ∃ (g : P.Gate) (f : Fin (P.arity g) ↪ Fin (n + 1)),
          M = applyOnBlocks f (P.gateLogical g)} :=
    fun P g e => Submonoid.subset_closure ⟨g, e, rfl⟩
  have hU' := key (protocolBlockGate F z hMin hd 𝔈 m hf B₁ Bs
    (Clifford.tGate_mem_hierarchy_three 0) (Clifford.tGate_notMem_clifford 0) B hU) (Sum.inr ())
    (Fin.castLEEmb hN)
  refine exists_mem_submonoid_blocks (fun C hC => ?_) (e := Prod.map (Fin.castLEEmb hN) id)
    ((Fin.castLEEmb hN).injective.prodMap Function.injective_id) hUC
    ((congrArg (· ∈ _) (embMat_blocks (Fin.castLEEmb hN) _)).mpr hU') hW hε
  have h := key (protocolBlockGate F z hMin hd 𝔈 m hf B₁ Bs
    (Clifford.tGate_mem_hierarchy_three 0) (Clifford.tGate_notMem_clifford 0) B hU)
    (Sum.inl ⟨n, ⟨C, hC⟩⟩) (Function.Embedding.refl _)
  exact (congrArg (· ∈ _) (applyOnBlocks_refl (cliffordBlocks ⟨C, hC⟩))).mp h

/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂` on the logical qubits of `r` blocks, for
the code of `r` blocks**: this code has `r k` logical qubits, those of the blocks, and a universal
fault-tolerant protocol whose only gate that is not a Clifford gate is `U`. The error correction,
the storage and the preparations are as in `exists_protocol_gate`. -/
theorem exists_protocol_gate_blockPower (S : StabCode ι) {k : ℕ} [NeZero k]
    (hk : S.numLogical = k) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) {r : ℕ}
    [NeZero r] {U : Matrix.unitaryGroup (Fin r × Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin r × Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin r × Fin k)) :
    ∃ (_ : Nonempty ι) (L : S.LogicalFrame (Fin k))
      (F : (S.blockPower (Fin r)).Frame (Fin (r * k)) (Fin (S.blockPower (Fin r)).rank))
      (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (B : AncFrame F z)
      (P : FTProtocol (S.blockPower (Fin r)).codeSpace t (Fin (r * k) → F2)) (g : P.Gate₁),
        F.toLogicalFrame = (L.blockPower (Fin r)).reindex finProdFinEquiv ∧
        P.dec = F.toIdealDecoder z hMin (distGE_blockPower hd r) ∧
        P.ec = 𝔈.gadget (S.blockPower (Fin r)) ∧ P.storage = waitGadget (Fin r × ι) m ∧
        (∀ g', g' ≠ g → ∃ C : _root_.Clifford (Fin (r * k)), P.gate₁Logical g' =
          ((C : Matrix.unitaryGroup (Fin (r * k) → F2) ℂ) :
            Matrix (Fin (r * k) → F2) (Fin (r * k) → F2) ℂ)) ∧
        P.gate₁Logical g = embMat finProdFinEquiv
          (U : Matrix (Fin r × Fin k → F2) (Fin r × Fin k → F2) ℂ) ∧
        P.gate₁ g = ⟨ECUBranch 𝔈 B (distGE_blockPower hd r)
          (Clifford.embU_mem_hierarchy_three finProdFinEquiv.injective hU),
          fun b => b.2.op, ECUBranch.faults⟩ := by
  have hι := nonempty_of_numLogical S hk
  have : NeZero (r * k) := ⟨Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne k)⟩
  obtain ⟨F₀, -⟩ := exists_frame_fin S hk
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis (S.blockPower (Fin r))
  obtain ⟨F, hF, -, hMin⟩ := StabCode.exists_frame hM
    ((F₀.toLogicalFrame.blockPower (Fin r)).reindex finProdFinEquiv)
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨B⟩ := nonempty_ancFrame F z
  choose Bs _ using fun n => exists_true_iff_nonempty.2 (nonempty_blockFrame F (n + 1))
  refine ⟨hι, F₀.toLogicalFrame, F, z, hMin, B, protocolGate F z hMin (distGE_blockPower hd r) 𝔈 m
    hf B Bs (Clifford.embU_mem_hierarchy_three finProdFinEquiv.injective hU)
    ((Clifford.embU_mem_clifford_iff finProdFinEquiv.injective).not.2 hUC), Sum.inr (), hF, rfl,
    rfl, rfl, fun g' hg' => ?_, rfl, rfl⟩
  match g', hg' with
  | Sum.inl C, _ => exact ⟨C, rfl⟩
  | Sum.inr (), h => exact absurd rfl h

end Existence

end StabProtocol.Multi.Magic133.Det
