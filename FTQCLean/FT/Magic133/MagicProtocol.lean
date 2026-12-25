/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic133.MagicDistill

/-!
# Theorem 13.3 with every ancilla prepared by a gadget

The universal fault-tolerant protocol of `StabProtocol.Multi.ShorPrepared.protocol` for every
stabilizer code with `k ≥ 1` logical qubits, with every ancilla prepared inside its gadget:

* the cat states of every Shor preparation are prepared and verified by the gadgets of Section
  12.1.3 (`VerifiedCatChain.VerCat`), their faults counted with those of the gadget;
* the magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget is distilled by Protocol 13.4, run in the
  stabilizer code of the magic ancilla with the gadgets of `Distill134.verKit`, and its faults are
  counted with those of the `T_j` gadget (`VerTBranch`).

**Scope restriction (magic ancilla by distillation, post-selection):** the magic ancilla is
prepared by Protocol 13.4 (Section 13.5) in the code of the magic ancilla, not by the measurement
of Lemma 13.5; a branch of the `T_j` gadget is a post-selected branch of the distillation (every
round accepted, `t` rounds), and the encoding of `|T⟩` in step 1 is modelled by its branches (the
fault-free branch outputs the encoded `|T⟩`, a branch with a fault outputs an arbitrary state
and is charged one fault). The storage location is a single layer of single-qubit faults, as in
`StabProtocol.Multi.ShorPrepared.protocol`. The restriction concerns `VerMagicRec`, `VerTBranch`
with `VerTBranch.faults` and `VerTBranch.isFTGate`, `protocol`, `exists_protocol_verified` and
`nonempty_ftProtocol_verified`, not `nonempty_of_numLogical`. Theorem 13.3 without it is
`Det.exists_protocol_only_gate`, where the magic ancilla is prepared by the measurement of
Lemma 13.5.

## Main statements

* `StabProtocol.Multi.Magic133.VerTBranch.isFTGate`: the `T_j` gadget with a distilled magic
  ancilla is fault-tolerant (Protocol 13.1).
* `StabProtocol.Multi.Magic133.exists_protocol_verified`: Theorem 13.3 for every stabilizer code
  with `k ≥ 1` logical qubits, every ancilla prepared by a gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Theorems 13.1, 13.2 and 13.3, Protocols 13.1 and 13.4,
Lemma 13.5, Section 12.1.3.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi.Magic133

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F : S.Frame (Fin k) κ}
  {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t : ℕ}

/-- The data of a branch of the `T_j` gadget: the branch of the distillation of the magic
ancilla, the Bell record of the teleportation through it, and the data of the teleported Clifford
correction. -/
structure VerMagicRec (md : MagicData F z j t) where
  /-- The branch of the distillation of the magic ancilla. -/
  dist : MagicPrepBranch md
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : VerTeleRec ι

/-- **A Kraus branch of the `T_j` gadget with every ancilla prepared by a gadget** (Protocol
13.1): the magic ancilla distilled by Protocol 13.4, the teleportation through it, and the
teleported Clifford correction with an ancilla prepared from verified cat states. -/
abbrev VerTBranch (md : MagicData F z j t) :=
  Σ r : VerMagicRec md, KBranch (verMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    r.dist.val.toTree.state t r.corr.r r.mx r.mz r.corr.mx r.corr.mz)

/-- The faults of a branch of the `T_j` gadget: those of the distillation, those of the
teleportations, and those of the cat verifications of the correction ancilla. -/
noncomputable def VerTBranch.faults {md : MagicData F z j t} (b : VerTBranch md) : ℕ :=
  b.1.dist.val.faults + b.2.Φ.card + b.1.corr.r.catFaults
    (stateStab (corrAnc F z (Clifford.tGate_mem_hierarchy_three j)
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) b.1.mx b.1.mz)) t

variable (F z) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

/-- **The `T_j` gadget with a distilled magic ancilla is fault-tolerant** (Protocol 13.1,
Definitions 10.10 and 10.11). With at most `t` faults in the distillation, its output is within
that many Pauli errors of the magic ancilla; with more, the claim is vacuous. -/
theorem VerTBranch.isFTGate (md : MagicData F z j t) (b : VerTBranch md) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op b.faults := by
  by_cases h : b.1.dist.val.faults ≤ t
  · exact (Gadget.isGa_iff_isFTGate F z hMin hd).mp
      (verMagic_hilbert_isGa S hd F z hMin (Clifford.tGate_mem_hierarchy_three j)
        (md.state_mem_nearSpace b.1.dist h) b.1.corr.r b.1.mx b.1.mz b.1.corr.mx b.1.corr.mz
        (A := fun _ => Unit) (fun _ => b.2.isFault) _)
  · have hgt : t < b.faults := by unfold VerTBranch.faults; omega
    exact ⟨fun _ hr => absurd hr (by omega), fun _ hr => absurd hr (by omega)⟩

variable {κ' : Type} [NeZero k]

/-- **Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block, with every
ancilla prepared by a gadget** (Definition 10.5). The gadgets are those of
`StabProtocol.Multi.ShorPrepared.protocol` with the cat states of every Shor preparation prepared
and verified by gadgets (Section 12.1.3): the preparation of `|0̄ ⋯ 0̄⟩` (Theorem 13.1), the
teleported `H_j`, `CNOT_{j j'}` and two-block `CNOT` (Theorem 13.2), Knill error correction, the
sequential measurement of the `Z̄_j` (Lemma 13.5), and `T_j` teleported through a magic ancilla
distilled by Protocol 13.4 with a teleported Clifford correction (Protocol 13.1).

**Scope restriction:** the magic ancilla is distilled with post-selection and step-1 leaves
modelled by their branches (see the module docstring); storage is one layer of single-qubit
faults. -/
noncomputable def protocol [Finite κ'] {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
    (md : ∀ j, MagicData F z j t) :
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
  sum_measProj := QCode.sum_single_self
  Residual := ι → F2
  meas := ⟨VerMeasBranch S t, VerMeasBranch.outcome f, VerMeasBranch.op k (zWs F),
    VerMeasBranch.faults k⟩
  meas_ft b := VerMeasBranch.isFTMeas F z hMin hd hf b
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨VerCliffBranch F z (hadC j) t, fun b => b.2.op, VerCliffBranch.faults⟩
    | Sum.inr (Sum.inl j) => ⟨VerTBranch (md j), fun b => b.2.op, VerTBranch.faults⟩
    | Sum.inr (Sum.inr p) => ⟨VerCliffBranch F z (cnotC p) t, fun b => b.2.op,
        VerCliffBranch.faults⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => VerCliffBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inl j), b => VerTBranch.isFTGate F z hMin hd (md j) b
    | Sum.inr (Sum.inr _), b => VerCliffBranch.isFTGate F z hMin hd b
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨VerCXBranch F₂ z₂ g.1 g.2 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    VerCXBranch.faults⟩
  gate_ft _ b := VerCXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ b
  universal := isUniversal_blocks
  storage := ⟨CSSProtocol.ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1),
    CSSProtocol.ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩
  ec_ft b := VerKnillBranch.isFTEC F z hMin hd b
  switch := none

end Gadgets

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A code with at least one logical qubit has at least one physical qubit. -/
theorem nonempty_of_numLogical (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k) :
    Nonempty ι := by
  have h := S.rank_add_numLogical
  rw [hk] at h
  exact Fintype.card_pos_iff.mp (by have := NeZero.pos k; omega)

/-- **Theorem 13.3 for every stabilizer code with `k ≥ 1` logical qubits, with every ancilla
prepared by a gadget** (Definition 10.5, Section 13.5): for a code of distance at least
`2 t + 1`, the frames, signs, encoded zero states and distillation data exist, so the protocol
`protocol` is defined; its preparation, error correction and `T_j` gadgets are the gadgets with
verified cat states and a distilled magic ancilla. The scope restrictions of `protocol` apply. -/
theorem exists_protocol_verified (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) (Fin (S.blockPower (Fin 2)).rank))
      (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
      (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
      (md : ∀ j, MagicData F z j t),
        (protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂ md).prep =
            ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩ ∧
          (protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂ md).ec =
            ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩ ∧
          ∀ j : Fin k, (protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂ md).gate₁ (Sum.inr (Sum.inl j)) =
            ⟨VerTBranch (md j), fun b => b.2.op, VerTBranch.faults⟩ := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  exact ⟨hι, F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂,
    fun j => Classical.choice (nonempty_magicData F z j hd), rfl, rfl, fun _ => rfl⟩

/-- **Theorem 13.3 for every stabilizer code with `k ≥ 1` logical qubits**: a universal
fault-tolerant protocol whose every ancilla is prepared by a gadget exists. -/
theorem nonempty_ftProtocol_verified (S : StabCode ι) {k : ℕ} [NeZero k]
    (hk : S.numLogical = k) {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    Nonempty (FTProtocol S.codeSpace t (Fin k → F2)) := by
  obtain ⟨_, F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂, md, -⟩ := exists_protocol_verified S hk hd
  exact ⟨protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂ md⟩

end Existence

end StabProtocol.Multi.Magic133
