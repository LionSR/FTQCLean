/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TeleportedClifford.AnyUBlocks

/-!
# Theorem 13.3 with a gate of the third level on several blocks as the only non-Clifford gate

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.2.3): the
gates of the protocol are the Clifford gates and one gate `U ∈ C₃ ∖ C₂`, for example the Toffoli
gate. Here `U` acts on the logical qubits of `r` blocks of the code, and no other gate that is not
a Clifford gate is used. By Theorem 6.9 the gates are universal on every number `N ≥ r` of blocks,
the numbers of blocks to which `U` can be applied. A gate on any `n` logical qubits, of one or of
several blocks, is a gate on all logical qubits of the blocks that is the identity on the other
qubits. So the theorem holds for every gate `U ∈ C₃ ∖ C₂` and every stabilizer code with at least
one logical qubit.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.protocolOnlyBlockGate`: the protocol.

## Main statements

* `StabProtocol.Multi.Magic133.Det.exists_protocol_only_blockGate`: Theorem 13.3 for every gate
  `U ∈ C₃ ∖ C₂` on the logical qubits of `r` blocks, for every fault-tolerant family of
  error-correction gadgets.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_only_gate`: **Theorem 13.3 for every gate
  `U ∈ C₃ ∖ C₂`** on any logical qubits of any number of blocks.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_toffoli`: the case of the Toffoli gate on three
  blocks of a code with one logical qubit.
-/

open Finset Matrix QCode CliffordCat CompilingEmbedded

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget

section Protocol

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ} [NeZero k]
  {κ : Type} [Fintype κ] [DecidableEq κ] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
  {t : ℕ} (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

open scoped Matrix.Norms.L2Operator in
/-- **The Clifford gates on any number of blocks and a gate `U` on `r` blocks that is not a Clifford
gate are universal on every number `N ≥ r` of blocks** (Theorem 6.9), in every set of gates that
contains all of them. -/
theorem isUniversalFrom_cliffordBlocks {lam : Type} [Fintype lam] [DecidableEq lam] {r : ℕ}
    [NeZero r] {G₁ G : Type*} {U₁ : G₁ → Matrix (lam → F2) (lam → F2) ℂ} {arity : G → ℕ}
    {Ug : ∀ g, Matrix (Fin (arity g) → lam → F2) (Fin (arity g) → lam → F2) ℂ}
    (hC : ∀ (n : ℕ) (C : _root_.Clifford (Fin (n + 1) × lam)), ∃ (g : G)
      (f : Fin (arity g) ↪ Fin (n + 1)), cliffordBlocks C = applyOnBlocks f (Ug g))
    {U : Matrix.unitaryGroup (Fin r × lam → F2) ℂ} (hU : U ∉ _root_.Clifford (Fin r × lam))
    (hUg : ∀ N (e : Fin r ↪ Fin N), ∃ (g : G) (f : Fin (arity g) ↪ Fin N),
      applyOnBlocks e ((U : Matrix (Fin r × lam → F2) (Fin r × lam → F2) ℂ).submatrix
        (qubitBlocks (Fin r) lam).symm (qubitBlocks (Fin r) lam).symm) = applyOnBlocks f (Ug g)) :
    IsUniversalFrom (L := lam → F2) r U₁ arity Ug := by
  intro N hN W ε hε
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by have := NeZero.pos r; omega)
  refine exists_mem_submonoid_blocks (fun C hC' => ?_) (e := Prod.map (Fin.castLEEmb hN) id)
    ((Fin.castLEEmb hN).injective.prodMap Function.injective_id) hU ?_ W.property.1 hε
  · obtain ⟨g, f, h⟩ := hC n ⟨C, hC'⟩
    exact Submonoid.subset_closure (Or.inr ⟨g, f, h⟩)
  · obtain ⟨g, f, h⟩ := hUg (n + 1) (Fin.castLEEmb hN)
    exact Submonoid.subset_closure (Or.inr ⟨g, f, (embMat_blocks (Fin.castLEEmb hN) _).trans h⟩)

/-- **The protocol of Theorem 13.3 whose only gate that is not a Clifford gate is a gate `U` on `r`
blocks** (Definition 10.5), for a stabilizer code with `k ≥ 1` logical qubits per block, a gate
`U ∈ C₃ ∖ C₂` on the logical qubits of `r ≥ 1` blocks, a fault-tolerant family `𝔈` of
error-correction gadgets and `m` time steps of storage. The gates are all Clifford gates of a
block, all Clifford gates on any number of blocks, and `U` (`Sum.inr ()`). -/
noncomputable def protocolOnlyBlockGate (𝔈 : ECFamily t) (m : ℕ) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (Bs : ∀ n, BlockFrame F (n + 1)) {r : ℕ} [NeZero r] {Bm : BlockFrame F r}
    (B : AncFrame Bm.Fm Bm.zm) {U : Matrix.unitaryGroup (Fin r × Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin r × Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin r × Fin k)) :
    FTProtocol S.codeSpace t (Fin k → F2) r where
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
  Gate₁ := _root_.Clifford (Fin k)
  gate₁Logical C := ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)
  gate₁ C := ⟨CliffBranch F z C t, fun b => b.2.op, CliffBranch.faults⟩
  gate₁_ft _ b := CliffBranch.isFTGate F z hMin hd b
  Gate := (Σ n : ℕ, _root_.Clifford (Fin (n + 1) × Fin k)) ⊕ Unit
  arity g := match g with
    | Sum.inl g => g.1 + 1
    | Sum.inr _ => r
  gateLogical g := match g with
    | Sum.inl g => cliffordBlocks g.2
    | Sum.inr _ => (U : Matrix (Fin r × Fin k → F2) (Fin r × Fin k → F2) ℂ).submatrix
        (qubitBlocks (Fin r) (Fin k)).symm (qubitBlocks (Fin r) (Fin k)).symm
  gate g := match g with
    | Sum.inl g => cliffordBlockGadget (Bs g.1) g.2 t
    | Sum.inr _ => blockGateGadget 𝔈 B hd hU
  gate_ft g b := match g, b with
    | Sum.inl g, b => cliffordBlockGadget_isFTBlockGate z hMin hd (Bs g.1) g.2 b
    | Sum.inr _, b => blockGateGadget_isFTBlockGate z hMin hd 𝔈 B hU b
  universal := isUniversalFrom_cliffordBlocks
    (fun n C => ⟨Sum.inl ⟨n, C⟩, Function.Embedding.refl _, (applyOnBlocks_refl _).symm⟩) hUC
    fun _ e => ⟨Sum.inr (), e, rfl⟩
  storage := waitGadget ι m
  storage_ft b := waitGadget_isFTGate F z hMin hd m b
  ec := 𝔈.gadget S
  ec_ft b := 𝔈.isFTEC F z hMin hd b
  switch := none

end Protocol

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂` on the logical qubits of `r` blocks**:
let `S` be a stabilizer code with `k ≥ 1` logical qubits and distance at least `2 t + 1`, `U` a gate
on the logical qubits of `r ≥ 1` blocks of the third level of the Clifford hierarchy that is not a
Clifford gate, `𝔈` a family of fault-tolerant error-correction gadgets, and `m` a number of time
steps. There is a fault-tolerant protocol for `S` (Definition 10.5) whose only gate that is not a
Clifford gate is `U`, teleported through the ancilla `(I ⊗ Ū)|Φ̄⟩` of `2 r` blocks prepared by the
deterministic clause of Lemma 13.5. Its gates are universal on every number `N ≥ r` of blocks. -/
theorem exists_protocol_only_blockGate (S : StabCode ι) {k : ℕ} [NeZero k]
    (hk : S.numLogical = k) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) {r : ℕ}
    [NeZero r] {U : Matrix.unitaryGroup (Fin r × Fin k → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy (Fin r × Fin k) 3) (hUC : U ∉ _root_.Clifford (Fin r × Fin k)) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (Bs : ∀ n, BlockFrame F (n + 1)) (Bm : BlockFrame F r) (B : AncFrame Bm.Fm Bm.zm)
      (P : FTProtocol S.codeSpace t (Fin k → F2) r) (g : P.Gate) (hg : P.arity g = r),
        P = protocolOnlyBlockGate F z hMin hd 𝔈 m hf Bs B hU hUC ∧
        P.dec = F.toIdealDecoder z hMin hd ∧ P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        IsUniversalFrom r P.gate₁Logical P.arity P.gateLogical ∧
        ∀ σ τ, P.gateLogical g σ τ = (U : Matrix (Fin r × Fin k → F2) (Fin r × Fin k → F2) ℂ)
          (fun p => σ (Fin.cast hg.symm p.1) p.2) (fun p => τ (Fin.cast hg.symm p.1) p.2) := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  choose Bs _ using fun n => exists_true_iff_nonempty.2 (nonempty_blockFrame F (n + 1))
  obtain ⟨Bm⟩ := nonempty_blockFrame F r
  obtain ⟨B⟩ := nonempty_ancFrame Bm.Fm Bm.zm
  exact ⟨hι, F, z, hMin, f, hf, Bs, Bm, B, protocolOnlyBlockGate F z hMin hd 𝔈 m hf Bs B hU hUC,
    Sum.inr (), rfl, rfl, rfl, rfl, rfl,
    (protocolOnlyBlockGate F z hMin hd 𝔈 m hf Bs B hU hUC).universal, fun _ _ => rfl⟩

/-- **Theorem 13.3 (Gottesman) for every gate `U ∈ C₃ ∖ C₂`** and every stabilizer code `S` with
`k ≥ 1` logical qubits and distance at least `2 t + 1`: let `U` be a gate on the qubits `q` of the
third level of the Clifford hierarchy that is not a Clifford gate. For every placement `e` of the
qubits `q` at logical qubits of `r` blocks, for example one qubit in each of `r = |q|` blocks, there
is a fault-tolerant protocol for `S` whose only gate that is not a Clifford gate is `U` at `e`, as
in `StabProtocol.Multi.Magic133.Det.exists_protocol_only_blockGate`. -/
theorem exists_protocol_only_gate (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) {q : Type} [Fintype q]
    [DecidableEq q] {U : Matrix.unitaryGroup (q → F2) ℂ} (hU : U ∈ Clifford.hierarchy q 3)
    (hUC : U ∉ _root_.Clifford q) {r : ℕ} [NeZero r] {e : q → Fin r × Fin k}
    (he : Function.Injective e) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (Bs : ∀ n, BlockFrame F (n + 1)) (Bm : BlockFrame F r) (B : AncFrame Bm.Fm Bm.zm)
      (P : FTProtocol S.codeSpace t (Fin k → F2) r) (g : P.Gate) (hg : P.arity g = r),
        P = protocolOnlyBlockGate F z hMin hd 𝔈 m hf Bs B
          (Clifford.embU_mem_hierarchy_three he hU)
          ((Clifford.embU_mem_clifford_iff he).not.2 hUC) ∧
        P.dec = F.toIdealDecoder z hMin hd ∧ P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        IsUniversalFrom r P.gate₁Logical P.arity P.gateLogical ∧
        ∀ σ τ, P.gateLogical g σ τ = embMat e (U : Matrix (q → F2) (q → F2) ℂ)
          (fun p => σ (Fin.cast hg.symm p.1) p.2) (fun p => τ (Fin.cast hg.symm p.1) p.2) :=
  exists_protocol_only_blockGate S hk hd 𝔈 m _ _

/-- **Theorem 13.3 (Gottesman) with the Toffoli gate**: a stabilizer code with one logical qubit and
distance at least `2 t + 1` has a fault-tolerant protocol whose only gate that is not a Clifford
gate is the Toffoli gate between the logical qubits of three blocks. Its gates are universal on
three or more blocks. -/
theorem exists_protocol_toffoli (S : StabCode ι) (hk : S.numLogical = 1) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) :
    ∃ (_ : Nonempty ι) (P : FTProtocol S.codeSpace t (Fin 1 → F2) 3) (g : P.Gate)
      (hg : P.arity g = 3),
      P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
      IsUniversalFrom 3 P.gate₁Logical P.arity P.gateLogical ∧
      ∀ σ τ, P.gateLogical g σ τ = Clifford.tof (0, 0) (1, 0) (2, 0)
        (fun p : Fin 3 × Fin 1 => σ (Fin.cast hg.symm p.1) p.2)
        (fun p => τ (Fin.cast hg.symm p.1) p.2) := by
  obtain ⟨hι, F, z, hMin, f, hf, Bs, Bm, B, P, g, hg, -, -, hec, hst, hu, hU⟩ :=
    exists_protocol_only_blockGate S hk hd 𝔈 m (r := 3)
      (Clifford.tof_mem_hierarchy_three (a := (0, 0)) (b := (1, 0)) (t := (2, 0))
        (by decide) (by decide) (by decide))
      (Clifford.tof_notMem_clifford (by decide) (by decide) (by decide))
  exact ⟨hι, P, g, hg, hec, hst, hu, hU⟩

end Existence

end StabProtocol.Multi.Magic133.Det
