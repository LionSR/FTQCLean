/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PreparedAncillaGadgets
import FTQCLean.FT.Gadget.StabilizerCode.StabProtocol

/-!
# Theorem 13.3 with the ancillas prepared by gadgets

`FTQCLean.FT.Gadget.StabilizerCode.StabProtocol` assembles a universal fault-tolerant protocol
(Definition 10.5) for every stabilizer code from gadgets whose encoded ancillas are ideal states
followed by a fault location on each qubit. Here the same protocol is assembled from the gadgets
of `FTQCLean.FT.Gadget.PreparedAncillaGadgets`, whose ancillas are produced inside the gadget by the
Shor preparation circuit of Theorem 13.1, the faults of the preparation being counted with
those of the gadget:

* the preparation of `|0̄ ⋯ 0̄⟩` is the Shor preparation of this stabilizer state
  (`ShorZeroBranch.isFTPrep`);
* the logical `H_j` and `CNOT` inside a block, and the `CNOT` between two blocks, are teleported
  through Shor-prepared ancillas (Theorem 13.2);
* error correction is Knill error correction with a Shor-prepared Bell pair;
* the logical `T_j` is teleported through a magic ancilla, and its Clifford correction through
  a Shor-prepared ancilla;
* the measurement is the repeated cat-state measurement of the `Z̄_j` of Lemma 13.5, as in
  `StabProtocol.Multi`.

## What remains idealised

* The cat states of the Shor preparation circuits are ideal cat states followed by a fault
  location on each cat qubit.
* The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` is not prepared by a gadget: a branch of the `T_j` gadget
  starts from the ideal magic ancilla hit by an arbitrary Pauli error `E`, and the weight of `E`
  is counted among the faults of the branch. Its preparation by Lemma 13.5 is not part of the
  protocol.
* The cat states of the measurement gadget are arbitrary states passing the cat filter, as in
  `StabProtocol.Multi.MeasBranch`.
* The storage location is a single layer of single-qubit faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.5, Theorems 13.1, 13.2 and 13.3, Lemma 13.5, Protocol 13.1, Section 12.4.1.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi

namespace ShorPrepared

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT

/-! ### Kraus branches of a circuit with locations -/

section Branch

variable {Q L W : Type*} [Fintype Q] [DecidableEq Q] [AddCommMonoid W] [Module ℂ W]

/-- **A Kraus branch of a circuit with locations**: a fault path and fault operators on it. -/
structure KBranch (G : LocGadget Q L W) where
  /-- The fault path. -/
  Φ : Finset L
  /-- The fault operators. -/
  N : L → Matrix (Q → F2) (Q → F2) ℂ
  isFault : G.IsFaultFamily Φ N

/-- The Kraus operator of a branch. -/
def KBranch.op {G : LocGadget Q L W} (b : KBranch G) : W :=
  G.krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- Every circuit with locations has the fault-free branch. -/
instance (G : LocGadget Q L W) : Nonempty (KBranch G) :=
  ⟨⟨∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩

end Branch

/-! ### The gadgets -/

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ}

/-- The classical data of a teleportation gadget with a Shor-prepared ancilla on the qubits `ι`:
the cat records and the initial state of the preparation, and the Bell record. -/
structure TeleRec (ι : Type) where
  /-- The cat records of the Shor preparation. -/
  ρ : ℕ → ℕ → Fin 2 × ι → F2
  /-- The initial state of the two ancilla blocks. -/
  ψ₀ : (Fin 2 × ι → F2) → ℂ
  /-- The record of the transversal Bell measurement. -/
  mx : ι → F2
  /-- The record of the transversal Bell measurement. -/
  mz : ι → F2

/-- The data of the `T` gadget: the Pauli error of the magic ancilla, the Bell record of the
teleportation through it, and the data of the teleported Clifford correction. -/
structure MagicRec (ι : Type) [Fintype ι] where
  /-- The Pauli error of the magic ancilla. -/
  E : Pauli (Fin 2 × ι)
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : TeleRec ι

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The encoded state `|0̄ ⋯ 0̄⟩` of a frame. -/
noncomputable abbrev zeroBar (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) :
    (ι → F2) → ℂ :=
  F.encoderMatrix z *ᵥ Pi.single 0 1

/-- **A Kraus branch of the Shor preparation of `|0̄ ⋯ 0̄⟩`** (Theorem 13.1): the cat records,
the initial state, a fault path and fault operators on it. -/
abbrev ShorZeroBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ) :=
  Σ r : (ℕ → ℕ → ι → F2) × ((ι → F2) → ℂ), KBranch (shorStatePrep (zeroBar F z) t r.1 r.2)

/-- **A Kraus branch of the teleportation gadget of a logical Clifford gate of one block with a
Shor-prepared ancilla** (Theorem 13.2). -/
abbrev ShorCliffBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (C : _root_.Clifford (Fin k)) (t : ℕ) :=
  Σ r : TeleRec ι, KBranch (shorCliff F z C t r.ρ r.ψ₀ r.mx r.mz)

/-- **A Kraus branch of Knill error correction with a Shor-prepared Bell pair.** -/
abbrev ShorKnillBranch (S : StabCode ι) (t : ℕ) :=
  Σ r : TeleRec ι, KBranch (shorKnill S t r.ρ r.ψ₀ r.mx r.mz)

/-- The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the logical `T` gate on the logical qubit `j`. -/
noncomputable abbrev magicAnc (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (j : Fin k) : (Fin 2 × ι → F2) → ℂ :=
  cliffordAncState S (encodedGate F z (Clifford.tGate j))

/-- **A Kraus branch of the `T_j` gadget**: the ideal magic ancilla hit by the Pauli error `E`,
the teleportation through it, and the teleported Clifford correction with a Shor-prepared
ancilla (Protocol 13.1). -/
abbrev ShorTBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t : ℕ) :=
  Σ r : MagicRec ι, KBranch (shorMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (Pauli.toMatrix r.E *ᵥ magicAnc F z j) t r.corr.ρ r.corr.ψ₀ r.mx r.mz r.corr.mx r.corr.mz)

variable {κ' : Type}

/-- **A Kraus branch of the teleported `CNOT` between two blocks with a Shor-prepared ancilla**
(Figure 13.5): the two blocks are one block of the code of two blocks. -/
abbrev ShorCXBranch (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (j j' : Fin k) (t : ℕ) :=
  Σ r : TeleRec (Fin 2 × ι), KBranch (shorCliff F₂ z₂ (crossCNOT j j') t r.ρ r.ψ₀ r.mx r.mz)

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
  {t : ℕ} (hd : S.DistGE (2 * t + 1))

omit [Fintype κ] [DecidableEq κ] in
/-- The encoded state `|0̄ ⋯ 0̄⟩` is nonzero, the encoder being an isometry. -/
theorem zeroBar_ne_zero : zeroBar F z ≠ 0 := by
  intro h
  have h1 := congrArg ((F.encoderMatrix z)ᴴ *ᵥ ·) h
  simp only [zeroBar, Matrix.mulVec_mulVec,
    F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  simpa using congrFun h1 0

omit [Fintype κ] [DecidableEq κ] in
/-- The stabilizer of the encoded state `|0̄ ⋯ 0̄⟩` is the stabilizer of a state: it is generated
by the stabilizer of the code and the logical operators `Z̄_j`. -/
theorem isStateHat_stateStab_zeroBar : IsStateHat (stateStab (zeroBar F z)).hat := by
  classical
  set T := (stateStab (zeroBar F z)).hat
  have hζ : zeroBar F z = z.vec := by
    rw [zeroBar, F.toLogicalFrame.encoderMatrix_mulVec_single z 0, GenPauli.ofX_zero, map_one,
      map_one, Matrix.one_mulVec]
  have hζ0 : zeroBar F z ≠ 0 := zeroBar_ne_zero F z
  obtain ⟨M, hM⟩ := S.exists_isBasis
  have hzbar_ind : LinearIndependent F2 (fun j => (F.toLogicalFrame.zbar j).toSymp) :=
    (F.toLogicalFrame.isSymplecticFamily.linearIndependent Symp.form_isAlt).comp Sum.inr
      Sum.inr_injective
  have hli : LinearIndependent F2
      (Sum.elim (fun i => (M i).toSymp) (fun j => (F.toLogicalFrame.zbar j).toSymp)) := by
    have hMi := hM.isIndependent
    rw [GenPauli.isIndependent_iff] at hMi
    refine hMi.sum_type hzbar_ind (Submodule.disjoint_def.2 fun y hyS hyZ => ?_)
    rw [← hM.isGeneratedBy.hat_eq] at hyS
    refine LinearMap.BilinForm.eq_zero_of_mem_span_of_biorthogonal
      (fun j => Symp.form.flip (F.toLogicalFrame.xbar j).toSymp) (fun i j => ?_) hyZ fun i => ?_
    · change Symp.form (F.toLogicalFrame.zbar j).toSymp (F.toLogicalFrame.xbar i).toSymp =
        if i = j then 1 else 0
      simp only [F.toLogicalFrame.isSymplecticFamily.apply_z_x j i, eq_comm]
    · exact StabCode.mem_normalizer_iff_toSymp.1 (F.toLogicalFrame.xbar_mem i) y hyS
  have hle : Submodule.span F2
      (Set.range (Sum.elim (fun i => (M i).toSymp)
        (fun j => (F.toLogicalFrame.zbar j).toSymp))) ≤ T := by
    rw [Submodule.span_le]
    rintro _ ⟨i | j, rfl⟩
    · refine StabCode.toSymp_mem_hat ((mem_stateStab hζ0).2 ?_)
      rw [hζ]
      exact StabCode.mem_codeSpace.1 z.mem_codeSpace _ (hM.isGeneratedBy.mem i)
    · refine StabCode.toSymp_mem_hat ((mem_stateStab hζ0).2 ?_)
      rw [hζ]
      exact z.zbar_mulVec j
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, F.toLogicalFrame.card_eq,
    S.rank_add_numLogical] at hdim
  have hTd : T ≤ Symp.dual T := StabCode.hat_le_dual _
  have hsum := Symp.finrank_add_finrank_dual T
  have heq : T = Symp.dual T := Submodule.eq_of_le_of_finrank_le hTd (by omega)
  exact ⟨hTd, heq.symm.le⟩

/-- **The Shor preparation of `|0̄ ⋯ 0̄⟩` is a fault-tolerant preparation** (Theorem 13.1,
Definition 10.12): with `#Φ` faults it satisfies the PPP and the PCP for the logical state
`|0 ⋯ 0⟩`. -/
theorem ShorZeroBranch.isFTPrep (b : ShorZeroBranch F z t) :
    (F.toIdealDecoder z hMin hd).IsFTPrep (Pi.single 0 1) b.2.op b.2.Φ.card := by
  refine (Gadget.isPrep_iff_isFTPrep F z hMin hd).mp
    (shorStatePrep_isPrep F z hMin hd (zeroBar_ne_zero F z) (isStateHat_stateStab_zeroBar F z)
      b.1.1 b.1.2 (A := fun _ => Unit) (fun _ => b.2.isFault) _)

/-- **A teleported Clifford gate of a block with a Shor-prepared ancilla is fault-tolerant**
(Theorem 13.2). -/
theorem ShorCliffBranch.isFTGate {C : _root_.Clifford (Fin k)} (b : ShorCliffBranch F z C t) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)
      b.2.op b.2.Φ.card :=
  shorTele_clifford_isFTGate S hd F z hMin C b.1.ρ b.1.ψ₀ b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-- **Knill error correction with a Shor-prepared Bell pair is fault-tolerant.** -/
theorem ShorKnillBranch.isFTEC (b : ShorKnillBranch S t) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.2.op b.2.Φ.card :=
  shorKnill_isFTEC S hd F z hMin b.1.ρ b.1.ψ₀ b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-- **The `T_j` gadget is fault-tolerant, the weight of the Pauli error of the magic ancilla
being counted among the faults** (Protocol 13.1). -/
theorem ShorTBranch.isFTGate {j : Fin k} (b : ShorTBranch F z j t) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op
      (b.1.E.weight + b.2.Φ.card) :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (shorMagic_hilbert_isGa S hd F z hMin (Clifford.tGate_mem_hierarchy_three j)
      (toMatrix_mulVec_mem_nearSpace le_rfl _) b.1.corr.ρ b.1.corr.ψ₀ b.1.mx b.1.mz
      b.1.corr.mx b.1.corr.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _)

/-- **The teleported `CNOT` between two blocks with a Shor-prepared ancilla is a fault-tolerant
two-block gate** (Figure 13.5, Definitions 10.10–10.11 per block). -/
theorem ShorCXBranch.isFTBlockGate [Finite κ']
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
    {j j' : Fin k} (b : ShorCXBranch F₂ z₂ j j' t) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (B := Fin 2) (crossCNOTBlocks j j')
      (b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm)
      b.2.Φ.card :=
  shorTele_blocks_isFTBlockGate S hd 2 F z hMin F₂ z₂ hMin₂ hF₂ (crossCNOT j j') b.1.ρ b.1.ψ₀
    b.1.mx b.1.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _

/-! ### The protocol -/

variable [NeZero k] {f : Fin k → F2}

/-- **Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block, with the
ancillas prepared by gadgets** (Definition 10.5). The preparation of `|0̄ ⋯ 0̄⟩` is its Shor
preparation (Theorem 13.1); the logical `H_j` and `CNOT_{j j'}` inside a block and the `CNOT`
between two blocks are teleported through Shor-prepared ancillas (Theorem 13.2); error
correction is Knill error correction with a Shor-prepared Bell pair; `T_j` is teleported
through a magic ancilla with a Shor-prepared Clifford correction; the measurement is the
sequential Lemma 13.5 measurement of the `Z̄_j`.

What remains idealised: the cat states of the Shor preparations are ideal cat states followed by
a fault location on each cat qubit; the magic ancilla of `T_j` is the ideal state hit by an
arbitrary Pauli error whose weight is counted among the faults; the cat states of the
measurement gadget are arbitrary states passing the cat filter. -/
noncomputable def protocol [Finite κ'] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)) :
    FTProtocol S.codeSpace t (Fin k → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single 0 1
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨ShorZeroBranch F z t, fun b => b.2.op, fun b => b.2.Φ.card⟩
  prep_ft b := b.isFTPrep F z hMin hd
  Outcome := Fin k → F2
  measProj o := Matrix.single o o 1
  measProj_isHermitian o := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self o := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := Matrix.sum_single_one
  Residual := ι → F2
  meas := ⟨SeqBranch S, SeqBranch.outcome t f, SeqBranch.op k t (zWs F),
    SeqBranch.faults k t⟩
  meas_ft b := SeqBranch.isFTMeas F z hMin hd hf b
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨ShorCliffBranch F z (hadC j) t, fun b => b.2.op, fun b => b.2.Φ.card⟩
    | Sum.inr (Sum.inl j) => ⟨ShorTBranch F z j t, fun b => b.2.op,
        fun b => b.1.E.weight + b.2.Φ.card⟩
    | Sum.inr (Sum.inr p) => ⟨ShorCliffBranch F z (cnotC p) t, fun b => b.2.op,
        fun b => b.2.Φ.card⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => ShorCliffBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inl _), b => ShorTBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inr _), b => ShorCliffBranch.isFTGate F z hMin hd b
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨ShorCXBranch F₂ z₂ g.1 g.2 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    fun b => b.2.Φ.card⟩
  gate_ft _ b := ShorCXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ b
  universal := isUniversal_blocks
  storage := ⟨ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1),
    ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨ShorKnillBranch S t, fun b => b.2.op, fun b => b.2.Φ.card⟩
  ec_ft b := ShorKnillBranch.isFTEC F z hMin hd b
  switch := none

end Gadgets

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every gadget with a prepared ancilla has a branch**: the fault-free branches, with zero
records and the undamaged magic ancilla. -/
theorem nonempty_branches (S : StabCode ι) {k : ℕ} {κ κ' : Type}
    (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (t : ℕ) (C : _root_.Clifford (Fin k)) (j j' : Fin k) :
    Nonempty (ShorZeroBranch F z t) ∧ Nonempty (ShorCliffBranch F z C t) ∧
      Nonempty (ShorKnillBranch S t) ∧ Nonempty (ShorTBranch F z j t) ∧
        Nonempty (ShorCXBranch F₂ z₂ j j' t) :=
  ⟨⟨⟨(0, 0), Classical.arbitrary _⟩⟩, ⟨⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩⟩, ⟨⟨⟨1, 0, 0, ⟨0, 0, 0, 0⟩⟩, Classical.arbitrary _⟩⟩,
    ⟨⟨⟨0, 0, 0, 0⟩, Classical.arbitrary _⟩⟩⟩

/-- **Theorem 13.3 with Shor-prepared ancillas, ideal cat states and a Pauli-damaged magic
ancilla, for every stabilizer code with `k ≥ 1` logical qubits**: for a code of distance at
least `2 t + 1`, a frame of least weight, the signs of its `Z̄_j`, a frame of least weight of two
blocks extending it and encoded zero states exist, so the protocol `protocol` is defined; the
faults of a branch of its `T_j` gadget are the weight of the Pauli error of the magic ancilla
plus the faulty locations. -/
theorem exists_protocol_idealCat_pauliMagic (S : StabCode ι) {k : ℕ} [NeZero k]
    (hk : S.numLogical = k) {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
      (f : Fin k → F2) (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) (Fin (S.blockPower (Fin 2)).rank))
      (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
      (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)),
        ∀ j : Fin k, ((protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂).gate₁ (Sum.inr (Sum.inl j))) =
          ⟨ShorTBranch F z j t, fun b => b.2.op, fun b => b.1.E.weight + b.2.Φ.card⟩ := by
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  exact ⟨F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂, fun _ => rfl⟩

end Existence

end ShorPrepared

end StabProtocol.Multi
