/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.IteratedRounds

/-!
# Protocol 13.4 for the Steane code as a case of the protocol for a general code

`FTQCLean.FT.Gadget.StabilizerCode.DistillationStepsSteane` builds steps 2–7 of Protocol 13.4
(Gottesman, p. 239) from concrete Steane circuits: Knill EC, cat-state measurements and transversal
networks, each with arbitrary faults. This file shows that a Kraus branch of these circuits is a
round `Distill134.Round` of the protocol for a general code, with the same Kraus operator and the
same faults, and deduces the protocol for the Steane code, for one round and for any number of
rounds.

The transversal networks of the Steane circuits contain the Hadamards of steps 3 and 6–7, while a
general round has the Hadamards as separate gates. The faults of a network are moved to its
CNOT part: before the Hadamards in step 3, and conjugated by the Hadamards in steps 6–7. They stay
on the same positions, so the number of faults does not change.

## Main definitions

* `NetBranch.toPlusPrep`, `DecBranch.toDecode`, `RoundBranch.toRound`: step 3, steps 6–7 and a
  whole round of the Steane circuits as gadgets of the general protocol.
* `SteaneTree`: the distillation trees of the Steane code; `SteaneTree.toTree`: such a tree as a
  tree of rounds for a general code.

## Main statements

* `RoundBranch.toRound_op`, `RoundBranch.toRound_blockFaults`, `RoundBranch.toRound_outFaults`,
  `RoundBranch.toRound_accepted`: the round has the same Kraus operator and the same faults, and it
  is accepted.
* `RoundBranch.isFTPrep` (and `RoundBranch.isFTPrep_of_total`, `RoundBranch.isFTPrep_of_enc`):
  **Protocol 13.4, steps 2–7, all concrete**, for an arbitrary step-1 state whose ideal decoding
  has at most two bad magic states. The budgets are per block: on each block `j`, the faults of
  step 3, of the EC of step 2, of slot `j` and of the decoder's EC on block `j` are at most one; the
  decoder's own faults (all ECs, network, measurements) are at most one. This includes the book's
  "one fault anywhere in steps 2 or later" and allows, e.g., one fault in every slot.
* `RoundBranch.isFTPrep_iterate`: **step 8, one iteration**: if every input block except at most
  two is the output of a fault-tolerant preparation of `|T̄⟩` (for instance a previous round),
  another round is a fault-tolerant preparation of `|T̄⟩`.
* `DistTree.isFTPrep`: **step 8, any number of rounds**: a tree of rounds over noisy step-1 states
  is a fault-tolerant preparation of `|T̄⟩` whenever each round is within its budget and has at most
  two children that are not good.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Protocol 13.4 (p. 239), Lemma 13.5, Section 13.5.1, Section 11.3.
-/

open Finset Matrix

namespace DistillSteps

open QCode DistillGadget Distillation DistillationHilbert MagicTwirl GateTeleportation
open SteaneFTProtocol SteaneMagicT HilbertStrip.CodeSim PauliFrame CliffordCat

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}

/-! ### The Hadamards as gates on single blocks -/

/-- The transversal Hadamard on the block `a` when `a ∈ S`, and the identity otherwise. -/
noncomputable def hadBlock (S : Finset Q15) (a : Q15) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  FT.transversal1 fun _ => if a ∈ S then hadOne else 1

/-- The Hadamards on all blocks of `S`, block by block and position by position. -/
theorem piKron_hadBlock (S : Finset Q15) :
    Matrix.piKron (hadBlock S) =
      QCode.transversalOp (X := fun _ : Fin 7 => F2) fun _ => hadPos S :=
  QCode.piKron_piKron_eq_transversalOp (X := fun _ : Fin 7 => F2)
    fun a _ => if a ∈ S then hadOne else 1

theorem hadPos_mul_conjTranspose (S : Finset Q15) : hadPos S * (hadPos S)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_unitaryGroup_iff'.2 (hadPos_unitary S))

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

include hZ hX in
/-- The transversal Hadamard of the Steane code is a fault-tolerant logical Hadamard. -/
theorem hadBlock_isFTGate (S : Finset Q15) (a : Q15) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTGate (if a ∈ S then hL else 1)
      (hadBlock S a) 0 := by
  have h := F.transversal1_isFTGate z hMin steane_distGE
    (u := fun _ => if a ∈ S then hadOne else 1) (U := if a ∈ S then hL else 1)
    (fun _ => by split_ifs; exacts [hadOne_unitary, one_mem _])
    (by
      split_ifs
      · exact hU_hadOne hZ hX
      · rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one])
    (one_mem_siteErrors 0)
  rwa [Matrix.one_mul] at h

/-! ### Step 3 -/

/-- **Step 3 of the Steane circuits as step 3 of the general protocol**: the preparations of
`|0̄⟩`, Hadamards without faults, and the CNOT network with the faults of the network. -/
noncomputable def NetBranch.toPlusPrep (b : NetBranch) :
    Distill134.PlusPrep (F.toIdealDecoder z hMin steane_distGE) where
  zero a := (b.zero a).state
  sZero a := (b.zero a).faults
  isFT_zero a := (b.zero a).isFTPrep hZ hX
  had := hadBlock infoSet
  sHad _ := 0
  isFT_had := hadBlock_isFTGate hZ hX infoSet
  net := QCode.transversalOp (X := fun _ : Fin 7 => F2) fun i => b.Fo i * permMat Amat F2
  sNet := b.s
  isFT_net := (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (fun _ => permMat_unitary Amat_mul_self)
    (transversalOp_permMat_mul_blockEnc hZ hX Amat_mul_self Amat_mul_self) b.hΦ b.hF

theorem NetBranch.toPlusPrep_state (b : NetBranch) :
    (b.toPlusPrep (z := z) (hMin := hMin) hZ hX).state = b.state := by
  change QCode.transversalOp (X := fun _ : Fin 7 => F2) (fun i => b.Fo i * permMat Amat F2) *ᵥ
    blockVec (fun a => hadBlock infoSet a *ᵥ (b.zero a).state) = b.state
  rw [← QCode.piKron_mulVec_blockVec, piKron_hadBlock, Matrix.mulVec_mulVec,
    QCode.transversalOp_mul, NetBranch.state]
  simp only [Matrix.mul_assoc]

theorem NetBranch.toPlusPrep_faults (b : NetBranch) :
    (b.toPlusPrep (z := z) (hMin := hMin) hZ hX).faults = b.faults :=
  rfl

/-! ### Steps 6–7 -/

/-- **Steps 6–7 of the Steane circuits as steps 6–7 of the general protocol**: Knill EC, the CNOT
network with the faults of the network conjugated by the Hadamards, Hadamards without faults, and
the cat-state measurements. -/
noncomputable def DecBranch.toDecode (b : DecBranch) :
    Distill134.Decode (F.toIdealDecoder z hMin steane_distGE) (Fin 7 → F2) where
  ec a := (b.ec a).op
  sEC a := (b.ec a).Φ.card
  isFT_ec a := (b.ec a).isFTEC
  net := QCode.transversalOp (X := fun _ : Fin 7 => F2)
    fun i => (hadPos hSet)ᴴ * b.Fo i * hadPos hSet * permMat Dmat F2
  sNet := b.s
  isFT_net := (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (fun _ => permMat_unitary Dinv_mul_Dmat)
    (transversalOp_permMat_mul_blockEnc hZ hX Dinv_mul_Dmat Dmat_mul_Dinv) b.hΦ
    fun i hi => by rw [b.hF i hi, Matrix.mul_one, hadPos_unitary]
  had := hadBlock hSet
  sHad _ := 0
  isFT_had := hadBlock_isFTGate hZ hX hSet
  out a := fun _ => (b.meas a).outcome
  meas a := zMeasOp (b.meas a)
  sMeas a := (b.meas a).faults
  isFT_meas a _ := isFTMeas_zMeasOp hZ hX (b.meas a)
  ρ := b.ρ

theorem DecBranch.toDecode_op (b : DecBranch) :
    (b.toDecode (z := z) (hMin := hMin) hZ hX).op = b.op := by
  change contractExcept pAll (fun a => zMeasOp (b.meas a) (b.ρ a)) *
      (Matrix.piKron (hadBlock hSet) * QCode.transversalOp (X := fun _ : Fin 7 => F2)
        fun i => (hadPos hSet)ᴴ * b.Fo i * hadPos hSet * permMat Dmat F2) *
      Matrix.piKron (fun a => (b.ec a).op) = b.op
  rw [piKron_hadBlock, QCode.transversalOp_mul, DecBranch.op]
  refine congrArg (fun V => contractExcept pAll (fun a => zMeasOp (b.meas a) (b.ρ a)) *
    QCode.transversalOp (X := fun _ : Fin 7 => F2) V * Matrix.piKron fun a => (b.ec a).op) ?_
  funext i
  simp only [← Matrix.mul_assoc]
  rw [hadPos_mul_conjTranspose, Matrix.one_mul]

theorem DecBranch.toDecode_faults (b : DecBranch) :
    (b.toDecode (z := z) (hMin := hMin) hZ hX).faults = b.sDec := by
  change b.s + ∑ _a : Q15, 0 + ∑ a ∈ univ.erase pAll, (b.meas a).faults = b.sDec
  rw [Finset.sum_const_zero, Nat.add_zero, DecBranch.sDec]

/-! ### A round -/

/-- **A round of the Steane circuits is a round of the general protocol**
(`Distill134.Round`). -/
noncomputable def RoundBranch.toRound (b : RoundBranch) :
    Distill134.Round (F.toIdealDecoder z hMin steane_distGE) (Fin 7 → F2) where
  prep := b.prep.toPlusPrep hZ hX
  ec j := (b.ec j).op
  sEC j := (b.ec j).Φ.card
  isFT_ec j := (b.ec j).isFTEC
  slot j := (b.slot j).toSlot hZ hX
  b j := (b.slot j).meas.outcome
  slot_logical j := (b.slot j).toSlot_logical hZ hX
  dec := b.dec.toDecode hZ hX

/-- The general round has the Kraus operator of the Steane circuits. -/
theorem RoundBranch.toRound_op (b : RoundBranch) :
    (b.toRound (z := z) (hMin := hMin) hZ hX).op = b.op (z := z) (hMin := hMin) hZ hX :=
  congrArg₂ (fun s o => QCode.IdealDecoder.distillOp
      (fun j => (b.slot j).toSlot (z := z) (hMin := hMin) hZ hX) s o *
        Matrix.piKron fun j => (b.ec j).op)
    (b.prep.toPlusPrep_state hZ hX) (b.dec.toDecode_op hZ hX)

/-- The general round has the faults of the Steane circuits on every block. -/
theorem RoundBranch.toRound_blockFaults (b : RoundBranch) (j : Q15) :
    (b.toRound (z := z) (hMin := hMin) hZ hX).blockFaults j = b.blockFaults j :=
  rfl

/-- The general round has the faults of the Steane circuits in steps 6–7. -/
theorem RoundBranch.toRound_outFaults (b : RoundBranch) :
    (b.toRound (z := z) (hMin := hMin) hZ hX).outFaults = b.outFaults :=
  congrArg (∑ j, (b.dec.ec j).Φ.card + ·) (b.dec.toDecode_faults hZ hX)

/-- The branches of the Steane circuits have only trivial outcomes, so the round is accepted. -/
theorem RoundBranch.toRound_accepted (b : RoundBranch) :
    (b.toRound (z := z) (hMin := hMin) hZ hX).Accepted := fun a ha =>
  funext fun _ => b.dec.outcome_eq a fun h => pAll_notMem_hSet (h ▸ ha)

include hZ hX in
/-- **Protocol 13.4 for the Steane code with steps 2–7 all concrete fault-tolerant circuits**
(Gottesman, p. 239). The magic blocks are in an arbitrary state `Ψin` (step 1, not
fault-tolerant) whose ideal decoding after step 2 has errors on at most two blocks `E`. If on
every block the faults of step 3, of the ECs and of the slot are at most one, and the faults of
steps 6–7 are at most one, the round is a fault-tolerant preparation of `|T̄⟩` (PPP and PCP)
with output errors of weight at most the faults of steps 6–7. -/
theorem RoundBranch.isFTPrep (b : RoundBranch) (Ψin : (Q15 → Fin 7 → F2) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).op) *ᵥ Ψin) ∈ perfectOff magicL E)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ Ψin)
      b.outFaults := by
  have h := (b.toRound (z := z) (hMin := hMin) hZ hX).isFTPrep Ψin hE hV
    (b.toRound_accepted hZ hX) hblk (by rwa [b.toRound_outFaults hZ hX])
  rwa [b.toRound_op hZ hX, b.toRound_outFaults hZ hX] at h

include hZ hX in
/-- **The book's budget**: at most one fault in total in steps 2–7 (the per-block budgets of
`RoundBranch.isFTPrep` are weaker). -/
theorem RoundBranch.isFTPrep_of_total (b : RoundBranch) (Ψin : (Q15 → Fin 7 → F2) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin steane_distGE).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).op) *ᵥ Ψin) ∈ perfectOff magicL E)
    (hbud : b.prep.faults + ∑ j, ((b.ec j).Φ.card + (b.slot j).faults) + b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ Ψin)
      b.outFaults := by
  have h := (b.toRound (z := z) (hMin := hMin) hZ hX).isFTPrep_of_total Ψin hE hV
    (b.toRound_accepted hZ hX) (by
      change b.prep.faults + ∑ j, ((b.ec j).Φ.card + (b.slot j).faults + (b.dec.ec j).Φ.card) +
        (b.dec.toDecode (z := z) (hMin := hMin) hZ hX).faults ≤ 1
      rw [b.dec.toDecode_faults hZ hX, Finset.sum_add_distrib]
      unfold RoundBranch.outFaults at hbud
      omega)
  rwa [b.toRound_op hZ hX, b.toRound_outFaults hZ hX] at h

include hZ hX in
/-- **Protocol 13.4 on encoded noisy magic states**: the magic blocks are a corrupted encoder of
logical magic states with errors on at most two blocks (`perfectOff magicL E`), with input errors of
weight `rM j` on block `j` corrected by the EC of step 2. -/
theorem RoundBranch.isFTPrep_of_enc (b : RoundBranch) {rM : Q15 → ℕ}
    {WM : Matrix (Q15 → Fin 7 → F2) (Q15 → Fin 7 → F2) ℂ}
    (hWM : WM ∈ blockErrors (fun _ : Fin 7 => F2) rM) (hrM : ∀ j, rM j + (b.ec j).Φ.card ≤ 1)
    {E : Finset Q15} (hE : E.card ≤ 2) {y : (Q15 → L1) → ℂ} (hy : y ∈ perfectOff magicL E)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ
        ((WM * blockEnc (F.toIdealDecoder z hMin steane_distGE).enc Q15) *ᵥ y))
      b.outFaults :=
  b.isFTPrep hZ hX _ hE (fun k => QCode.IdealDecoder.blockDec_piKron_ec_mem _
    (fun j => (b.ec j).isFTEC) hrM hWM hy k) hblk hout

/-! ### Step 8: iterating the gadget -/

include hZ hX in
/-- **Step 8, one iteration**: if the inputs of a round are fault-tolerant preparations of
`|T̄⟩` (for instance outputs of previous rounds, by `RoundBranch.isFTPrep`) except on at most two
blocks `E`, which are arbitrary, the round is a fault-tolerant preparation of `|T̄⟩`. -/
theorem RoundBranch.isFTPrep_iterate (b : RoundBranch) {ψ : Q15 → (Fin 7 → F2) → ℂ}
    {E : Finset Q15} (hE : E.card ≤ 2) {r : Q15 → ℕ}
    (hψ : ∀ j, j ∉ E → (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL (ψ j) (r j))
    (hr : ∀ j, j ∉ E → r j + (b.ec j).Φ.card ≤ 1)
    (hblk : ∀ j, b.blockFaults j ≤ 1) (hout : b.outFaults ≤ 1) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (b.op (z := z) (hMin := hMin) hZ hX *ᵥ blockVec ψ)
      b.outFaults :=
  b.isFTPrep hZ hX _ hE (Distill134.blockDec_mem_perfectOff hψ (fun j => (b.ec j).isFTEC) hr)
    hblk hout

/-- **The distillation trees of the Steane code** (step 8): a leaf is a noisy magic block (step 1)
with a claimed number of faults; a node is a round of Protocol 13.4 applied to the outputs of 15
subtrees. -/
abbrev SteaneTree : Type := DistTree Q15 (((Fin 7 → F2) → ℂ) × ℕ) RoundBranch

/-- **A tree of the Steane code as a tree of the general protocol** (`Distill134.Tree`), with the
same leaves and with every round replaced by `RoundBranch.toRound`. -/
noncomputable def SteaneTree.toTree (T : SteaneTree) :
    Distill134.Tree (F.toIdealDecoder z hMin steane_distGE) (Fin 7 → F2) :=
  T.map id fun b => b.toRound hZ hX

/-- The (unnormalized) output state of a distillation tree. -/
noncomputable def DistTree.state (T : SteaneTree) : (Fin 7 → F2) → ℂ :=
  T.fold Prod.fst fun b ψ => b.op (z := z) (hMin := hMin) hZ hX *ᵥ blockVec ψ

/-- The claimed weight of the output error of a distillation tree. -/
def DistTree.outFaults (T : SteaneTree) : ℕ := T.root Prod.snd RoundBranch.outFaults

/-- The tree of the general protocol has the same output state. -/
theorem SteaneTree.toTree_state (T : SteaneTree) :
    (SteaneTree.toTree (z := z) (hMin := hMin) hZ hX T).state =
      DistTree.state (z := z) (hMin := hMin) hZ hX T := by
  rw [Distill134.Tree.state, SteaneTree.toTree, DistTree.fold_map, DistTree.state]
  simp only [Function.comp_def, RoundBranch.toRound_op, id]

/-- The tree of the general protocol has the same claimed weight of the output error. -/
theorem SteaneTree.toTree_outFaults (T : SteaneTree) :
    (SteaneTree.toTree (z := z) (hMin := hMin) hZ hX T).outFaults = DistTree.outFaults T := by
  cases T with
  | leaf a => rfl
  | node b child => exact b.toRound_outFaults hZ hX

/-- The faults of the leaves and rounds of the trees of the Steane code: a good leaf is a
fault-tolerant preparation of `|T̄⟩`; a round is within its budgets when at most one fault reaches
every block and steps 6–7 have at most one fault. -/
noncomputable def steaneBudget (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) :
    DistTree.Budget Q15 (((Fin 7 → F2) → ℂ) × ℕ) RoundBranch where
  e := 2
  t := 1
  goodLeaf a := (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL a.1 a.2
  leafOut := Prod.snd
  roundOut := RoundBranch.outFaults
  ec b j := (b.ec j).Φ.card
  ok b := (∀ j, b.blockFaults j ≤ 1) ∧ b.outFaults ≤ 1

/-- **A good distillation tree**: a good leaf is a fault-tolerant preparation of `|T̄⟩`; a good
node is a round within its budget with at most two children that are not good (or whose output
error and EC faults exceed one). -/
def DistTree.Good (T : SteaneTree) : Prop := (steaneBudget z hMin).Good T

/-- The tree of the general protocol is good when the tree of the Steane code is. -/
theorem SteaneTree.toTree_good {T : SteaneTree} (hT : DistTree.Good (z := z) (hMin := hMin) T) :
    (SteaneTree.toTree (z := z) (hMin := hMin) hZ hX T).Good := by
  induction T with
  | leaf a => exact hT
  | node b child ih =>
    obtain ⟨E, hE, hch, hblk, hout⟩ := hT
    refine ⟨E, hE, fun j hj => ⟨ih j (hch j hj).1, ?_⟩, b.toRound_accepted hZ hX, hblk, ?_⟩
    · exact (congrArg (· + (b.ec j).Φ.card)
        (SteaneTree.toTree_outFaults hZ hX (child j))).trans_le (hch j hj).2
    · exact (b.toRound_outFaults hZ hX).trans_le hout

/-- **Step 8 of Protocol 13.4: any number of rounds.** The output of a good distillation tree is
a fault-tolerant preparation of `|T̄⟩` with output errors of weight at most the faults of its
last round. The subtrees that are not good are arbitrary. -/
theorem DistTree.isFTPrep (T : SteaneTree) (hT : T.Good (z := z) (hMin := hMin)) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicL
      (T.state (z := z) (hMin := hMin) hZ hX) T.outFaults := by
  have h := Distill134.Tree.isFTPrep _ (SteaneTree.toTree_good hZ hX hT)
  rwa [SteaneTree.toTree_state, SteaneTree.toTree_outFaults] at h

end DistillSteps
