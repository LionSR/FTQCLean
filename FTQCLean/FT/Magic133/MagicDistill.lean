/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic133.VerGadgets
import FTQCLean.FT.Magic133.MagicFrame
import FTQCLean.FT.Distill134.Stabilizer
import FTQCLean.FT.Distill134.Iterate

/-!
# The magic ancilla prepared by distillation with verified gadgets

Protocol 13.4 (`FTQCLean.FT.Distill134`) for a code with one logical qubit, run with an arbitrary
kit of fault-tolerant Clifford gadgets (`DistillKit`), and instantiated with the gadgets of
`FTQCLean.FT.Magic133.VerGadgets`, whose ancillas are prepared from verified cat states
(`verKit`). A branch of the distillation gadget is a tree of rounds (`KTree`) whose leaves are
branches of the encoding of `|T⟩` of step 1: the fault-free branch outputs the encoded `|T⟩`, a
branch with a fault outputs an arbitrary state and is charged one fault. Run in the code of the
magic ancilla (`StabProtocol.Multi.Magic133.exists_magicFrame`), the distillation prepares the
magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` of the `T_j` gadget for every stabilizer code.

**Scope restriction (post-selection, distillation):** the magic ancilla is prepared by
distillation (Section 13.5), not by the measurement of Lemma 13.5, which is fault-tolerant here
only when `T̄_j X̄_j T̄_j†` is transversal; a branch of the distillation gadget is post-selected on
the acceptance of every round (`KTree.Accepted`, the book's "repeat until success"); the encoding
of step 1 is modelled by its branches (fault-free, or one fault and an arbitrary output). The
restrictions of `FTQCLean.FT.Distill134` remain: every round applies error correction to its 15
inputs, and the encoding and unencoding networks are each one teleported gadget.

## Main statements

* `Distill134.KTree.isFTPrep`: Protocol 13.4 with `n` rounds and at most `t < 3 ^ n` faults.
* `StabProtocol.Multi.Magic133.MagicData.state_mem_nearSpace`: the distilled state is within as
  many Pauli errors of the magic ancilla as its branch has faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.4, Section 13.5, Theorem 13.2, Lemma 13.5.
-/

open Finset Matrix

namespace Distill134

open QCode DistillGadget DistillSteps SteaneMagicT CliffordCat
open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla HilbertMB.Stab

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

section DistillKit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}

variable (D : QCode.IdealDecoder C t L1) (O : Type) in
/-- **The gadgets of one round of Protocol 13.4** for a code with one logical qubit, each a
noisy gadget given by its Kraus branches with the fault-tolerance property of Section 10.2:
the preparation of `|0⟩`, the Hadamard and the phase correction `S†`, the two-block `CNOT`, the
encoding and unencoding networks of the 15 blocks, error correction, and the measurement of the
logical `Z` (to the residual system `O`). -/
structure DistillKit where
  /-- The preparation of `|0⟩`. -/
  zero : BranchGadget ((∀ i, X i) → ℂ)
  /-- The preparation of `|0⟩` is fault-tolerant. -/
  zero_ft : ∀ b, D.IsFTPrep (Pi.single 0 1) (zero.op b) (zero.faults b)
  /-- The Hadamard gate. -/
  had : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  /-- The Hadamard is fault-tolerant. -/
  had_ft : ∀ b, D.IsFTGate hL (had.op b) (had.faults b)
  /-- The phase correction after the outcome `0`. -/
  sdg : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  /-- The phase correction is fault-tolerant. -/
  sdg_ft : ∀ b, D.IsFTGate (phL (corrS 0 ^ 3)) (sdg.op b) (sdg.faults b)
  /-- The `CNOT` from the data block to the magic block. -/
  cx : BranchGadget (Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ)
  /-- The `CNOT` is fault-tolerant. -/
  cx_ft : ∀ b, D.IsFTBlockGate (blkCX (0 : Fin 2) 1 L1) (cx.op b) (cx.faults b)
  /-- The encoding network of step 3. -/
  netP : BranchGadget (Matrix (Q15 → ∀ i, X i) (Q15 → ∀ i, X i) ℂ)
  /-- The encoding network is fault-tolerant. -/
  netP_ft : ∀ b, D.IsFTBlockGate (permMat Amat L1) (netP.op b) (netP.faults b)
  /-- The unencoding network of step 6. -/
  netD : BranchGadget (Matrix (Q15 → ∀ i, X i) (Q15 → ∀ i, X i) ℂ)
  /-- The unencoding network is fault-tolerant. -/
  netD_ft : ∀ b, D.IsFTBlockGate (permMat Dmat L1) (netD.op b) (netD.faults b)
  /-- Error correction. -/
  ec : BranchGadget (Matrix (∀ i, X i) (∀ i, X i) ℂ)
  /-- Error correction is fault-tolerant. -/
  ec_ft : ∀ b, D.IsFTEC (ec.op b) (ec.faults b)
  /-- The measurement of the logical `Z`. -/
  meas : MeasBranchGadget O (∀ i, X i) F2
  /-- The measurement is fault-tolerant. -/
  meas_ft : ∀ b, D.IsFTMeas (Matrix.single (fun _ => meas.outcome b) (fun _ => meas.outcome b) 1)
    (meas.op b) (meas.faults b)

variable {D : QCode.IdealDecoder C t L1} {O : Type}

/-- **A Kraus branch of one round of Protocol 13.4** (steps 2–7) from the gadgets of a kit: a
branch of every gadget used, and the kept rows of the residuals of the measurements. -/
structure DistillKit.Branch (K : DistillKit D O) where
  /-- Step 3: the preparations of `|0⟩`. -/
  zero : Q15 → K.zero.Branch
  /-- Step 3: the Hadamards. -/
  hadP : Q15 → K.had.Branch
  /-- Step 3: the encoding network. -/
  netP : K.netP.Branch
  /-- Step 2: error correction of the magic states. -/
  ec : Q15 → K.ec.Branch
  /-- Step 4: the `CNOT`s. -/
  cx : Q15 → K.cx.Branch
  /-- Step 4: the measurements of the magic blocks. -/
  meas : Q15 → K.meas.Branch
  /-- Step 4: the kept rows of the residuals of the measurements. -/
  ρ : Q15 → O
  /-- Steps 4–5: the phase corrections. -/
  sdg : Q15 → K.sdg.Branch
  /-- Step 6: error correction. -/
  ecD : Q15 → K.ec.Branch
  /-- Steps 6–7: the unencoding network. -/
  netD : K.netD.Branch
  /-- Step 6: the Hadamards. -/
  hadD : Q15 → K.had.Branch
  /-- Step 6: the measurements. -/
  measD : Q15 → K.meas.Branch
  /-- Step 6: the kept rows of the residuals of the measurements. -/
  ρD : Q15 → O

variable {K : DistillKit D O}

/-- The correction of slot `j`: the phase correction after the outcome `0`, nothing after `1`. -/
noncomputable def DistillKit.Branch.corrOp (b : K.Branch) (j : Q15) :
    Matrix (∀ i, X i) (∀ i, X i) ℂ :=
  if K.meas.outcome (b.meas j) = 0 then K.sdg.op (b.sdg j) else 1

/-- The faults of the correction of slot `j`. -/
noncomputable def DistillKit.Branch.corrFaults (b : K.Branch) (j : Q15) : ℕ :=
  if K.meas.outcome (b.meas j) = 0 then K.sdg.faults (b.sdg j) else 0

/-- The correction of a slot is a fault-tolerant gadget of the phase correction. -/
theorem DistillKit.Branch.isFT_corr (b : K.Branch) (j : Q15) :
    D.IsFTGate (phL (corrS (K.meas.outcome (b.meas j)) ^ 3)) (b.corrOp j) (b.corrFaults j) := by
  unfold DistillKit.Branch.corrOp DistillKit.Branch.corrFaults
  rcases F2.eq_zero_or_eq_one (K.meas.outcome (b.meas j)) with h | h
  · simp only [h, ↓reduceIte]
    exact K.sdg_ft (b.sdg j)
  · simp only [h, one_ne_zero, ↓reduceIte, corrS, one_pow, phL_one]
    exact QCode.IdealDecoder.isFTGate_one _

/-- A Hadamard branch on the blocks of a set, nothing elsewhere. -/
theorem DistillKit.isFT_had_ite (K : DistillKit D O) (A : Finset Q15) (h : Q15 → K.had.Branch)
    (a : Q15) :
    D.IsFTGate (if a ∈ A then hL else 1) (if a ∈ A then K.had.op (h a) else 1)
      (if a ∈ A then K.had.faults (h a) else 0) := by
  split_ifs
  · exact K.had_ft (h a)
  · exact QCode.IdealDecoder.isFTGate_one _

/-- The teleportation slot `j` of a branch. -/
noncomputable def DistillKit.Branch.slot (b : K.Branch) (j : Q15) : D.TeleSlot O where
  U₂ := blkCX (0 : Fin 2) 1 L1
  gate := K.cx.op (b.cx j)
  sG := K.cx.faults (b.cx j)
  isFT_gate := K.cx_ft (b.cx j)
  l := fun _ => K.meas.outcome (b.meas j)
  meas := K.meas.op (b.meas j)
  sM := K.meas.faults (b.meas j)
  isFT_meas := K.meas_ft (b.meas j)
  ρ := b.ρ j
  Uc := phL (corrS (K.meas.outcome (b.meas j)) ^ 3)
  corr := b.corrOp j
  sC := b.corrFaults j
  isFT_corr := b.isFT_corr j

/-- Step 3 of a branch. -/
noncomputable def DistillKit.Branch.plusPrep (b : K.Branch) : PlusPrep D where
  zero := fun a => K.zero.op (b.zero a)
  sZero := fun a => K.zero.faults (b.zero a)
  isFT_zero := fun a => K.zero_ft (b.zero a)
  had := fun a => if a ∈ infoSet then K.had.op (b.hadP a) else 1
  sHad := fun a => if a ∈ infoSet then K.had.faults (b.hadP a) else 0
  isFT_had := K.isFT_had_ite infoSet b.hadP
  net := K.netP.op b.netP
  sNet := K.netP.faults b.netP
  isFT_net := K.netP_ft b.netP

/-- Steps 6–7 of a branch. -/
noncomputable def DistillKit.Branch.decode (b : K.Branch) : Decode D O where
  ec := fun a => K.ec.op (b.ecD a)
  sEC := fun a => K.ec.faults (b.ecD a)
  isFT_ec := fun a => K.ec_ft (b.ecD a)
  net := K.netD.op b.netD
  sNet := K.netD.faults b.netD
  isFT_net := K.netD_ft b.netD
  had := fun a => if a ∈ hSet then K.had.op (b.hadD a) else 1
  sHad := fun a => if a ∈ hSet then K.had.faults (b.hadD a) else 0
  isFT_had := K.isFT_had_ite hSet b.hadD
  out := fun a _ => K.meas.outcome (b.measD a)
  meas := fun a => K.meas.op (b.measD a)
  sMeas := fun a => K.meas.faults (b.measD a)
  isFT_meas := fun a _ => K.meas_ft (b.measD a)
  ρ := b.ρD

/-- **A branch of a kit as a round of Protocol 13.4.** -/
noncomputable def DistillKit.Branch.toRound (b : K.Branch) : Round D O where
  prep := b.plusPrep
  ec := fun j => K.ec.op (b.ec j)
  sEC := fun j => K.ec.faults (b.ec j)
  isFT_ec := fun j => K.ec_ft (b.ec j)
  slot := b.slot
  b := fun j => K.meas.outcome (b.meas j)
  slot_logical := fun _ => rfl
  dec := b.decode

variable (K) in
/-- **A Kraus branch of the distillation gadget** (Protocol 13.4, step 8): a tree of rounds, each
a branch of the kit applied to the outputs of 15 subtrees, whose leaves are branches of the
encoding of `|T⟩` of step 1: `none` is the fault-free branch, `some ψ` a branch with a fault,
whose output `ψ` is arbitrary. -/
inductive KTree : Type
  | leaf (ψ : Option ((∀ i, X i) → ℂ)) : KTree
  | node (b : K.Branch) (child : Q15 → KTree) : KTree

/-- The distillation tree of a branch: the fault-free leaf outputs the encoded `|T⟩`; every
leaf claims an error of weight `0`. -/
noncomputable def KTree.toTree : KTree K → Tree D O
  | .leaf ψ => .leaf (ψ.getD (D.enc.toMatrix *ᵥ magicL)) 0
  | .node b child => .node b.toRound fun j => (child j).toTree

/-- The faults of a branch of the distillation gadget: one for each leaf with a fault, and all
the faults of the rounds. -/
noncomputable def KTree.faults : KTree K → ℕ
  | .leaf none => 0
  | .leaf (some _) => 1
  | .node b child => b.toRound.totalFaults + ∑ j, (child j).faults

/-- A branch is accepted when every round is accepted (the post-selection of Protocol 13.4). -/
def KTree.Accepted : KTree K → Prop
  | .leaf _ => True
  | .node b child => b.toRound.Accepted ∧ ∀ j, (child j).Accepted

/-- A branch of exactly `n` rounds on every path. -/
def KTree.Uniform : ℕ → KTree K → Prop
  | 0, .leaf _ => True
  | n + 1, .node _ child => ∀ j, (child j).Uniform n
  | _, _ => False

/-- The claimed error weight of the output of a branch is at most its faults. -/
theorem KTree.outFaults_le (T : KTree K) : T.toTree.outFaults ≤ T.faults := by
  cases T with
  | leaf ψ => exact Nat.zero_le _
  | node b child =>
    change b.toRound.outFaults ≤ b.toRound.totalFaults + ∑ j, (child j).faults
    have h : ∑ j, b.toRound.dec.sEC j ≤
        ∑ j, (b.toRound.sEC j + (b.toRound.slot j).faults + b.toRound.dec.sEC j) :=
      Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
    unfold Round.outFaults Round.totalFaults
    omega

/-- The distillation tree of a branch with `n` rounds on every path has `n` rounds on every
path. -/
theorem KTree.uniform_toTree (T : KTree K) : ∀ {n : ℕ}, T.Uniform n → T.toTree.Uniform n := by
  induction T with
  | leaf ψ => rintro (_ | n) h; exacts [trivial, h.elim]
  | node b child ih => rintro (_ | n) h; exacts [h.elim, fun j => ih j (h j)]

/-- **A bad magic block costs a fault**: the number of bad leaves of the distillation tree of a
branch is at most its faults, since the fault-free leaf outputs the encoded `|T⟩`. -/
theorem KTree.badLeaves_le (T : KTree K) : T.toTree.badLeaves ≤ T.faults := by
  classical
  induction T with
  | leaf ψ =>
    cases ψ with
    | none =>
      simp only [KTree.toTree, Option.getD_none, Tree.badLeaves, KTree.faults,
        D.isFTPrep_encode magicL, ↓reduceIte, le_refl]
    | some ψ =>
      simp only [KTree.toTree, Tree.badLeaves, KTree.faults]
      split_ifs <;> omega
  | node b child ih =>
    simp only [KTree.toTree, Tree.badLeaves, KTree.faults]
    exact (Finset.sum_le_sum fun j _ => ih j).trans (Nat.le_add_left _ _)

/-- **An accepted branch with at most `t` faults keeps every round within its budgets**: the
faults reaching a block, the faults of steps 6–7 and the claimed weight of an input plus the
faults of its error correction are each at most the faults of the branch. -/
theorem KTree.inBudget (T : KTree K) (hacc : T.Accepted) (hf : T.faults ≤ t) :
    T.toTree.InBudget := by
  induction T with
  | leaf ψ => trivial
  | node b child ih =>
    obtain ⟨hR, hch⟩ := hacc
    set R := b.toRound
    change R.Accepted ∧ (∀ j, R.blockFaults j ≤ t) ∧ R.outFaults ≤ t ∧
      (∀ j, (child j).toTree.outFaults + R.sEC j ≤ t) ∧ ∀ j, (child j).toTree.InBudget
    have hf' : R.totalFaults + ∑ j, (child j).faults ≤ t := hf
    unfold Round.totalFaults at hf'
    have hs : ∀ j, R.sEC j + (R.slot j).faults + R.dec.sEC j ≤
        ∑ i, (R.sEC i + (R.slot i).faults + R.dec.sEC i) := fun j =>
      Finset.single_le_sum (f := fun i => R.sEC i + (R.slot i).faults + R.dec.sEC i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hc : ∀ j, (child j).faults ≤ ∑ i, (child i).faults := fun j =>
      Finset.single_le_sum (f := fun i => (child i).faults) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    have hd : ∑ j, R.dec.sEC j ≤ ∑ j, (R.sEC j + (R.slot j).faults + R.dec.sEC j) :=
      Finset.sum_le_sum fun j _ => Nat.le_add_left _ _
    refine ⟨hR, fun j => ?_, ?_, fun j => ?_, fun j => ih j (hch j) ((hc j).trans ?_)⟩
    · have := hs j
      unfold Round.blockFaults
      omega
    · unfold Round.outFaults
      omega
    · have := (child j).outFaults_le
      have := hs j
      have := hc j
      omega
    · omega

/-- **Protocol 13.4 with `n` rounds and arbitrary faults** (Section 13.5): an accepted branch of
the distillation gadget with `n` rounds on every path and at most `t < 3 ^ n` faults outputs a
state satisfying PPP and PCP for `|T⟩` with the claimed weight of its last round. A bad leaf
costs a fault, so fewer than `3 ^ n` leaves are bad, and every round is within its budgets. -/
theorem KTree.isFTPrep (T : KTree K) {n : ℕ} (hn : T.Uniform n) (hacc : T.Accepted)
    (hf : T.faults ≤ t) (h3 : t < 3 ^ n) : D.IsFTPrep magicL T.toTree.state T.toTree.outFaults :=
  T.toTree.isFTPrep_of_badLeaves_lt (T.uniform_toTree hn) (T.inBudget hacc hf)
    (T.badLeaves_le.trans_lt (hf.trans_lt h3))

end DistillKit

/-! ### The kit of gadgets with verified ancillas -/

section VerKit

open StabProtocol.Multi.ShorPrepared StabProtocol.Multi.VerPrepared

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {t : ℕ}

variable (S t) in
/-- **The data fixing the gadgets of Protocol 13.4 over a stabilizer code with one logical
qubit**: a frame of least weight, the sign of its logical `Z`, frames of least weight of two and
of 15 blocks extending it, and the Clifford gates of the two networks. -/
structure KitData where
  /-- The distance. -/
  hd : S.DistGE (2 * t + 1)
  /-- The frame. -/
  F : S.Frame (Fin 1) (Fin S.rank)
  /-- The encoded zero state. -/
  z : F.toLogicalFrame.ZeroState
  /-- The frame has least weight. -/
  hMin : F.IsMinWeight
  /-- The sign of the logical `Z`. -/
  f : F2
  /-- The logical `Z` is a signed product of single-qubit operators. -/
  hf : Pauli.toMatrix (F.zbar 0) = sgn f • Matrix.piKron (StabProtocol.zW F)
  /-- The frame of two blocks. -/
  F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin 1) (Fin (S.blockPower (Fin 2)).rank)
  /-- Its encoded zero state. -/
  z₂ : F₂.toLogicalFrame.ZeroState
  /-- The frame of two blocks has least weight. -/
  hMin₂ : F₂.IsMinWeight
  /-- The frame of two blocks extends the frame. -/
  hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)
  /-- The frame of 15 blocks. -/
  F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) (Fin (S.blockPower (Fin 15)).rank)
  /-- Its encoded zero state. -/
  z₁₅ : F₁₅.toLogicalFrame.ZeroState
  /-- The frame of 15 blocks has least weight. -/
  hMin₁₅ : F₁₅.IsMinWeight
  /-- The frame of 15 blocks extends the frame. -/
  hF₁₅ : F₁₅.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 15)
  /-- The Clifford gate of the encoding network. -/
  ClP : _root_.Clifford (Fin 15 × Fin 1)
  /-- The Clifford gate of the unencoding network. -/
  ClD : _root_.Clifford (Fin 15 × Fin 1)
  /-- The encoding network acts on the blocks as the permutation of `Amat`. -/
  hP : Stab.onBlocks ClP = permMat Amat L1
  /-- The unencoding network acts on the blocks as the permutation of `Dmat`. -/
  hD : Stab.onBlocks ClD = permMat Dmat L1

/-- The ideal decoder of the frame of the data. -/
noncomputable abbrev KitData.dec (kd : KitData S t) : QCode.IdealDecoder S.codeSpace t L1 :=
  kd.F.toIdealDecoder kd.z kd.hMin kd.hd

/-- **A Kraus branch of a teleported Clifford gate of the 15 blocks with an ancilla from verified
cat states.** -/
abbrev VerNetBranch (kd : KitData S t) (Cl : _root_.Clifford (Fin 15 × Fin 1)) :=
  Σ r : VerTeleRec (Fin 15 × ι), KBranch (verCliff kd.F₁₅ kd.z₁₅ Cl t r.r r.mx r.mz)

/-- The Kraus operator of a branch of a teleported gate, on the 15 blocks. -/
noncomputable def VerNetBranch.op {kd : KitData S t} {Cl : _root_.Clifford (Fin 15 × Fin 1)}
    (b : VerNetBranch kd Cl) : Matrix (Q15 → ι → F2) (Q15 → ι → F2) ℂ :=
  (b.2.op.submatrix (qubitBlocks (Fin 15) ι).symm (qubitBlocks (Fin 15) ι).symm).submatrix
    (fun x : Q15 → ι → F2 => x ∘ Stab.e15) (fun x => x ∘ Stab.e15)

/-- The faults of a branch of a teleported gate of the 15 blocks. -/
noncomputable def VerNetBranch.faults {kd : KitData S t} {Cl : _root_.Clifford (Fin 15 × Fin 1)}
    (b : VerNetBranch kd Cl) : ℕ :=
  b.2.Φ.card + b.1.r.catFaults (stateStab (cliffordAncState (S.blockPower (Fin 15))
    (encodedGate kd.F₁₅ kd.z₁₅ ((Cl : Matrix.unitaryGroup (Fin 15 × Fin 1 → F2) ℂ) :
      Matrix (Fin 15 × Fin 1 → F2) (Fin 15 × Fin 1 → F2) ℂ)))) t

/-- **A teleported network with an ancilla from verified cat states is a fault-tolerant gate on
the 15 blocks.** -/
theorem VerNetBranch.isFTBlockGate (kd : KitData S t) {M : Matrix Q15 Q15 F2}
    {Cl : _root_.Clifford (Fin 15 × Fin 1)} (hCl : Stab.onBlocks Cl = permMat M L1)
    (b : VerNetBranch kd Cl) : kd.dec.IsFTBlockGate (permMat M L1) b.op b.faults := by
  rw [← hCl]
  exact IsFTBlockGate.reindex Stab.e15 (verTele_blocks_isFTBlockGate S kd.hd 15 kd.F kd.z kd.hMin
    kd.F₁₅ kd.z₁₅ kd.hMin₁₅ kd.hF₁₅ Cl b.1.r b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _)

/-- **The kit of gadgets with ancillas prepared from verified cat states** for a stabilizer code
with one logical qubit: every gadget of Protocol 13.4 is a teleported or measured gadget whose
ancillas are prepared by the Shor circuit from verified cat states (Theorems 13.1 and 13.2,
Lemma 13.5, Section 12.1.3). -/
noncomputable def verKit (kd : KitData S t) : DistillKit kd.dec (ι → F2) where
  zero := ⟨VerZeroBranch kd.F kd.z t, fun b => b.2.op, VerZeroBranch.faults⟩
  zero_ft b := VerZeroBranch.isFTPrep kd.F kd.z kd.hMin kd.hd b
  had := ⟨VerCliffBranch kd.F kd.z CSSProtocol.hadCliff t, fun b => b.2.op,
    VerCliffBranch.faults⟩
  had_ft b := VerCliffBranch.isFTGate kd.F kd.z kd.hMin kd.hd b
  sdg := ⟨VerCliffBranch kd.F kd.z CSS.sdgCliff t, fun b => b.2.op, VerCliffBranch.faults⟩
  sdg_ft b := by
    simp only [corrS, ↓reduceIte]
    exact VerCliffBranch.isFTGate kd.F kd.z kd.hMin kd.hd b
  cx := ⟨VerCXBranch kd.F₂ kd.z₂ 0 0 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    VerCXBranch.faults⟩
  cx_ft b := by
    rw [← Stab.crossCNOTBlocks_eq_blkCX]
    exact VerCXBranch.isFTBlockGate kd.F kd.z kd.hMin kd.hd kd.F₂ kd.z₂ kd.hMin₂ kd.hF₂ b
  netP := ⟨VerNetBranch kd kd.ClP, VerNetBranch.op, VerNetBranch.faults⟩
  netP_ft b := VerNetBranch.isFTBlockGate kd kd.hP b
  netD := ⟨VerNetBranch kd kd.ClD, VerNetBranch.op, VerNetBranch.faults⟩
  netD_ft b := VerNetBranch.isFTBlockGate kd kd.hD b
  ec := ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩
  ec_ft b := VerKnillBranch.isFTEC kd.F kd.z kd.hMin kd.hd b
  meas := ⟨VerMeas1Branch S t, fun b => b.outcome kd.f, fun b => b.op (StabProtocol.zW kd.F),
    VerMeas1Branch.faults⟩
  meas_ft b := VerMeas1Branch.isFTMeas kd.F kd.z kd.hMin kd.hd kd.hf b

omit [Nonempty ι] in
/-- **The data of Protocol 13.4 exist for every stabilizer code with one logical qubit** and
distance at least `2 t + 1`. -/
theorem nonempty_kitData (S : StabCode ι) (hk : S.numLogical = 1) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) : Nonempty (KitData S t) := by
  obtain ⟨F, hMin⟩ := StabProtocol.exists_frame_fin1 S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := StabProtocol.exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  obtain ⟨F₁₅, hF₁₅, hMin₁₅⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 15)
  obtain ⟨z₁₅⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁₅.toLogicalFrame
  obtain ⟨ClP, hP⟩ := Stab.exists_netClifford Amat_mul_self Amat_mul_self
  obtain ⟨ClD, hD⟩ := Stab.exists_netClifford Dinv_mul_Dmat Dmat_mul_Dinv
  exact ⟨⟨hd, F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂, F₁₅, z₁₅, hMin₁₅, hF₁₅, ClP, ClD, hP, hD⟩⟩

end VerKit

end Distill134

namespace StabProtocol.Multi.Magic133

open Distill134 ShorPrepared MagicPrep DistillGadget PauliFrame.Ancilla

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type}

/-- **The data of the distillation of the magic ancilla of `T_j`**: the data of Protocol 13.4
over the code of the magic ancilla, whose frame encodes `T|+⟩` as a nonzero multiple `c` of the
magic ancilla. -/
structure MagicData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    (t : ℕ) where
  /-- The data of Protocol 13.4 over the code of the magic ancilla. -/
  kd : KitData (magicCode F z j) t
  /-- The factor of the encoded `T|+⟩`. -/
  c : ℂ
  /-- The factor is nonzero. -/
  hc0 : c ≠ 0
  /-- The frame encodes `T|+⟩` as `c` times the magic ancilla. -/
  hc : kd.F.encoderMatrix kd.z *ᵥ magicL = c • magicAnc F z j

omit [Nonempty ι] in
/-- **The data of the distillation exist for every stabilizer code** of distance at least
`2 t + 1` and every logical qubit `j`. -/
theorem nonempty_magicData (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) : Nonempty (MagicData F z j t) := by
  obtain ⟨F₁, hMin₁, hF₁⟩ := exists_magicFrame F z j
  obtain ⟨z₁⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁.toLogicalFrame
  obtain ⟨c, hc0, hc⟩ := hF₁ z₁
  obtain ⟨f, hf⟩ := StabProtocol.exists_zbar_eq F₁
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F₁.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  obtain ⟨F₁₅, hF₁₅, hMin₁₅⟩ :=
    StabCode.Frame.exists_blockPower_frame F₁.toLogicalFrame (Fin 15)
  obtain ⟨z₁₅⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁₅.toLogicalFrame
  obtain ⟨ClP, hP⟩ := Stab.exists_netClifford DistillSteps.Amat_mul_self DistillSteps.Amat_mul_self
  obtain ⟨ClD, hD⟩ := Stab.exists_netClifford DistillSteps.Dinv_mul_Dmat DistillSteps.Dmat_mul_Dinv
  exact ⟨⟨⟨distGE_magicCode F z j hd, F₁, z₁, hMin₁, f, hf, F₂, z₂, hMin₂, hF₂, F₁₅, z₁₅, hMin₁₅,
    hF₁₅, ClP, ClD, hP, hD⟩, c, hc0, hc⟩⟩

/-- **A Kraus branch of the distillation of the magic ancilla of `T_j`**: an accepted branch of
the distillation gadget with verified ancillas over the code of the magic ancilla, with `t`
rounds on every path. -/
abbrev MagicPrepBranch {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState} {j : Fin k}
    {t : ℕ} (md : MagicData F z j t) :=
  {T : KTree (verKit md.kd) // T.Uniform t ∧ T.Accepted}

/-- **The distillation prepares the magic ancilla** (Protocol 13.4, Section 13.5): an accepted
branch of the distillation gadget with `t` rounds and at most `t` faults outputs a state within as
many Pauli errors of `(I ⊗ T̄_j)|Φ̄⟩` as it has faults. -/
theorem MagicData.state_mem_nearSpace {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState}
    {j : Fin k} {t : ℕ} (md : MagicData F z j t) (b : MagicPrepBranch md) (hb : b.val.faults ≤ t) :
    b.val.toTree.state ∈ nearSpace (magicAnc F z j) b.val.faults :=
  nearSpace_mono _ (KTree.outFaults_le b.val)
    (mem_nearSpace_magicAnc_of_isFTPrep md.kd.hMin md.kd.hd md.hc
      (KTree.isFTPrep b.val b.property.1 b.property.2 hb (Nat.lt_pow_self (by norm_num)))
      ((KTree.outFaults_le b.val).trans hb))

end StabProtocol.Multi.Magic133
