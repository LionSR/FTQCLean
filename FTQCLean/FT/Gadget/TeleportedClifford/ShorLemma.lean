/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.ControlledGadget
import FTQCLean.FT.Gadget.TeleportedClifford.ShorGadgets
import FTQCLean.FT.Gadget.TeleportedClifford.ShorRound

/-!
# Lemma 13.5, deterministic clause, for every stabilizer code

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5 (§13.3). Let `|ξ⟩`
be a stabilizer state of the logical qubits of a stabilizer code, with stabilizer generators
`P_a`, and let `V` be a gate in the third level of the Clifford hierarchy. The state `V|ξ⟩` is the
only state fixed by all the operators `U_a = V P_a V†`, which are Clifford gates. The encoded
state is prepared from an arbitrary state of the block as follows.

1. Error correction.
2. For each `a`, `2 t + 1` rounds of the measurement of the logical operator `U_a` with verified
   cat states, with error correction between the rounds, and the majority `s_a` of the outcomes.
   A round measures `U_a` by gate teleportation, with ancillas prepared from verified cat states
   (`Magic133Det.FoldRound`), so no transversal implementation of `U_a` is assumed.
3. The logical gate `V Q V†`, for a Pauli operator `Q` with the syndrome `s`. It is a Clifford
   gate, performed by the teleported gadget of Theorem 13.2.

The error correction is that of an arbitrary family of fault-tolerant gadgets
(`StabProtocol.Multi.Magic133.Det.ECFamily`), for example Shor error correction (Theorem 12.3).

## Main definitions

* `StabProtocol.Multi.Magic133.Det.StateData`: the stabilizer state and the gate `V`.
* `StabProtocol.Multi.Magic133.Det.StateBranch`: the Kraus branches of the preparation.

## Main statements

* `StabProtocol.Multi.Magic133.Det.StateBranch.isFTPrep`: Lemma 13.5: every branch is a
  fault-tolerant preparation of `V|ξ⟩`, whatever the outcomes of the measurements.
-/

open Finset Matrix QCode

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared VerPrepared Magic133Det
open HierarchyTeleportation Lemma135Derived

/-! ### The state and the measured operators -/

section StateData

variable {lam : Type} [Fintype lam] [DecidableEq lam]

variable (lam) in
/-- **The input of the deterministic clause of Lemma 13.5**: a gate `V` of the third level of the
Clifford hierarchy, and a stabilizer state `|ξ⟩` with independent generators `P_a` of its
stabilizer. -/
structure StateData where
  /-- The gate `V`. -/
  V : Matrix.unitaryGroup (lam → F2) ℂ
  /-- The gate is in the third level of the Clifford hierarchy. -/
  hV : V ∈ Clifford.hierarchy lam 3
  /-- The stabilizer of the state. -/
  R : StabCode lam
  /-- The stabilizer fixes one state only. -/
  hR : R.numLogical = 0
  /-- The state `|ξ⟩`. -/
  ξ : (lam → F2) → ℂ
  hξ : ξ ∈ R.codeSpace
  hξ0 : ξ ≠ 0
  /-- The generators of the stabilizer. -/
  P : Fin R.rank → Pauli lam
  hP : R.IsBasis P

namespace StateData

variable (A : StateData lam)

/-- The state `V|ξ⟩` prepared by the gadget. -/
noncomputable def state : (lam → F2) → ℂ := (A.V : Matrix (lam → F2) (lam → F2) ℂ) *ᵥ A.ξ

/-- The generators as a sequence, continued by the identity. -/
noncomputable def genSeq (a : ℕ) : Pauli lam := if h : a < A.R.rank then A.P ⟨a, h⟩ else 1

/-- The generators `P_a`, `a < rank`, are independent generators of the stabilizer of `|ξ⟩`. -/
theorem isBasis_genSeq : A.R.IsBasis fun i : Fin A.R.rank => A.genSeq i := by
  have h : (fun i : Fin A.R.rank => A.genSeq i) = A.P := funext fun i => dite_eq_left i.isLt
  rw [h]
  exact A.hP

/-- Every `P_a` is Hermitian, as an element of a stabilizer (Section 3.1). -/
theorem isHermitian_genSeq (a : ℕ) : (A.genSeq a).IsHermitian := by
  unfold genSeq
  split_ifs
  · exact A.R.isHermitian (A.hP.isGeneratedBy.mem _)
  · exact GenPauli.isHermitian_one

/-- **The measured operators** `U_a = V P_a V†`: they are Clifford gates because `V` is in the
third level of the hierarchy. -/
noncomputable def meas (a : ℕ) : _root_.Clifford lam :=
  ⟨teleportCorr A.V (A.genSeq a), teleportCorr_mem_clifford A.hV _⟩

/-- The matrix of the measured operator is `V P_a V†` (Lemma 13.5). -/
theorem coe_meas (a : ℕ) : ((A.meas a : Matrix.unitaryGroup (lam → F2) ℂ) :
    Matrix (lam → F2) (lam → F2) ℂ) =
      conjOps (A.V : Matrix (lam → F2) (lam → F2) ℂ) A.genSeq a :=
  coe_teleportCorr _ _

/-- The measured operators are involutions: their eigenvalues are `±1`. -/
theorem meas_mul_self (a : ℕ) : A.meas a * A.meas a = 1 :=
  Subtype.ext (Subtype.ext ((congrArg₂ (· * ·) (A.coe_meas a) (A.coe_meas a)).trans
    (conjOps_mul_self A.V.property (A.isHermitian_genSeq a))))

/-- A Pauli operator with the syndrome `s` relative to the generators. -/
noncomputable def corrPauli (s : Fin A.R.rank → F2) : Pauli lam :=
  (A.isBasis_genSeq.exists_syndrome_eq s).choose

/-- The Pauli operator `Q` of the correction has the prescribed syndrome. -/
theorem syndrome_corrPauli (s : Fin A.R.rank → F2) :
    Pauli.syndrome (fun i : Fin A.R.rank => A.genSeq i) (A.corrPauli s) = s :=
  (A.isBasis_genSeq.exists_syndrome_eq s).choose_spec

/-- **The correction** `U(s) = V Q V†` for the outcomes `s`, with `Q` a Pauli operator of syndrome
`s`: a Clifford gate. -/
noncomputable def corr (s : Fin A.R.rank → F2) : _root_.Clifford lam :=
  ⟨teleportCorr A.V (A.corrPauli s), teleportCorr_mem_clifford A.hV _⟩

/-- The matrix of the correction is `V Q V†` (Lemma 13.5). -/
theorem coe_corr (s : Fin A.R.rank → F2) : ((A.corr s : Matrix.unitaryGroup (lam → F2) ℂ) :
    Matrix (lam → F2) (lam → F2) ℂ) = (A.V : Matrix (lam → F2) (lam → F2) ℂ) *
      Pauli.toMatrix (A.corrPauli s) * (A.V : Matrix (lam → F2) (lam → F2) ℂ)ᴴ :=
  coe_teleportCorr _ _

end StateData

end StateData

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι}
  {lam κ : Type} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] {t : ℕ}

/-! ### The teleported Clifford gates of Theorem 13.2 -/

/-- **A Kraus branch of the teleported logical Clifford gate `C`** (Theorem 13.2) with an ancilla
prepared from verified cat states, for logical qubits indexed by any finite type. -/
abbrev CliffBranch (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (C : _root_.Clifford lam) (t : ℕ) :=
  Σ r : VerTeleRec ι, KBranch (verCliff F z C t r.r r.mx r.mz)

/-- The faults of a branch of a teleported Clifford gate: its faulty locations and the faults of
the cat verifications. -/
noncomputable def CliffBranch.faults {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {C : _root_.Clifford lam} (b : CliffBranch F z C t) : ℕ :=
  b.2.Φ.card + b.1.r.catFaults (stateStab (cliffordAncState S (encodedGate F z
    ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) t

/-- **The teleported Clifford gate is fault-tolerant** (Theorem 13.2). -/
theorem CliffBranch.isFTGate (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) {C : _root_.Clifford lam}
    (b : CliffBranch F z C t) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      b.2.op b.faults :=
  verTele_clifford_isFTGate S hd F z hMin C b.1.r b.1.mx b.1.mz (A := fun _ => Unit)
    (fun _ => b.2.isFault) _

/-! ### The teleported measurements -/

/-- **The data of the teleported measurement of a logical Clifford operator `C`** in the block
with the frame `F`, with a unitary of the ancilla pair mapping the encoded Bell pair to the
ancilla of `C`. -/
noncomputable def _root_.Magic133Det.TeleData.ofClifford (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))
    (C : _root_.Clifford lam) : TeleData S lam κ t where
  F := F
  z := z
  hMin := hMin
  hd := hd
  C := C
  V := (exists_resetGate F z (C : Matrix.unitaryGroup (lam → F2) ℂ).property
    (encodedGate_mul_encoderMatrix F z _)).choose
  hVu := (exists_resetGate F z (C : Matrix.unitaryGroup (lam → F2) ℂ).property
    (encodedGate_mul_encoderMatrix F z _)).choose_spec.1
  hV := (exists_resetGate F z (C : Matrix.unitaryGroup (lam → F2) ℂ).property
    (encodedGate_mul_encoderMatrix F z _)).choose_spec.2

/-- **The data of the teleported measurement of `U_a`** in the block with the frame `F`. -/
noncomputable def StateData.teleData (A : StateData lam) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (a : ℕ) :
    TeleData S lam κ t :=
  TeleData.ofClifford F z hMin hd (A.meas a)

/-- The readout gates of the ancilla pair that is not used in a round of the measurement of
`U_a`. -/
noncomputable def StateData.resetData (A : StateData lam) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (a : ℕ) :
    ResetData S (A.teleData F z hMin hd a).Ubar :=
  Classical.choice (A.teleData F z hMin hd a).nonempty_resetData

/-- A round of the teleported measurement of `U_a` is a round of the measurement of `V P_a V†`
relative to the ideal decoder of the frame. -/
theorem StateData.isMeasRound_foldRound (A : StateData lam) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) (a : ℕ)
    {rd : ResetData S (A.teleData F z hMin hd a).Ubar}
    (b : FoldRound (A.teleData F z hMin hd a) rd) :
    (F.toIdealDecoder z hMin hd).IsMeasRound
      (conjOps (A.V : Matrix (lam → F2) (lam → F2) ℂ) A.genSeq a) b.faults b.outcome b.op := by
  have h1 : (A.teleData F z hMin hd a).dec = F.toIdealDecoder z hMin hd := rfl
  have h2 : (A.teleData F z hMin hd a).UL =
      conjOps (A.V : Matrix (lam → F2) (lam → F2) ℂ) A.genSeq a := A.coe_meas a
  have h3 : (A.teleData F z hMin hd a).UL ^ 2 = 1 := by
    change ((A.meas a : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ) ^ 2 = 1
    simpa [sq] using congrArg (fun g : _root_.Clifford lam =>
      ((g : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ))
      (A.meas_mul_self a)
  rw [← h1, ← h2]
  exact b.isMeasRound h3

/-! ### Lemma 13.5 -/

/-- **The measurements of a branch of the deterministic preparation of Lemma 13.5**: an EC branch
on any input, and `2 t + 1` rounds of the measurement of each `U_a` with EC branches between
them. -/
structure StateRec (𝔈 : ECFamily t) (A : StateData lam) (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1)) where
  /-- The input. -/
  ψ : (ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : (𝔈.gadget S).Branch
  /-- The rounds of the measurement of each operator. -/
  rounds : ∀ a : ℕ, ℕ → FoldRound (A.teleData F z hMin hd a) (A.resetData F z hMin hd a)
  /-- The EC branches between the rounds. -/
  ecs : ℕ → ℕ → (𝔈.gadget S).Branch

variable {𝔈 : ECFamily t} {A : StateData lam} {F : S.Frame lam κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight} {hd : S.DistGE (2 * t + 1)}

/-- The value reported by the round `i` of the measurement of `U_a`. -/
noncomputable def StateRec.bit (r : StateRec 𝔈 A F z hMin hd) (a i : ℕ) : ZMod 2 :=
  (r.rounds a i).outcome

/-- The outcomes of the measurements: for each `U_a` the majority of its rounds. -/
noncomputable def StateRec.outcomes (r : StateRec 𝔈 A F z hMin hd) : Fin A.R.rank → F2 :=
  fun a => qmaj t (r.bit a)

variable (𝔈 A F z hMin hd) in
/-- **A Kraus branch of the deterministic preparation of Lemma 13.5**: the measurements, and a
branch of the teleported Clifford gate `V Q V†` for their outcomes. -/
abbrev StateBranch := Σ r : StateRec 𝔈 A F z hMin hd, CliffBranch F z (A.corr r.outcomes) t

namespace StateBranch

/-- The output of the branch. -/
noncomputable def state (b : StateBranch 𝔈 A F z hMin hd) : (ι → F2) → ℂ :=
  b.2.2.op *ᵥ (IdealDecoder.measBlocks (fun a i => (b.1.rounds a i).op)
    (fun a i => (𝔈.gadget S).op (b.1.ecs a i)) t A.R.rank *ᵥ
      ((𝔈.gadget S).op b.1.ec₀ *ᵥ b.1.ψ))

/-- The faults of the branch: those of all its gadgets. -/
noncomputable def faults (b : StateBranch 𝔈 A F z hMin hd) : ℕ :=
  (𝔈.gadget S).faults b.1.ec₀ + (IdealDecoder.blockFaults (fun a i => (b.1.rounds a i).faults)
    (fun a i => (𝔈.gadget S).faults (b.1.ecs a i)) t A.R.rank + CliffBranch.faults b.2)

/-- **Lemma 13.5, deterministic clause, for every stabilizer code** of distance at least
`2 t + 1`: for `V ∈ C₃` and a stabilizer state `|ξ⟩`, every branch of the preparation satisfies
the preparation properties for `V|ξ⟩` (Definition 10.12) with as many faults as it has, whatever
its input and its measurement outcomes. The measured operators, the correction and the error
correction are those of the book; none of them is assumed to be transversal. -/
theorem isFTPrep (b : StateBranch 𝔈 A F z hMin hd) :
    (F.toIdealDecoder z hMin hd).IsFTPrep A.state (state b) (faults b) := by
  have hC := (congrArg (fun U => (F.toIdealDecoder z hMin hd).IsFTGate U b.2.2.op
    (CliffBranch.faults b.2)) (A.coe_corr b.1.outcomes)).mp
      (CliffBranch.isFTGate F z hMin hd b.2)
  have hv := fun y => correction_mulVec A.V.property A.isBasis_genSeq.isGeneratedBy A.hR A.hξ
    A.hξ0 b.1.bit (A.syndrome_corrPauli b.1.outcomes) y
  exact IdealDecoder.measBlocks_correct_isFTPrep_of_isMeasRound
    (Ubar := conjOps (A.V : Matrix (lam → F2) (lam → F2) ℂ) A.genSeq) (oA := b.1.bit)
    (fun a _ => by rw [pow_two, conjOps_mul_self A.V.property (A.isHermitian_genSeq a)])
    (fun a _ i _ => A.isMeasRound_foldRound F z hMin hd a (b.1.rounds a i))
    (fun a _ j _ => 𝔈.isFTEC F z hMin hd (b.1.ecs a j)) hC (𝔈.isFTEC F z hMin hd b.1.ec₀)
    hv b.1.ψ

/-- **The output of the preparation is near the encoded state `V|ξ⟩`** (Lemma 13.5): a branch with
`s ≤ t` faults outputs a state within `s` Pauli errors of it. -/
theorem state_mem_nearSpace (b : StateBranch 𝔈 A F z hMin hd) (hb : faults b ≤ t) :
    state b ∈ nearSpace (F.encoderMatrix z *ᵥ A.state) (faults b) :=
  Gadget.IsPrep.mem_nearSpace hMin ((Gadget.isPrep_iff_isFTPrep F z hMin hd).mpr (isFTPrep b)) hb

end StateBranch

end StabProtocol.Multi.Magic133.Det
