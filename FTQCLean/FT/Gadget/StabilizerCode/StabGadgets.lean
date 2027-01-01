/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.SteaneMagicTGadget

/-!
# Noisy gadgets of a stabilizer code

The gadgets shared by the protocols of Theorem 13.3 for CSS codes
(`FTQCLean.FT.Gadget.StabilizerCode.CSSProtocol`,
`FTQCLean.FT.Gadget.StabilizerCode.CSSMagicTGadget`) and for stabilizer codes
(`FTQCLean.FT.Gadget.StabilizerCode.StabProtocol`), each given by its Kraus branches: a measurement
record, a fault path and arbitrary fault operators on it.

* `KnillBranch`: Knill EC (`KnillBranch.isFTEC`);
* `CatRound`, `MeasBranch`: `2 t + 1` rounds of the cat-state measurement of a transversal operator
  `⨂ W_i` with `W_i² = 1`, interleaved with Knill EC (`MeasBranch.isFTMeas`, Lemma 13.5);
* `CliffBranch`: a logical Clifford operator of one block by Clifford teleportation
  (`CliffBranch.isFTGate`, Theorem 13.2);
* `TBranch`: the logical `T_j` by magic-state injection (`TBranch.isFTGate`);
* `ErrBranch`: storage.

The ancillas of the teleportation, magic-state and Knill gadgets are ideal encoded states followed
by a fault location on each qubit; the cat states are any states passing the `s`-filter of the cat
code. Every gadget has a fault-free branch (`nonempty_knillBranch`, `nonempty_cliffBranch`,
`nonempty_tBranch`, `CatRound.ideal`, `nonempty_errBranch`).

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Lemma 13.5, Theorem 13.2,
  Section 12.1.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace StabProtocol

open PauliFrame PauliFrame.ECCircuit SteaneMagicT

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### Knill error correction and cat-state measurements -/

/-- The Knill EC circuit of a stabilizer code. -/
noncomputable abbrev knill (S : StabCode ι) (mx mz : ι → F2) :=
  knillCircuit (Subtype.val : S.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) (idealPrep (bellState S)) mx mz

/-- **A Kraus branch of the noisy Knill EC gadget** of a stabilizer code: a measurement record, a
fault path and fault operators on it. -/
structure KnillBranch (S : StabCode ι) where
  /-- The record of the transversal Bell measurement. -/
  mx : ι → F2
  /-- The record of the transversal Bell measurement. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (knill S mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a Knill branch. -/
noncomputable def KnillBranch.op {S : StabCode ι} (b : KnillBranch S) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  (knill S b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- **One round of the cat-state measurement of a transversal operator**: a cat state passing the
`sc`-filter of the cat code, fault operators on the controlled gates of the sites `T` and on the
cat qubits of the sites `T'`, and the readout record `m`. -/
structure CatRound (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The cat state. -/
  γ : (ι → F2) → ℂ
  /-- The faults of the cat preparation. -/
  sc : ℕ
  hγ : γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) sc
  /-- The faulty controlled gates. -/
  T : Finset ι
  /-- The faults of the controlled gates. -/
  G : ι → Matrix (F2 × F2) (F2 × F2) ℂ
  hG : ∀ j ∉ T, G j = 1
  /-- The faulty readouts. -/
  T' : Finset ι
  /-- The faults of the readouts. -/
  M : ι → Matrix F2 F2 ℂ
  hM : ∀ j ∉ T', M j = 1
  /-- The readout record. -/
  m : ι → F2

/-- The bit reported by a round. -/
def CatRound.bit (c : CatRound ι) : F2 := ∑ j, c.m j

/-- The number of faults of a round. -/
def CatRound.faults (c : CatRound ι) : ℕ := c.sc + c.T.card + c.T'.card

/-- The fault-free round with the ideal cat state and the readout record `m`. -/
noncomputable def CatRound.ideal (m : ι → F2) : CatRound ι :=
  ⟨PauliFrame.CatMeasCircuit.catVec ι, 0, catVec_mem_filterSpace, ∅, fun _ => 1, fun _ _ => rfl,
    ∅, fun _ => 1, fun _ _ => rfl, m⟩

/-- **A Kraus branch of the repeated measurement of a transversal operator** (Lemma 13.5): rounds
interleaved with Knill EC branches. -/
structure MeasBranch (S : StabCode ι) where
  /-- The rounds. -/
  rounds : ℕ → CatRound ι
  /-- The EC branches between the rounds. -/
  ecs : ℕ → KnillBranch S

variable {S : StabCode ι}

/-- The Kraus operator of a measurement branch with `2 t + 1` rounds of the cat-state
measurement of the transversal operator `⨂ W_i`. -/
noncomputable def MeasBranch.op (t : ℕ) (W : ι → Matrix F2 F2 ℂ) (b : MeasBranch S) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  repProd (fun i => round W (b.rounds i).γ (b.rounds i).G (b.rounds i).M (b.rounds i).m)
    (fun j => (b.ecs j).op) (2 * t)

/-- The outcome of a measurement branch: the majority of the reported bits. -/
noncomputable def MeasBranch.outcome (t : ℕ) (b : MeasBranch S) : F2 :=
  majority (2 * t + 1) fun i => (b.rounds i).bit

/-- The number of faults of a measurement branch. -/
def MeasBranch.faults (t : ℕ) (b : MeasBranch S) : ℕ :=
  ∑ i ∈ range (2 * t + 1), (b.rounds i).faults + ∑ j ∈ range (2 * t), (b.ecs j).Φ.card

/-- If every round reports the bit `c`, so does the measurement. -/
theorem MeasBranch.outcome_eq_of_bit {b : MeasBranch S} {c : F2} (h : ∀ i, (b.rounds i).bit = c)
    (t : ℕ) : b.outcome t = c :=
  majority_eq (by simp [h])

/-- A branch of the storage gadget: the transversal identity followed by an error on at most `s`
qubits. -/
structure ErrBranch (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The error. -/
  E : Matrix (ι → F2) (ι → F2) ℂ
  /-- The bound on its support. -/
  s : ℕ
  hE : E ∈ siteErrors (fun _ : ι => F2) s

/-! ### Logical gates -/

variable {k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The logical Hadamard `H_j` as a Clifford operator. -/
noncomputable def hadC (j : Fin k) : _root_.Clifford (Fin k) :=
  ⟨⟨Clifford.hadamard j, Clifford.hadamard_mem_unitaryGroup j⟩, Clifford.hadamard_mem_clifford j⟩

/-- The Clifford-teleportation circuit of a logical Clifford operator of one block
(Theorem 13.2). -/
noncomputable abbrev cliffCircuit (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (C : _root_.Clifford (Fin k)) (mx mz : ι → F2) :=
  teleCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame C) (idealPrep (cliffordAncState S
      (encodedGate F z ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) :
        Matrix (Fin k → F2) (Fin k → F2) ℂ)))) mx mz

/-- A Kraus branch of a teleported Clifford gadget of one block. -/
structure CliffBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (C : _root_.Clifford (Fin k)) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (cliffCircuit F z C mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a Clifford branch. -/
noncomputable def CliffBranch.op {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState}
    {C : _root_.Clifford (Fin k)} (b : CliffBranch F z C) : Matrix (ι → F2) (ι → F2) ℂ :=
  (cliffCircuit F z C b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- The magic-state injection circuit of the logical `T_j`. -/
noncomputable abbrev tCircuit (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (j : Fin k) (mx mz mx' mz' : ι → F2) :=
  magicCircuit F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz mx' mz'

/-- A Kraus branch of the `T_j` gadget. -/
structure TBranch (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The records. -/
  mx' : ι → F2
  /-- The records. -/
  mz' : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι) →
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (tCircuit F z j mx mz mx' mz').IsFaultFamily Φ N

/-- The Kraus operator of a `T_j` branch. -/
noncomputable def TBranch.op {F : S.Frame (Fin k) κ} {z : F.toLogicalFrame.ZeroState}
    {j : Fin k} (b : TBranch F z j) : Matrix (ι → F2) (ι → F2) ℂ :=
  (tCircuit F z j b.mx b.mz b.mx' b.mz').krausOp (A := fun _ => Unit) (fun l _ => b.N l)
    fun _ => ()

/-! ### Fault tolerance of the gadgets -/

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))

/-- The Knill EC gadget of a stabilizer code is fault-tolerant (Theorem 12.6 in Hilbert space). -/
theorem KnillBranch.isFTEC (b : KnillBranch S) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.op b.Φ.card :=
  StabCode.Frame.knillCircuit_isFTEC S hd F z hMin b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-- **Lemma 13.5 for a stabilizer code**: if `⨂ W_i` (`W_i² = 1`) acts on the encoder as `Ū`, every
Kraus operator of its repeated cat-state measurement satisfies the MCP for the measurement of
`Ū`. -/
theorem MeasBranch.isFTMeas {W : ι → Matrix F2 F2 ℂ} (hW : ∀ i, W i * W i = 1)
    {Ubar : Matrix (Fin k → F2) (Fin k → F2) ℂ}
    (hU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * Ubar) (b : MeasBranch S) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (logProj Ubar (b.outcome t)) (b.op t W)
      (b.faults t) :=
  F.catRounds_isFTMeas z hMin hd hW hU
    (fun i => (b.rounds i).hγ) (fun i => (b.rounds i).hG) (fun i => (b.rounds i).hM)
    (fun i => (b.rounds i).m) (fun j _ => (b.ecs j).isFTEC F z hMin hd)

/-- **A teleported Clifford operator of a block of a stabilizer code is fault-tolerant**
(Theorem 13.2). -/
theorem CliffBranch.isFTGate {C : _root_.Clifford (Fin k)} (b : CliffBranch F z C) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (Fin k → F2) ℂ) : Matrix (Fin k → F2) (Fin k → F2) ℂ)
      b.op b.Φ.card :=
  teleCircuit_clifford_isFTGate S hd F z hMin C b.mx b.mz (A := fun _ => Unit)
    (fun _ => b.isFault) _

/-- **The magic-state injection of `T_j` for a stabilizer code is fault-tolerant.** -/
theorem TBranch.isFTGate {j : Fin k} (b : TBranch F z j) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.op b.Φ.card :=
  magicCircuit_tGate_isFTGate S hd F z hMin j b.mx b.mz b.mx' b.mz'
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-! ### The fault-free branches -/

/-- Knill EC has a branch without faults. -/
theorem nonempty_knillBranch (S : StabCode ι) : Nonempty (KnillBranch S) :=
  ⟨⟨0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩

omit [Fintype κ] [DecidableEq κ] in
/-- A teleported Clifford gadget has a branch without faults. -/
theorem nonempty_cliffBranch (C : _root_.Clifford (Fin k)) : Nonempty (CliffBranch F z C) :=
  ⟨⟨0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩

omit [Fintype κ] [DecidableEq κ] in
/-- The `T_j` gadget has a branch without faults. -/
theorem nonempty_tBranch (j : Fin k) : Nonempty (TBranch F z j) :=
  ⟨⟨0, 0, 0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
    fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩

/-- Storage has a branch without error. -/
theorem nonempty_errBranch : Nonempty (ErrBranch ι) := ⟨⟨1, 0, one_mem_siteErrors 0⟩⟩

end StabProtocol
