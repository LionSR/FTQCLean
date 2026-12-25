/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordMeasurement
import FTQCLean.FT.GeneralCode.CliffordTUniversal
import FTQCLean.FT.ExRec.HilbertSteaneMB
import FTQCLean.FT.HilbertFlagMeasurement
import FTQCLean.FT.HilbertMagicInjection

/-!
# Theorem 13.3 for the Steane code: a universal fault-tolerant protocol from Hilbert gadgets

This file assembles a `QCode.FTProtocol` (Definition 10.5) for the 7-qubit Steane code, `t = 1`,
one logical qubit per block, entirely from noisy Hilbert-space gadgets of the library whose
faults are arbitrary operators (Kraus operators of arbitrary CP maps) on the faulty locations:

* **preparation**: the encoded `H`-type magic state `magicH`, prepared by Lemma 13.5
  (`steane_catHadamard_isFTPrep_magicH`): Knill EC on an arbitrary input, then three rounds of the
  cat-state measurement of `H^⊗7` interleaved with two Knill EC gadgets, post-selected on the
  majority `0`;
* **measurement**: the logical Hadamard `H̄` (outcomes `F2`, projectors `(1 ± H̄)/2`), by
  Lemma 13.5 (`steane_catHadamard_isFTMeas`) with Knill EC between the rounds;
* **single-block gates**: `H̄` by the transversal `H^⊗7` followed by arbitrary errors
  (`StabCode.Frame.transversal1_isFTGate`), and `T̄` by the `C_3` gate-teleportation circuit
  (`PauliFrame.ECCircuit.magicCircuit_tGate_isFTGate`);
* **two-block gate**: the transversal `CNOT` with arbitrary two-qubit faults
  (`QCode.IdealDecoder.transversal_isFTBlockGate` with `HilbertMB.Stab.blkCX_mul_encoder`);
* **universality**: `QCode.isUniversal_hadamard_tGate_cnot_fin1`;
* **storage**: the idle block followed by arbitrary errors;
* **error correction**: Knill EC (`StabCode.Frame.knillCircuit_isFTEC`).

## Main results

* `SteaneFTProtocol.protocol`: the protocol for a frame with the transversal logical operators.
* `SteaneFTProtocol.nonempty_ftProtocol`: **a universal fault-tolerant protocol in the sense of
  Definition 10.5 exists for the Steane code** (Theorem 13.3 for this code).

## Restrictions

The branches of each gadget are its Kraus operators for every choice of fault path and of
arbitrary fault operators on it (each location carrying one Kraus operator: `A l = Unit` in
`IsKrausFault`, which loses nothing since a Kraus operator of a noisy gadget is one choice of a
Kraus operator per location). As in the library's Knill and magic-state gadgets, the ancilla
Bell pairs and `(I ⊗ T̄)|Φ̄⟩` are ideal states followed by a fault location on each qubit, and the
cat states of the measurement are any states passing the `s`-filter of the cat code. The magic
state preparation of the protocol's preparation gadget uses Lemma 13.5; feeding it into the
ancilla of the `T` gadget (Protocol 13.4) is not done here.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5,
  Theorem 13.3, Lemma 13.5, Section 13.3.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace SteaneFTProtocol

open PauliFrame PauliFrame.ECCircuit HilbertStrip.CodeSim

/-- The two-block `CNOT` of `QCode.isUniversal_hadamard_tGate_cnot_fin1` is the `CNOT` between
two blocks of the library. -/
theorem cnotFin1_eq_blkCX :
    cnotFin1 = HilbertMB.Stab.blkCX (0 : Fin 2) 1 (Fin 1 → F2) := by
  ext σ τ
  simp only [cnotFin1, Matrix.reindex_apply, Matrix.submatrix_apply, Clifford.cnot,
    HilbertMB.Stab.blkCX, HilbertMB.Stab.blkCXBits, Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff, Fin.forall_fin_two, Fin.forall_fin_one, Function.update_apply,
    Equiv.piCongrRight_symm_apply, Pi.map_apply, fin1Equiv, Equiv.symm_symm,
    Equiv.funUnique_apply]
  simp

/-! ### The gadgets -/

/-- The Knill EC circuit of the Steane code. -/
noncomputable abbrev knill (mx mz : Fin 7 → F2) :=
  knillCircuit (Subtype.val : Steane713.code.hat → Symp (Fin 7) F2)
    (minWeightSympDecoder Subtype.val) (idealPrep (bellState Steane713.code)) mx mz

/-- **A Kraus branch of the noisy Knill EC gadget**: a measurement record, a fault path and fault
operators on it. -/
structure KnillBranch where
  /-- The record of the transversal Bell measurement. -/
  mx : Fin 7 → F2
  /-- The record of the transversal Bell measurement. -/
  mz : Fin 7 → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc (Fin 7) (Fin 2 × Fin 7))
  /-- The fault operators. -/
  N : KnillLoc (Fin 7) (Fin 2 × Fin 7) → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ
  isFault : (knill mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a Knill branch. -/
noncomputable def KnillBranch.op (b : KnillBranch) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  (knill b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}

theorem KnillBranch.isFTEC (b : KnillBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTEC b.op b.Φ.card :=
  StabCode.Frame.knillCircuit_isFTEC Steane713.code steane_distGE F z hMin b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-- **One round of the cat-state measurement of `H^⊗7`**: a cat state passing the `sc`-filter of
the cat code, fault operators on the controlled Hadamards of the sites `T` and on the cat qubits
of the sites `T'`, and the readout record `m`. -/
structure CatRound where
  /-- The cat state. -/
  γ : (Fin 7 → F2) → ℂ
  /-- The faults of the cat preparation. -/
  sc : ℕ
  hγ : γ ∈ filterSpace (X := fun _ : Fin 7 => F2) (catCode (Fin 7)) sc
  /-- The faulty controlled gates. -/
  T : Finset (Fin 7)
  /-- The faults of the controlled gates. -/
  G : Fin 7 → Matrix (F2 × F2) (F2 × F2) ℂ
  hG : ∀ j ∉ T, G j = 1
  /-- The faulty readouts. -/
  T' : Finset (Fin 7)
  /-- The faults of the readouts. -/
  M : Fin 7 → Matrix F2 F2 ℂ
  hM : ∀ j ∉ T', M j = 1
  /-- The readout record. -/
  m : Fin 7 → F2

/-- The Kraus operator of a round. -/
noncomputable def CatRound.op (c : CatRound) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  round (fun _ => hadOne) c.γ c.G c.M c.m

/-- The bit reported by a round. -/
def CatRound.bit (c : CatRound) : F2 := ∑ j, c.m j

/-- The number of faults of a round. -/
def CatRound.faults (c : CatRound) : ℕ := c.sc + c.T.card + c.T'.card

/-- **A Kraus branch of the repeated measurement of `H̄`** (Lemma 13.5): three rounds interleaved
with two Knill EC branches. -/
structure MeasBranch where
  /-- The rounds. -/
  rounds : ℕ → CatRound
  /-- The EC branches between the rounds. -/
  ecs : ℕ → KnillBranch

/-- The Kraus operator of a measurement branch. -/
noncomputable def MeasBranch.op (b : MeasBranch) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  repProd (fun i => (b.rounds i).op) (fun j => (b.ecs j).op) (2 * 1)

/-- The outcome of a measurement branch: the majority of the reported bits. -/
noncomputable def MeasBranch.outcome (b : MeasBranch) : F2 :=
  majority (2 * 1 + 1) fun i => (b.rounds i).bit

/-- The number of faults of a measurement branch. -/
def MeasBranch.faults (b : MeasBranch) : ℕ :=
  ∑ i ∈ range (2 * 1 + 1), (b.rounds i).faults + ∑ j ∈ range (2 * 1), (b.ecs j).Φ.card

/-- **A Kraus branch of the preparation of `magicH`**: Knill EC on an arbitrary input, a
measurement branch, post-selected on the outcome `0`. -/
structure PrepBranch where
  /-- The input. -/
  ψ : (Fin 7 → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : KnillBranch
  /-- The measurement branch. -/
  meas : MeasBranch
  outcome_eq : meas.outcome = 0

/-- A Kraus branch of the `T` gadget (the `C_3` gate-teleportation circuit). -/
structure TBranch (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) where
  /-- The records. -/
  mx : Fin 7 → F2
  /-- The records. -/
  mz : Fin 7 → F2
  /-- The records. -/
  mx' : Fin 7 → F2
  /-- The records. -/
  mz' : Fin 7 → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc (Fin 7) (Fin 2 × Fin 7) ⊕ KnillLoc (Fin 7) (Fin 2 × Fin 7))
  /-- The fault operators. -/
  N : KnillLoc (Fin 7) (Fin 2 × Fin 7) ⊕ KnillLoc (Fin 7) (Fin 2 × Fin 7) →
    Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ
  isFault : (magicCircuit F z (Clifford.tGate_mem_hierarchy_three (0 : Fin 1))
    (Subtype.val : Steane713.code.hat → Symp (Fin 7) F2) (minWeightSympDecoder Subtype.val)
      mx mz mx' mz').IsFaultFamily Φ N

/-- The Kraus operator of a `T` branch. -/
noncomputable def TBranch.op (b : TBranch F z) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  (magicCircuit F z (Clifford.tGate_mem_hierarchy_three (0 : Fin 1))
    (Subtype.val : Steane713.code.hat → Symp (Fin 7) F2) (minWeightSympDecoder Subtype.val)
      b.mx b.mz b.mx' b.mz').krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- A Kraus branch of the transversal `CNOT` gadget between two blocks: a fault path, a bound on
its size and fault operators on the pairs of qubits of the path. -/
structure CXBranch where
  /-- The fault path. -/
  Φ : Finset (Fin 7)
  /-- The bound on the number of faults. -/
  s : ℕ
  hΦ : Φ.card ≤ s
  /-- The fault operators. -/
  Fo : Fin 7 → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ
  hF : ∀ i ∉ Φ, Fo i = 1

/-- The Kraus operator of a `CNOT` branch. -/
noncomputable def CXBranch.op (b : CXBranch) :
    Matrix (Fin 2 → Fin 7 → F2) (Fin 2 → Fin 7 → F2) ℂ :=
  transversalOp (X := fun _ : Fin 7 => F2) fun i =>
    b.Fo i * HilbertMB.Stab.blkCX (0 : Fin 2) 1 F2

/-- A branch of a gadget made of a transversal unitary followed by an error on at most `s`
qubits. -/
structure ErrBranch where
  /-- The error. -/
  E : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ
  /-- The bound on its support. -/
  s : ℕ
  hE : E ∈ siteErrors (fun _ : Fin 7 => F2) s

theorem hadOne_unitary : hadOne ∈ Matrix.unitaryGroup F2 ℂ := by
  have hH : hadOneᴴ = hadOne := by
    ext a b
    simp only [hadOne, FlagHilbert.hadA, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul',
      star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_comm a b]
    congr 1
    rcases F2.eq_zero_or_eq_one (b * a) with h | h <;> simp [h, sgn_zero, sgn_one]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hH, hadOne_mul_self]

theorem one_unitary : (1 : Matrix F2 F2 ℂ) ∈ Matrix.unitaryGroup F2 ℂ :=
  Submonoid.one_mem _

theorem magicH_ne_zero : magicH ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [magicH, Matrix.mulVec, dotProduct, logProj, sgn_zero, one_smul, Pi.zero_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Pi.single_apply] at h0
  rw [Finset.sum_eq_single (0 : Fin 1 → F2) (fun b _ hb => by simp [hb]) (by simp)] at h0
  simp only [↓reduceIte, mul_one, Matrix.one_apply_eq, hBar,
    HilbertStrip.CodeSim.hadamard_one_apply, Pi.zero_apply, mul_zero, sgn_zero] at h0
  have hpos : (0 : ℝ) < 1 + (Real.sqrt 2)⁻¹ := by positivity
  have : (1 / 2 : ℂ) * (1 + ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (((1 / 2) * (1 + (Real.sqrt 2)⁻¹) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_eq_zero] at h0
  linarith

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
theorem hU_hadOne : FT.transversal1 (fun _ : Fin 7 => hadOne) * F.encoderMatrix z =
    F.encoderMatrix z * Clifford.hadamard (0 : Fin 1) := by
  rw [FT.transversal1, ← hadMat_eq_piKron]
  exact hadMat_mul_encoderMatrix F hZ hX z

include hZ hX in
theorem MeasBranch.isFTMeas (b : MeasBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTMeas (logProj hBar b.outcome) b.op b.faults := by
  unfold MeasBranch.outcome MeasBranch.op MeasBranch.faults CatRound.faults CatRound.bit
    CatRound.op
  exact steane_catHadamard_isFTMeas F hZ hX z hMin (fun i => (b.rounds i).hγ)
    (fun i => (b.rounds i).hG) (fun i => (b.rounds i).hM) (fun i => (b.rounds i).m)
    (fun j _ => (b.ecs j).isFTEC)

include hZ hX in
theorem PrepBranch.isFTPrep (b : PrepBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicH (b.meas.op *ᵥ (b.ec₀.op *ᵥ b.ψ))
      (b.ec₀.Φ.card + b.meas.faults) := by
  have hmaj := b.outcome_eq
  unfold MeasBranch.outcome CatRound.bit at hmaj
  unfold MeasBranch.op MeasBranch.faults CatRound.faults CatRound.op
  exact steane_catHadamard_isFTPrep_magicH F hZ hX z hMin
    (fun i => (b.meas.rounds i).hγ) (fun i => (b.meas.rounds i).hG)
    (fun i => (b.meas.rounds i).hM) (fun i => (b.meas.rounds i).m) hmaj
    (fun j _ => (b.meas.ecs j).isFTEC) b.ec₀.isFTEC b.ψ

theorem TBranch.isFTGate (b : TBranch F z) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTGate (Clifford.tGate (0 : Fin 1)) b.op
      b.Φ.card :=
  magicCircuit_tGate_isFTGate Steane713.code steane_distGE F z hMin 0
    b.mx b.mz b.mx' b.mz' (A := fun _ => Unit) (fun _ => b.isFault) _

include hZ hX in
theorem ErrBranch.isFTGate_hadamard (b : ErrBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTGate (Clifford.hadamard (0 : Fin 1))
      (b.E * FT.transversal1 (fun _ => hadOne)) b.s :=
  F.transversal1_isFTGate z hMin steane_distGE (fun _ => hadOne_unitary) (hU_hadOne hZ hX) b.hE

/-! ### The protocol -/

variable (F z hMin)

/-- **A universal fault-tolerant protocol for the Steane code from noisy Hilbert-space gadgets**
(Definition 10.5, Theorem 13.3, `t = 1`), for a frame of least weight with the transversal
logical operators. -/
noncomputable def protocol : FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2) where
  dec := F.toIdealDecoder z hMin steane_distGE
  prepState := magicH
  prepState_ne_zero := magicH_ne_zero
  prep := ⟨PrepBranch, fun b => b.meas.op *ᵥ (b.ec₀.op *ᵥ b.ψ),
    fun b => b.ec₀.Φ.card + b.meas.faults⟩
  prep_ft b := b.isFTPrep hZ hX
  Outcome := F2
  measProj := logProj hBar
  measProj_isHermitian := logProj_isHermitian (Clifford.hadamard_conjTranspose (0 : Fin 1))
  measProj_mul_self := logProj_mul_self (Clifford.hadamard_mul_self (0 : Fin 1))
  sum_measProj := by
    rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]
    exact logProj_zero_add_one hBar
  Residual := Fin 7 → F2
  meas := ⟨MeasBranch, MeasBranch.outcome, MeasBranch.op, MeasBranch.faults⟩
  meas_ft b := b.isFTMeas hZ hX
  Gate₁ := Bool
  gate₁Logical := hadamardOrTFin1
  gate₁ g := match g with
    | false => ⟨ErrBranch, fun b => b.E * FT.transversal1 (fun _ => hadOne), ErrBranch.s⟩
    | true => ⟨TBranch F z, TBranch.op, fun b => b.Φ.card⟩
  gate₁_ft g b := match g, b with
    | false, b => ErrBranch.isFTGate_hadamard hZ hX b
    | true, b => TBranch.isFTGate b
  Gate := Unit
  arity _ := 2
  gateLogical _ := cnotFin1
  gate _ := ⟨CXBranch, CXBranch.op, CXBranch.s⟩
  gate_ft _ b := by
    rw [cnotFin1_eq_blkCX]
    exact (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
      (fun _ => HilbertMB.Stab.blkCX_unitary PauliFrame.f2_add_self (by decide))
      (HilbertMB.Stab.blkCX_mul_encoder F hZ hX z (by decide)) b.hΦ b.hF
  universal := isUniversal_hadamard_tGate_cnot_fin1
  storage := ⟨ErrBranch, fun b => b.E * FT.transversal1 (fun _ => 1), ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin steane_distGE (fun _ => one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨KnillBranch, KnillBranch.op, fun b => b.Φ.card⟩
  ec_ft b := b.isFTEC
  switch := none

/-! ### Fault-free branches exist (non-vacuity) -/

omit [Fintype κ] [DecidableEq κ] in
/-- **Every gadget of the protocol has a branch**: the fault-free branches (empty fault paths,
the ideal cat state, all readout records `0`), so none of the fault-tolerance properties of
`protocol` holds vacuously. -/
theorem nonempty_branches :
    Nonempty PrepBranch ∧ Nonempty MeasBranch ∧ Nonempty KnillBranch ∧
      Nonempty (TBranch F z) ∧ Nonempty CXBranch ∧ Nonempty ErrBranch := by
  have kb : KnillBranch := ⟨0, 0, ∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩
  let cr : CatRound := ⟨PauliFrame.CatMeasCircuit.catVec (Fin 7), 0, catVec_mem_filterSpace,
    ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩
  let mb : MeasBranch := ⟨fun _ => cr, fun _ => kb⟩
  have hmb : mb.outcome = 0 := by
    refine majority_eq (t := 1) ?_
    have : (Finset.range (2 * 1 + 1)).filter (fun i => (mb.rounds i).bit ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
      simp [mb, cr, CatRound.bit]
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  refine ⟨⟨⟨0, kb, mb, hmb⟩⟩, ⟨mb⟩, ⟨kb⟩, ⟨⟨0, 0, 0, 0, ∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩,
    ⟨⟨∅, 0, le_rfl, fun _ => 1, fun _ _ => rfl⟩⟩,
    ⟨⟨1, 0, one_mem_siteErrors 0⟩⟩⟩

/-- **Theorem 13.3 for the Steane code**: a universal fault-tolerant protocol in the sense of
Definition 10.5 (`t = 1`, one logical qubit per block) exists, built from noisy Hilbert-space
gadgets with arbitrary CP faults. -/
theorem nonempty_ftProtocol : Nonempty (FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2)) := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  exact ⟨protocol F z hMin hZ hX⟩

end SteaneFTProtocol
