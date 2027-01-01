/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CliffordMeasurement.MagicProtocol
import FTQCLean.FT.Gadget.TeleportedClifford.ShorMagic

/-!
# Theorem 13.3 with Shor error correction and a deterministically prepared magic ancilla

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 (§13.3): every
stabilizer code of distance at least `2 t + 1` has a universal fault-tolerant protocol. The
gadgets are those of the proof in the book.

* Error correction is Shor error correction with verified cat states (Theorem 12.3), or Knill
  error correction (Theorem 12.6); the construction takes any fault-tolerant family of
  error-correction gadgets, and uses it as the error correction of the protocol, between the
  rounds of the measurements, and in the preparation of the magic ancilla, there for the code of
  two blocks.
* The preparation of `|0̄…0̄⟩` and the logical `H`, `CNOT` within a block and between two blocks
  are the teleported gadgets of Theorem 13.2 with ancillas prepared from verified cat states
  (Theorem 13.1).
* The gate `T_j` is teleported through the magic ancilla prepared by the deterministic clause of
  Lemma 13.5 on two blocks of the code (`StabProtocol.Multi.Magic133.Det.MagicBranch`): for every
  generator `P_a` of the stabilizer of the Bell state, `2 t + 1` rounds of the measurement of
  `T_j P_a T_j†`, with error correction between them, and one correction `T_j Q T_j†` by a
  teleported Clifford gate. No outcome of these measurements is discarded.
* Storage is a wait location on every qubit, for any number of time steps.

A gadget is given by its Kraus branches, each with its number of faults; a branch covers every
choice of the measurement outcomes and arbitrary completely positive maps at its faulty locations.
The only outcomes that are discarded are those of the verification of the cat states, which are
prepared again when a check fails, as in Section 12.1.3.

## Main definitions

* `StabProtocol.Multi.Magic133.Det.ECTBranch`: the Kraus branches of the `T_j` gadget.
* `StabProtocol.Multi.Magic133.Det.protocolEC`: the protocol for a family of error-correction
  gadgets.

## Main statements

* `StabProtocol.Multi.Magic133.Det.exists_protocol_ec`: Theorem 13.3, for every fault-tolerant
  family of error-correction gadgets and every number of time steps of storage.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_shor`: Theorem 13.3 with Shor error correction.
* `StabProtocol.Multi.Magic133.Det.exists_protocol_knill`: Theorem 13.3 with Knill error
  correction.
-/

open Finset Matrix QCode CliffordCat

namespace StabProtocol.Multi.Magic133.Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla SteaneMagicT ShorPrepared VerPrepared
open Distill134 MagicPrep Magic133Det DistillGadget

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : StabCode ι} {k : ℕ}
  {κ : Type} [Fintype κ] [DecidableEq κ] {F : S.Frame (Fin k) κ}
  {z : F.toLogicalFrame.ZeroState} {j : Fin k} {t : ℕ}

/-! ### The gadget of the gate `T` -/

/-- The data of a branch of the `T_j` gadget: the branch of the deterministic preparation of the
magic ancilla, the Bell record of the teleportation through it, and the data of the teleported
Clifford correction. -/
structure ECMagicRec (𝔈 : ECFamily t) (B : TwoBlockFrame F) (hd : S.DistGE (2 * t + 1))
    (j : Fin k) where
  /-- The branch of the preparation of the magic ancilla. -/
  prep : MagicBranch 𝔈 B hd j
  /-- The record of the first Bell measurement. -/
  mx : ι → F2
  /-- The record of the first Bell measurement. -/
  mz : ι → F2
  /-- The data of the teleported Clifford correction. -/
  corr : VerTeleRec ι

variable (z) in
/-- **A Kraus branch of the `T_j` gadget** (Theorem 13.3, Protocol 13.1): the preparation of the
magic ancilla by Lemma 13.5, the teleportation through it, and the teleported Clifford
correction with an ancilla prepared from verified cat states. -/
abbrev ECTBranch (𝔈 : ECFamily t) (B : TwoBlockFrame F) (hd : S.DistGE (2 * t + 1)) (j : Fin k) :=
  Σ r : ECMagicRec 𝔈 B hd j, KBranch (verMagic F z (Clifford.tGate_mem_hierarchy_three j)
    (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (r.prep.state z) t r.corr.r r.mx r.mz r.corr.mx r.corr.mz)

/-- The faults of a branch of the `T_j` gadget: those of the preparation of the magic ancilla,
those of the teleportations, and those of the cat verifications of the correction ancilla. -/
noncomputable def ECTBranch.faults {𝔈 : ECFamily t} {B : TwoBlockFrame F}
    {hd : S.DistGE (2 * t + 1)} (b : ECTBranch z 𝔈 B hd j) : ℕ :=
  b.1.prep.faults + b.2.Φ.card + b.1.corr.r.catFaults
    (stateStab (corrAnc F z (Clifford.tGate_mem_hierarchy_three j)
      (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) b.1.mx b.1.mz)) t

variable (F z) (hMin : F.IsMinWeight) (hd : S.DistGE (2 * t + 1))

/-- **The `T_j` gadget is fault-tolerant** (Theorem 13.3, Definitions 10.10 and 10.11), whatever
the fault-tolerant family of error-correction gadgets in the preparation of its magic ancilla. -/
theorem ECTBranch.isFTGate {𝔈 : ECFamily t} {B : TwoBlockFrame F} (b : ECTBranch z 𝔈 B hd j) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate j) b.2.op (ECTBranch.faults b) := by
  by_cases h : b.1.prep.faults ≤ t
  · exact (Gadget.isGa_iff_isFTGate F z hMin hd).mp
      (verMagic_hilbert_isGa S hd F z hMin (Clifford.tGate_mem_hierarchy_three j)
        (b.1.prep.state_mem_nearSpace z h) b.1.corr.r b.1.mx b.1.mz b.1.corr.mx b.1.corr.mz
        (A := fun _ => Unit) (fun _ => b.2.isFault) _)
  · have hgt : t < ECTBranch.faults b := by unfold ECTBranch.faults; omega
    exact ⟨fun _ hr => absurd hr (by omega), fun _ hr => absurd hr (by omega)⟩

/-! ### The protocol -/

variable [NeZero k]

/-- **The protocol of Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block**
(Definition 10.5), for a fault-tolerant family `𝔈` of error-correction gadgets and `m` time steps
of storage. The gate `T_j` is teleported through a magic ancilla prepared by the deterministic
clause of Lemma 13.5 (`ECTBranch`). -/
noncomputable def protocolEC (𝔈 : ECFamily t) (m : ℕ) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (B : TwoBlockFrame F) : FTProtocol S.codeSpace t (Fin k → F2) where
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
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨VerCliffBranch F z (hadC j) t, fun b => b.2.op, VerCliffBranch.faults⟩
    | Sum.inr (Sum.inl j) => ⟨ECTBranch z 𝔈 B hd j, fun b => b.2.op, ECTBranch.faults⟩
    | Sum.inr (Sum.inr p) => ⟨VerCliffBranch F z (cnotC p) t, fun b => b.2.op,
        VerCliffBranch.faults⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => VerCliffBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inl _), b => ECTBranch.isFTGate F z hMin hd b
    | Sum.inr (Sum.inr _), b => VerCliffBranch.isFTGate F z hMin hd b
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨VerCXBranch B.F₂ B.z₂ g.1 g.2 t,
    fun b => b.2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm,
    VerCXBranch.faults⟩
  gate_ft _ b := VerCXBranch.isFTBlockGate F z hMin hd B.F₂ B.z₂ B.hMin₂ B.hF₂ b
  universal := isUniversal_blocks
  storage := waitGadget ι m
  storage_ft b := waitGadget_isFTGate F z hMin hd m b
  ec := 𝔈.gadget S
  ec_ft b := 𝔈.isFTEC F z hMin hd b
  switch := none

end Gadgets

/-! ### Existence -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 13.3 (Gottesman) for every fault-tolerant error correction**: let `S` be a stabilizer
code with `k ≥ 1` logical qubits and distance at least `2 t + 1`, `𝔈` a family of fault-tolerant
error-correction gadgets, and `m` a number of time steps. There is a universal fault-tolerant
protocol for `S` whose error correction is that of `𝔈`, whose storage is `m` time steps of wait
locations, whose measurement interleaves verified cat measurements of the `Z̄_j` with the error
correction of `𝔈`, and whose gate `T_j`, for every `j`, is teleported through a magic ancilla
prepared by the deterministic clause of Lemma 13.5 with the error correction of `𝔈` for two
blocks of the code. The other ancillas of the gadgets are prepared from verified cat states, and no
outcome is discarded except in the verification of the cat states. -/
theorem exists_protocol_ec (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (𝔈 : ECFamily t) (m : ℕ) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (f : Fin k → F2)
      (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (B : TwoBlockFrame F) (P : FTProtocol S.codeSpace t (Fin k → F2)) (g : Fin k → P.Gate₁),
        P = protocolEC F z hMin hd 𝔈 m hf B ∧
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.prep = ⟨VerZeroBranch F z t, fun b => b.2.op, VerZeroBranch.faults⟩ ∧
        P.ec = 𝔈.gadget S ∧ P.storage = waitGadget ι m ∧
        ∀ j : Fin k, P.gate₁Logical (g j) = Clifford.tGate j ∧
          P.gate₁ (g j) = ⟨ECTBranch z 𝔈 B hd j, fun b => b.2.op, ECTBranch.faults⟩ := by
  have hι := nonempty_of_numLogical S hk
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨B⟩ := nonempty_twoBlockFrame F
  exact ⟨hι, F, z, hMin, f, hf, B, protocolEC F z hMin hd 𝔈 m hf B,
    fun j => Sum.inr (Sum.inl j), rfl, rfl, rfl, rfl, rfl, fun j => ⟨rfl, rfl⟩⟩

/-- **Theorem 13.3 (Gottesman) with Shor error correction** (Theorem 12.3): every stabilizer code
with `k ≥ 1` logical qubits and distance at least `2 t + 1` has a universal fault-tolerant
protocol whose error correction, also inside its measurement and inside the deterministic
preparation of its magic ancillas, is Shor error correction with verified cat states. -/
theorem exists_protocol_shor (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (m : ℕ) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : TwoBlockFrame F) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : Fin k → P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.ec = ⟨VerShorECBranch S t, fun b => b.2.op, VerShorECBranch.faults⟩ ∧
        P.storage = waitGadget ι m ∧
        ∀ j : Fin k, P.gate₁Logical (g j) = Clifford.tGate j ∧
          P.gate₁ (g j) = ⟨ECTBranch z (shorEC t) B hd j, fun b => b.2.op, ECTBranch.faults⟩ := by
  obtain ⟨hι, F, z, hMin, -, -, B, P, g, -, hdec, -, hec, hst, hT⟩ :=
    exists_protocol_ec S hk hd (shorEC t) m
  exact ⟨hι, F, z, hMin, B, P, g, hdec, hec, hst, hT⟩

/-- **Theorem 13.3 (Gottesman) with Knill error correction** (Theorem 12.6): the same protocol,
with Knill error correction through Bell pairs prepared from verified cat states. -/
theorem exists_protocol_knill (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) (m : ℕ) :
    ∃ (_ : Nonempty ι) (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (B : TwoBlockFrame F) (P : FTProtocol S.codeSpace t (Fin k → F2))
      (g : Fin k → P.Gate₁),
        P.dec = F.toIdealDecoder z hMin hd ∧
        P.ec = ⟨VerKnillBranch S t, fun b => b.2.op, VerKnillBranch.faults⟩ ∧
        P.storage = waitGadget ι m ∧
        ∀ j : Fin k, P.gate₁Logical (g j) = Clifford.tGate j ∧
          P.gate₁ (g j) = ⟨ECTBranch z (knillEC t) B hd j, fun b => b.2.op, ECTBranch.faults⟩ := by
  obtain ⟨hι, F, z, hMin, -, -, B, P, g, -, hdec, -, hec, hst, hT⟩ :=
    exists_protocol_ec S hk hd (knillEC t) m
  exact ⟨hι, F, z, hMin, B, P, g, hdec, hec, hst, hT⟩

end Existence

end StabProtocol.Multi.Magic133.Det
