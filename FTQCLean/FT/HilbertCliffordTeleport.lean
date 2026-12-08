/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.Protocol
import FTQCLean.FT.ExRec.HilbertCorrect
import FTQCLean.FT.MultiBlockTeleport
import FTQCLean.FT.TransversalPower

/-!
# Clifford gates by teleportation as Hilbert-space circuits (Theorem 13.2, Figure 13.5)

`FTQCLean.FT.FTProtocol` proves Theorem 13.2 in the Pauli-frame model: gate teleportation through
an ancilla `(I ⊗ Ū)|Φ̄⟩` with a transversal Bell measurement and a transversal Pauli correction
`Ū P Ū†` is a fault-tolerant gate gadget for every logical Clifford gate `Ū` of every stabilizer
code (`PauliFrame.cliffordTeleport_isFTGate`); `FTQCLean.FT.MultiBlockTeleport` does the same
across `m` blocks (Figure 13.5). This file builds the gadget as a concrete circuit with
locations in Hilbert space, on the infrastructure of `FTQCLean.FT.HilbertKnillCircuit`, proves
that its Pauli branches realize the frame gadget (`PauliFrame.RealizesGate`), and deduces the
Hilbert GPP and GCP under arbitrary CP faults at every location of a fault path, for every
stabilizer code, every logical Clifford gate, one block or any number of blocks.

## The model

* **The ancilla.** For an operator `A` from a block to a block, `vecState A` is the vectorized
  operator `Γ_A(a, c) = A(c, a)` on two blocks: `vecState Π` is the encoded Bell pair
  `∑_j |j̄⟩^* ⊗ |j̄⟩` (`vecState_projector`), and `vecState (Ū Π)` is `(I ⊗ Ū)|Φ̄⟩`
  (`cliffordAncState`). The operator `Ū` need not be local: it only describes the target state of
  the ancilla preparation, whose Pauli branches are assumed to realize a frame preparation
  gadget of that state (`RealizesTwoPrep`). The ideal preparation followed by a fault location on
  each qubit (`idealPrep`) meets the hypothesis.
* **The implemented gate.** `ImplementsAction S Ū w`: `Ū` maps the code space into itself and
  conjugates every Pauli operator of the normalizer to the Pauli operator of the frame `w v`, up
  to a scalar, on the code space. For a logical Clifford unitary `C` of a frame `F`, the encoded
  gate `enc C enc†` implements the frame action `cliffordAction F.toLogicalFrame C`
  (`implementsAction_encodedGate`).
* **The circuit** (`teleCircuit`, Protocol 13.1 at the encoded level with Knill's transversal Bell
  measurement): the data on block `0`, the ancilla on blocks `1`, `2`; a transversal `CNOT` from
  the data to block `1`, the transversal `X` measurement of the data (record `mz`) and `Z`
  measurement of block `1` (record `mx`); the transversal Pauli correction `w (m + δ (syn M m))`,
  `m = (mx | mz)`, on block `2`, the output. Every gate, measurement and correction, and every
  location of the ancilla preparation, carries an arbitrary fault operator. With `w = id` the
  circuit is the Knill EC circuit (`teleCircuit_id`).
* **Teleportation through `Γ_A`** (`teleport_contract_ideal`): the ideal circuit maps `ψ` to
  `2^{-n/2} A X^{mx} Z^{mz} ψ`; for `A = Ū Π` and a codeword `χ`, `Π` keeps the Pauli error when
  it is in the normalizer and kills it otherwise, and `Ū` turns the Pauli `P_ρ` into `P_{w ρ}`.
* **Several blocks.** `m` blocks of a code `S` are one block of the code `S.blockPower (Fin m)`
  on the qubits `Fin m × ι`, whose stabilizer space is `PauliFrame.blockHat S.hat m`
  (`hat_blockPower_eq_blockHat`) and whose distance is that of `S`
  (`distGE_blockPower`). The transversal `CNOT`s, measurements and corrections of the
  `m`-block gadget of Figure 13.5 are those of the one-block gadget of this code, and its filters
  are the multi-block filters of `FTQCLean.FT.MultiBlockTeleport` (total number of errors on the
  blocks).

## Main statements

* `PauliFrame.ECCircuit.teleport_chain`, `PauliFrame.ECCircuit.teleCircuit_branch`: a Pauli
  branch of the teleportation circuit on `E χ`, for any ancilla `Γ_{Ū Π}` (also used for
  non-Clifford gates in `FTQCLean.FT.HilbertMagicInjection`); `knillRecord_teleTotal`,
  `blkSymp_two_teleTotal`: its Bell record and output block.
* `PauliFrame.ECCircuit.cliffordTeleport_out_teleFaults`: the frame of a Pauli branch is the
  frame of the frame gadget `cliffordTeleport`, up to the stabilizer `w (δ 0)`.
* `PauliFrame.ECCircuit.teleCircuit_realizesGate`: the Pauli branches of the circuit realize
  `cliffordTeleport S.hat M δ w Gb` with as many faults as faulty locations.
* `PauliFrame.ECCircuit.teleCircuit_hilbert_isGa`, `teleCircuit_isFTGate` (**Theorem 13.2 in
  Hilbert space**, arbitrary CP faults at every location of a fault path, for any ancilla
  preparation realizing a frame gadget with PPP and PCP for `(I ⊗ Ū)|Φ̄⟩`).
* `PauliFrame.ECCircuit.implementsAction_encodedGate`, `encodedGate_mul_encoderMatrix`: the
  encoded gate of every logical Clifford unitary.
* `PauliFrame.ECCircuit.teleCircuit_clifford_isFTGate` (**Theorem 13.2 in Hilbert space,
  unconditional**): for every stabilizer code of distance at least `2 t + 1`, every frame of least
  weight and every logical Clifford unitary `C`, the teleportation circuit with the
  minimum-weight decoder and the ancilla `(I ⊗ C̄)|Φ̄⟩` from its ideal preparation followed by a
  fault location on each qubit is a fault-tolerant gate gadget for `C` (`IsFTGate` of the general
  definitions) under arbitrary CP faults.
* `PauliFrame.ECCircuit.hat_blockPower_eq_blockHat`, `PauliFrame.ECCircuit.distGE_blockPower`:
  `m` blocks of a code as one block of the code `S.blockPower (Fin m)`.
* `PauliFrame.ECCircuit.teleCircuit_blocks_isFTGate` (**Theorem 13.2 across `m` blocks and
  Figure 13.5 in Hilbert space**): the same for every logical Clifford unitary on the logical
  qubits of `m` blocks of any stabilizer code; `teleCircuit_pairCNOT_isFTGate`: the logical `CNOT`
  between two blocks.

## Left out

The ancilla preparation is the ideal preparation followed by arbitrary faults on its qubits (as
for the Knill and Steane ancillas of `FTQCLean.FT.HilbertKnillCircuit` and
`FTQCLean.FT.HilbertECCircuits`); the theorems accept any preparation circuit whose Pauli
branches realize a frame preparation gadget with PPP and PCP, but the Hilbert Shor-verified
preparation of `FTQCLean.FT.HilbertShorEC` (which works on any input and produces superpositions
of frames) is not wired in. The multi-block filters are those of the product code (the total
number of errors on the blocks), as in `FTQCLean.FT.MultiBlockTeleport`, not the per-block
filters of `QCode.IdealDecoder.IsFTBlockGate`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Protocol 13.1, Theorem 13.2 and its proof, Figure 13.5, Section 12.4.1, Corollary 10.2,
Definitions 10.10 and 10.11.
-/

open Finset Matrix

namespace PauliFrame

namespace ECCircuit

/-! ### Teleportation through a vectorized operator -/

section Vec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The vectorized operator** `Γ_A(a, c) = A(c, a)` on two blocks (block `0` carries the input
index `a`, block `1` the output index `c`): `∑_a |a⟩ ⊗ A|a⟩`. For the code projector it is the
encoded Bell pair (`vecState_projector`), and for `Ū Π` it is `(I ⊗ Ū)|Φ̄⟩`. -/
noncomputable def vecState (A : Matrix (ι → F2) (ι → F2) ℂ) : (Fin 2 × ι → F2) → ℂ :=
  fun u => A (fun i => u (1, i)) (fun i => u (0, i))

/-- The encoded Bell pair is the vectorized code projector. -/
theorem vecState_projector (S : StabCode ι) : vecState S.projector = bellState S := rfl

/-- **Teleportation through a vectorized operator.** After the transversal `CNOT` from the data
(block `0`) to the first block of `Γ_A` (block `1`), the transversal `X` measurement of the data
with record `mz` and the transversal `Z` measurement of block `1` with record `mx` leave the
second block (block `2`) in the state `2^{-n/2} A X^{mx} Z^{mz} ψ`. -/
theorem teleport_contract_ideal (A : Matrix (ι → F2) (ι → F2) ℂ) (mz mx : ι → F2)
    (ψ : (ι → F2) → ℂ) :
    contract (knillEquiv ι) mz mx *ᵥ (cnotMat 0 1 *ᵥ tensor (dataAncEquiv ι) ψ (vecState A)) =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι) •
        (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk mx mz)) *ᵥ ψ)) := by
  funext c
  rw [contract_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight mx)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [cnotMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply]
  have e1 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx) (dataAncEquiv ι (Sum.inl i))) =
      d := by
    funext i
    simp [cnotMap, glue, dataAncEquiv]
  have e2 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx)
      (dataAncEquiv ι (Sum.inr (1, i)))) = c := by
    funext i
    simp [cnotMap, glue, dataAncEquiv, Fin.succ_one_eq_two]
  have e3 : (fun i => cnotMap 0 1 (glue (knillEquiv ι) c d mx)
      (dataAncEquiv ι (Sum.inr (0, i)))) = d + mx := by
    funext i
    simp [cnotMap, glue, dataAncEquiv, add_comm]
  simp only [tensor, vecState, e1, e2, e3, hadRow, Equiv.coe_addRight, GenPauli.ofSymp_phase,
    GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk, Symp.z_mk, AddChar.map_zero_eq_one, one_mul,
    add_assoc, f2_add_self, add_zero]
  ring

/-- **A Pauli branch of the teleportation circuit through `Γ_A`, in Hilbert space.** With the
ancilla carrying the frames `a₁`, `a₂` and the layers of Pauli faults, the circuit maps `E χ` to
an amplitude times the output block part of the total Pauli operator applied to
`A X^{ρx} Z^{ρz} χ`, where `ρ = (ρx | ρz)` is the shifted Bell record. -/
theorem teleport_chain (A : Matrix (ι → F2) (ι → F2) ℂ) (mx mz : ι → F2)
    (G Mx Mz Cf R : Pauli (Fin 3 × ι)) (E : Pauli ι) (a₁ a₂ : Symp ι F2) (χ : (ι → F2) → ℂ) :
    contract (knillEquiv ι) mz mx *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix R *ᵥ
      (Pauli.toMatrix Mz *ᵥ (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ (cnotMat 0 1 *ᵥ
        tensor (dataAncEquiv ι) (Pauli.toMatrix E *ᵥ χ) (Pauli.toMatrix (glueP (pairEquiv ι)
          (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)) *ᵥ vecState A))))))) =
      knillAmp mx mz (knillTotal G Mx Mz Cf R E a₁ a₂) •
        (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 (knillTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ
          (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (knillRecord mx mz (knillTotal G Mx Mz Cf R E a₁ a₂))) *ᵥ χ))) := by
  rw [toMatrix_glueP_mulVec_tensor (dataAncEquiv ι) _ (by simp [glueP])]
  simp only [cnotMat_mulVec_toMatrix (show (0 : Fin 3) ≠ 1 by decide), toMatrix_mulVec_toMatrix]
  rw [contract_mulVec_toMatrix, teleport_contract_ideal, Matrix.mulVec_smul, smul_smul]
  rfl

end Vec

/-! ### Operators implementing a frame action on the code space -/

section Implements

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The operator `Ū` implements the frame action `w` on the code space of `S`**: it maps the
code space into itself, and for every element `v` of the normalizer it conjugates the Pauli
operator of `v` into that of `w v`, up to a scalar: `Ū P_v χ = c P_{w v} Ū χ` for every
codeword `χ`. A logical Clifford gate acts in this way (`implementsAction_encodedGate`). -/
structure ImplementsAction (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ)
    (w : Symp ι F2 →+ Symp ι F2) : Prop where
  mapsTo : ∀ χ ∈ S.codeSpace, Ubar *ᵥ χ ∈ S.codeSpace
  conj : ∀ v ∈ Symp.dual S.hat, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
    Ubar *ᵥ (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      c • (Pauli.toMatrix (GenPauli.ofSymp (w v)) *ᵥ (Ubar *ᵥ χ))

/-- The identity implements the identity frame action. -/
theorem implementsAction_one (S : StabCode ι) :
    ImplementsAction S 1 (AddMonoidHom.id _) :=
  ⟨fun χ hχ => by rwa [Matrix.one_mulVec], fun v _ => ⟨1, fun χ _ => by
    simp only [Matrix.one_mulVec, AddMonoidHom.id_apply, one_smul]⟩⟩

/-- **The ancilla `(I ⊗ Ū)|Φ̄⟩`** of gate teleportation, as the vectorized operator `Ū Π`. -/
noncomputable def cliffordAncState (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ) :
    (Fin 2 × ι → F2) → ℂ :=
  vecState (Ubar * S.projector)

/-- For the identity, the ancilla of gate teleportation is the encoded Bell pair. -/
theorem cliffordAncState_one (S : StabCode ι) : cliffordAncState S 1 = bellState S := by
  rw [cliffordAncState, Matrix.one_mul, vecState_projector]

end Implements

/-! ### The teleportation circuit -/

section Teleport

variable {ι Lb κ' : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli correction of gate teleportation for the Bell record `m = (mx | mz)`, on block `2`:
the logical image `w (m + δ (syn M m))` of the decoded Bell record (the operator `Ū P Ū†`). -/
def teleCorr (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2) (w : Symp ι F2 →+ Symp ι F2)
    (mx mz : ι → F2) : Pauli (Fin 3 × ι) :=
  blockPauli 2 (w (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))))

/-- **The gate-teleportation circuit in Hilbert space** for the Bell record `(mx | mz)`
(Gottesman, Protocol 13.1 and the proof of Theorem 13.2, with Knill's transversal Bell
measurement). The data is on block `0`; the preparation circuit `Pb` produces the ancilla on the
blocks `1` and `2`; a transversal `CNOT` from the data to block `1`, the transversal `X`
measurement of the data (record `mz`) and the transversal `Z` measurement of block `1` (record
`mx`) form the transversal Bell measurement; the transversal Pauli correction
`teleCorr M δ w mx mz` is applied to block `2`, which is the output. The locations and their
qubits are those of the Knill EC circuit. The value is the Kraus operator of the noisy gadget for
the record, from the data block to the output block. -/
noncomputable def teleCircuit (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ))
    (mx mz : ι → F2) :
    LocGadget (Fin 3 × ι) (KnillLoc ι Lb) (Matrix (ι → F2) (ι → F2) ℂ) :=
  ecCircuit (knillSupp Pb) (knillAnc Pb) (knillBody (Pauli.toMatrix (teleCorr M δ w mx mz)))
    (contract (knillEquiv ι) mz mx)

/-- **Knill error correction is teleportation of the identity** (Section 12.4.1). -/
theorem teleCircuit_id (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)) (mx mz : ι → F2) :
    teleCircuit M δ (AddMonoidHom.id _) Pb mx mz = knillCircuit M δ Pb mx mz := rfl

/-- The branch of the frame teleportation gadget read off a Pauli branch of the circuit: the
branch `φb` of the ancilla preparation, the blocks of the layers of faults and the ideal Bell
record `ρ₀`. -/
def teleFaults (S : StabCode ι) {Φb : Type*} (φb : Φb) (G Mx Mz Cf : Pauli (Fin 3 × ι))
    (ρ₀ : Symp.dual S.hat) : TeleportFaults S.hat Φb where
  bell := φb
  meas := ⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩
  corr := blkSymp 2 Cf
  ρ₀ := ρ₀

omit [DecidableEq ι] in
/-- **The shifted Bell record of a Pauli branch** is the measured record plus the flip of the
transversal Bell measurement caused by the input error, the first ancilla frame and the faults
(`PauliFrame.bellRecord`). -/
theorem knillRecord_teleTotal (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι)
    (a₁ a₂ : Symp ι F2) (mx mz : ι → F2)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0))
    (hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0)) :
    knillRecord mx mz (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E a₁ a₂) =
      Symp.mk mx mz + bellRecord E.toSymp a₁
        ⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩ := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [knillRecord, knillTotal, teleCorr, blockPauli, Fin.isValue, Symp.x_apply,
      Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
      GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, Fin.reduceEq,
      ↓reduceIte, cnotMap, dataAncEquiv_symm_one, Sum.elim_inr, pairEquiv_symm_zero, Sum.elim_inl,
      dataAncEquiv_symm_zero, zero_add, GenPauli.mul_z, cnotConj_z, cnotAdj, bellRecord,
      GenPauli.toSymp, blkSymp, Symp.x_mk, Symp.z_mk, hCf i, hMx i, hMz i] <;>
    f2_abel

omit [DecidableEq ι] in
/-- **The output block of a Pauli branch**: the faults of the correction, the correction
`w (m + δ (syn M m))` and the second ancilla frame. -/
theorem blkSymp_two_teleTotal (M : κ' → Symp ι F2) (δ : (κ' → F2) → Symp ι F2)
    (w : Symp ι F2 →+ Symp ι F2) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι)
    (a₁ a₂ : Symp ι F2) (mx mz : ι → F2) (hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0)) :
    blkSymp 2 (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E a₁ a₂) =
      blkSymp 2 Cf + w (Symp.mk mx mz + δ (syn M (Symp.mk mx mz))) + a₂ := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [blkSymp, knillTotal, teleCorr, blockPauli, Fin.isValue, Symp.x_apply,
      Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
      GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, ↓reduceIte, cnotMap,
      dataAncEquiv_symm_two, Sum.elim_inr, pairEquiv_symm_one, Fin.reduceEq, add_zero,
      GenPauli.mul_z, cnotConj_z, cnotAdj, hMz i, hMx i, hG i, zero_add] <;>
    f2_abel

/-- **The frame of a Pauli branch of the circuit is the frame of the teleportation gadget**, up to
the stabilizer `w (δ (syn M ρ₀))`: when `ρ₀` is the shifted Bell record, the output frame of
`cliffordTeleport` on the branch `teleFaults` is the output block of the total Pauli operator plus
`w ρ₀ + w (δ (syn M ρ₀))`. -/
theorem cliffordTeleport_out_teleFaults (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) (w : Symp ι F2 →+ Symp ι F2) {Φb : Type*}
    (Gb : TwoPrepGadget ι Φb) (φb : Φb) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι)
    (mx mz : ι → F2) (ρ₀ : Symp.dual S.hat)
    (hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0))
    (hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0))
    (hρ : (ρ₀ : Symp ι F2) = knillRecord mx mz (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E
      (Gb.out φb).1 (Gb.out φb).2)) :
    (cliffordTeleport S.hat M δ w Gb).out E.toSymp (teleFaults S φb G Mx Mz Cf ρ₀) =
      blkSymp 2 (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1 (Gb.out φb).2) +
        w ρ₀ + w (δ (syn M ρ₀)) := by
  have hR : (ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (teleFaults S φb G Mx Mz Cf ρ₀).meas = Symp.mk mx mz := by
    rw [hρ, knillRecord_teleTotal M δ w G Mx Mz Cf E _ _ mx mz hMx hMz hCf,
      show (teleFaults S φb G Mx Mz Cf ρ₀).meas = ⟨blkSymp 0 G, blkSymp 1 G,
        fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩ from rfl, add_assoc, f2_add_self, add_zero]
  change (Gb.out φb).2 + w (((ρ₀ : Symp ι F2) + bellRecord E.toSymp (Gb.out φb).1
      (teleFaults S φb G Mx Mz Cf ρ₀).meas) + δ (syn M ((ρ₀ : Symp ι F2) +
        bellRecord E.toSymp (Gb.out φb).1 (teleFaults S φb G Mx Mz Cf ρ₀).meas))) +
      w ((ρ₀ : Symp ι F2) + δ (syn M ρ₀)) + blkSymp 2 Cf = _
  rw [hR, blkSymp_two_teleTotal M δ w G Mx Mz Cf E _ _ mx mz hG hMx hMz,
    map_add w (ρ₀ : Symp ι F2)]
  f2_abel

/-- **A Pauli branch of the teleportation circuit, in Hilbert space.** Let the Pauli branches of
the preparation circuit `Pb` realize a frame preparation gadget `Gb` of the ancilla
`(I ⊗ Ū)|Φ̄⟩`. Then every Pauli branch of the circuit on a fault path `Φ` is described by a branch
`φb` of the ancilla preparation, the layers `G`, `Mx`, `Mz`, `Cf` of faults (each supported on its
blocks) and an amplitude `cb`: the frame branch `teleFaults` has at most `#Φ` faults, and the
circuit maps `E χ` to an amplitude times the output block part of the total Pauli operator applied
to `Ū Π X^{ρx} Z^{ρz} χ`, `ρ` the shifted Bell record. -/
theorem teleCircuit_branch (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) (w : Symp ι F2 →+ Symp ι F2)
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {Φb : Type*} {Gb : TwoPrepGadget ι Φb}
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)}
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (cliffordAncState S Ubar) (Pb.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)}
    (hPf : (teleCircuit M δ w Pb mx mz).IsPauliFault Φ Pf) :
    ∃ (φb : Φb) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (cb : ℂ),
      (∀ ρ₀, (cliffordTeleport S.hat M δ w Gb).faults (teleFaults S φb G Mx Mz Cf ρ₀) ≤
        Φ.card) ∧
      (∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0) ∧
      (∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0)) ∧
      (∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0)) ∧
      (∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0)) ∧
      ∀ (E : Pauli ι) (χ : (ι → F2) → ℂ),
        (teleCircuit M δ w Pb mx mz).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
          (cb * knillAmp mx mz (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1
            (Gb.out φb).2)) •
            (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 (knillTotal G Mx Mz Cf
              (teleCorr M δ w mx mz) E (Gb.out φb).1 (Gb.out φb).2))) *ᵥ
              (Ubar *ᵥ (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillRecord mx mz
                (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1
                  (Gb.out φb).2))) *ᵥ χ)))) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  have he : Function.Injective fun p : Fin 2 × ι => ((p.1.succ, p.2) : Fin 3 × ι) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq, Fin.succ_inj] at h
    rw [h.1, h.2]
  obtain ⟨hFb, hrb⟩ := prep_restrict_of_injective Pb he (Pf := fun l => Pf (Sum.inl l))
    (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φb, hφb, cb, hb⟩ := hPb _ _ hFb
  set G := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set Mx := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set Mz := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  set Cf := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have L1 : IsLayer (fun i => Pf (Sum.inr (Sum.inl i))) Φ.toRight.toLeft {0, 1} :=
    isLayer_of (fun i => {(0, i), (1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp)
  have L2 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))) Φ.toRight.toRight.toLeft {0} :=
    isLayer_of (fun i => {(0, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L3 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      Φ.toRight.toRight.toRight.toLeft {1} :=
    isLayer_of (fun i => {(1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L4 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
      Φ.toRight.toRight.toRight.toRight {2} :=
    isLayer_of (fun i => {(2, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0 := fun i => L1.eq_zero (Or.inr (by decide))
  have hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0) :=
    fun i => ⟨L2.eq_zero (Or.inr (by decide)), L2.eq_zero (Or.inr (by decide))⟩
  have hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0) :=
    fun i => ⟨L3.eq_zero (Or.inr (by decide)), L3.eq_zero (Or.inr (by decide))⟩
  have hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0) :=
    fun i => ⟨L4.eq_zero (Or.inr (by decide)), L4.eq_zero (Or.inr (by decide))⟩
  -- the number of faults of the frame branch
  have hcount : ∀ ρ₀, (cliffordTeleport S.hat M δ w Gb).faults (teleFaults S φb G Mx Mz Cf ρ₀) ≤
      Φ.card := by
    intro ρ₀
    have c1 : gateCount (blkSymp 0 G) (blkSymp 1 G) ≤ Φ.toRight.toLeft.card :=
      L1.gateCount_le 0 1
    have c2 : hammingNorm (fun i => Mx.z (0, i)) ≤ Φ.toRight.toRight.toLeft.card :=
      (L2.hammingNorm_le 0).2
    have c3 : hammingNorm (fun i => Mz.x (1, i)) ≤ Φ.toRight.toRight.toRight.toLeft.card :=
      (L3.hammingNorm_le 1).1
    have c4 : Symp.weight (blkSymp 2 Cf) ≤ Φ.toRight.toRight.toRight.toRight.card :=
      L4.weight_le 2
    have hc := card_knillLoc Φ
    change Gb.faults φb + (gateCount (blkSymp 0 G) (blkSymp 1 G) +
      hammingNorm (fun i => Mz.x (1, i)) + hammingNorm (fun i => Mx.z (0, i))) +
      Symp.weight (blkSymp 2 Cf) ≤ Φ.card
    omega
  -- the value of the branch
  have hbranch : ∀ E : Pauli ι, ∀ χ : (ι → F2) → ℂ,
      (teleCircuit M δ w Pb mx mz).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        (cb * knillAmp mx mz (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1
          (Gb.out φb).2)) •
          (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 (knillTotal G Mx Mz Cf
            (teleCorr M δ w mx mz) E (Gb.out φb).1 (Gb.out φb).2))) *ᵥ
            (Ubar *ᵥ (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (knillRecord mx mz
              (knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1
                (Gb.out φb).2))) *ᵥ χ)))) := by
    intro E χ
    have hanc : knillAnc Pb (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
        cb • (Pauli.toMatrix (glueP (pairEquiv ι) (GenPauli.ofSymp (Gb.out φb).1)
          (GenPauli.ofSymp (Gb.out φb).2)) *ᵥ vecState (Ubar * S.projector)) := by
      rw [← cliffordAncState, ← hb]
      exact congrArg Pb.eval hrb
    have hbody : knillBody (Pauli.toMatrix (teleCorr M δ w mx mz))
        (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix Cf * Pauli.toMatrix (teleCorr M δ w mx mz) * (Pauli.toMatrix Mz * 1) *
          (Pauli.toMatrix Mx * 1) * (Pauli.toMatrix G * cnotMat 0 1) :=
      knillBody_pauli _ _
    rw [teleCircuit, ecCircuit_pauliBranch, hbody, hanc, map_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, embedLin_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [teleport_chain, smul_smul, ← Matrix.mulVec_mulVec _ Ubar S.projector]
  exact ⟨φb, G, Mx, Mz, Cf, cb, hcount, hG, hMx, hMz, hCf, hbranch⟩

/-- **The Pauli branches of the teleportation circuit realize the frame teleportation gadget.**
Let the generators `M` lie in the stabilizer space of the code `S`, let the decoder `δ` correct
the trivial syndrome by a stabilizer, let `Ū` implement the frame action `w` on the code space
and `w` keep the stabilizer space, and let the Pauli branches of the preparation circuit `Pb`
realize a frame preparation gadget `Gb` of the ancilla `(I ⊗ Ū)|Φ̄⟩`. Then for every Bell record
`(mx | mz)`, every Pauli branch of the circuit on a fault path `Φ` realizes the frame gadget
`cliffordTeleport S.hat M δ w Gb` for the gate `Ū` with `#Φ` faults. -/
theorem teleCircuit_realizesGate (S : StabCode ι) (M : κ' → Symp ι F2)
    (δ : (κ' → F2) → Symp ι F2) {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} (hU : ImplementsAction S Ubar w)
    (hw : IsFrameAction S.hat w) {Φb : Type*} {Gb : TwoPrepGadget ι Φb}
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)} (hM : ∀ j, M j ∈ S.hat)
    (hδ0 : δ 0 ∈ S.hat)
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (cliffordAncState S Ubar) (Pb.pauliBranch Pf))
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {Pf : KnillLoc ι Lb → Pauli (Fin 3 × ι)}
    (hPf : (teleCircuit M δ w Pb mx mz).IsPauliFault Φ Pf) :
    RealizesGate S (cliffordTeleport S.hat M δ w Gb) Ubar Φ.card
      ((teleCircuit M δ w Pb mx mz).pauliBranch Pf) := by
  obtain ⟨φb, G, Mx, Mz, Cf, cb, hcount, hG, hMx, hMz, hCf, hbranch⟩ :=
    teleCircuit_branch S M δ w hPb mx mz hPf
  intro E
  have hbr := hbranch E
  set T := knillTotal G Mx Mz Cf (teleCorr M δ w mx mz) E (Gb.out φb).1 (Gb.out φb).2 with hT
  by_cases hρ : knillRecord mx mz T ∈ Symp.dual S.hat
  · obtain ⟨cρ, hcρ⟩ := hU.conj _ hρ
    obtain ⟨c1, hc1⟩ := toMatrix_ofSymp_mul (blkSymp 2 T) (w (knillRecord mx mz T))
    have hs : w (δ (syn M (knillRecord mx mz T))) ∈ S.hat := by
      rw [syn_eq_zero_of_mem_dual hM hρ]
      exact hw.map_mem _ hδ0
    obtain ⟨c2, hc2⟩ := frameState_add_of_mem_hat hs (blkSymp 2 T + w (knillRecord mx mz T))
    refine ⟨teleFaults S φb G Mx Mz Cf ⟨_, hρ⟩, hcount _,
      cb * knillAmp mx mz T * cρ * c1 * c2, fun χ hχ => ?_⟩
    rw [hbr χ, projector_mulVec_toMatrix_of_mem S hχ hρ, hcρ χ hχ,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hc1, Matrix.smul_mulVec, ← frameState,
      hc2 _ (hU.mapsTo χ hχ), cliffordTeleport_out_teleFaults S M δ w Gb φb G Mx Mz Cf E mx mz
        _ hG hMx hMz hCf rfl]
    simp only [smul_smul, mul_assoc]
    rfl
  · refine ⟨teleFaults S φb G Mx Mz Cf 0, hcount _, 0, fun χ hχ => ?_⟩
    rw [hbr χ, projector_mulVec_toMatrix_of_notMem S hχ hρ,
      Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero, zero_smul]

end Teleport

/-! ### Theorem 13.2 in Hilbert space -/

section TeleportHilbert

variable {ι Lb κ' lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 13.2 in Hilbert space for the teleportation circuit, arbitrary CP faults.** Let the
generators `M` span the stabilizer space of a code `S` of distance at least `2 t + 1`, `δ` a
syndrome decoder, `Ū` an operator implementing the frame action `w` on the code space and the
logical gate `U_L` (`Ū enc = enc U_L`), `w` a frame action, and `Pb` a preparation circuit of
`(I ⊗ Ū)|Φ̄⟩` whose Pauli branches realize a frame preparation gadget `Gb` with PPP and PCP for
that state. For every Bell record `(mx | mz)`, every fault path `Φ` of the circuit (ancilla
preparation, Bell measurement and correction locations) and every choice of Kraus operators of
arbitrary CP maps at the locations of `Φ`, the Kraus operator of the noisy teleportation circuit
(from the data block to the output block) satisfies the Hilbert GPP and GCP for `U_L` with
`#Φ` faults, for every frame of least weight of the code. -/
theorem teleCircuit_hilbert_isGa [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    {M : κ' → Symp ι F2} {t : ℕ} {δ : (κ' → F2) → Symp ι F2} {w : Symp ι F2 →+ Symp ι F2}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hM : Submodule.span F2 (Set.range M) = S.hat) (hd : S.DistGE (2 * t + 1))
    (hδ : IsSympDecoder M t δ) (hU : ImplementsAction S Ubar w) (hw : IsFrameAction S.hat w)
    {Φb : Type*} {Gb : TwoPrepGadget ι Φb} (hGP : Gb.IsPPP S.hat t)
    (hGC : Gb.IsPCP (bellHatMap S.hat w) t) [Finite Lb]
    {Pb : LocGadget (Fin 2 × ι) Lb ((Fin 2 × ι → F2) → ℂ)}
    (hPb : ∀ (Ψ : Finset Lb) (Pf : Lb → Pauli (Fin 2 × ι)), Pb.IsPauliFault Ψ Pf →
      RealizesTwoPrep Gb Ψ.card (cliffordAncState S Ubar) (Pb.pauliBranch Pf))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hUL : Ubar * F.encoderMatrix z = F.encoderMatrix z * U_L)
    (mx mz : ι → F2) {Φ : Finset (KnillLoc ι Lb)} {A : KnillLoc ι Lb → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleCircuit M δ w Pb mx mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsGa F z t U_L ((teleCircuit M δ w Pb mx mz).krausOp K a) Φ.card :=
  LocGadget.isGa_of_realizesGate _ F z hMin hd
    (cliffordTeleport_isFTGate S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hδ hw hGP hGC)
    (map_zero w) hUL
    (fun _ hPf => teleCircuit_realizesGate S M δ hU hw (generators_mem hM)
      (hδ.zero_mem hM (StabCode.distGE_iff_frame.1 hd)) hPb mx mz hPf) (hK a)

omit [DecidableEq ι] in
/-- The ideal preparation with arbitrary errors satisfies the PCP for every target stabilizer
space of two blocks. -/
theorem TwoPrepGadget.idealWithError_isPCP_of_zero_mem
    (T₂ : Submodule F2 (Symp ι F2 × Symp ι F2)) (t : ℕ) :
    (TwoPrepGadget.idealWithError ι).IsPCP T₂ t := by
  intro φ hφ
  change Symp.weight φ.1 + Symp.weight φ.2 ≤ t at hφ
  refine ⟨φ.1, φ.2, by omega, by omega, ?_⟩
  change (φ.1 + φ.1, φ.2 + φ.2) ∈ T₂
  rw [f2_add_self, f2_add_self]
  exact T₂.zero_mem

end TeleportHilbert

/-! ### The encoded gate of a logical Clifford unitary -/

section Encoded

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- **The encoded gate** `enc C enc†` of a logical operator `C` for the encoder of a frame: it
acts as `C` on the code space and annihilates its orthogonal complement. -/
noncomputable def encodedGate (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (C : Matrix (lam → F2) (lam → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  F.encoderMatrix z * C * (F.encoderMatrix z)ᴴ

/-- The encoded gate implements the logical gate: `enc C enc† enc = enc C`. -/
theorem encodedGate_mul_encoderMatrix (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (C : Matrix (lam → F2) (lam → F2) ℂ) :
    encodedGate F z C * F.encoderMatrix z = F.encoderMatrix z * C := by
  rw [encodedGate, Matrix.mul_assoc, F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z,
    Matrix.mul_one]

/-- **The encoded gate of a logical Clifford unitary implements its frame action**: for a logical
Clifford unitary `C` of the frame `F`, `enc C enc†` maps the code space into itself and
conjugates the Pauli operator of every normalizer element `v` into that of
`cliffordAction F.toLogicalFrame C v`, up to a scalar, on the code space. -/
theorem implementsAction_encodedGate (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (C : Clifford lam) :
    ImplementsAction S (encodedGate F z ((C : Matrix.unitaryGroup (lam → F2) ℂ) :
      Matrix (lam → F2) (lam → F2) ℂ)) (cliffordAction F.toLogicalFrame C) := by
  have hEE : (F.encoderMatrix z)ᴴ * F.encoderMatrix z = 1 :=
    F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
  have hUE := encodedGate_mul_encoderMatrix F z
    ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
  refine ⟨fun χ _ => ?_, fun v hv => ?_⟩
  · rw [encodedGate, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact encoderMatrix_mulVec_mem_codeSpace F z _
  · have hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
      rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
      exact hv
    obtain ⟨c, hc⟩ := toMatrix_eq_smul_ofSymp (F.toLogicalFrame.toHom
      (Clifford.conjAut C (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩)))
    have key : encodedGate F z ((C : Matrix.unitaryGroup (lam → F2) ℂ) :
          Matrix (lam → F2) (lam → F2) ℂ) * Pauli.toMatrix (GenPauli.ofSymp v) *
          F.encoderMatrix z =
        Pauli.toMatrix (F.toLogicalFrame.toHom
          (Clifford.conjAut C (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩))) *
          (encodedGate F z ((C : Matrix.unitaryGroup (lam → F2) ℂ) :
            Matrix (lam → F2) (lam → F2) ℂ) * F.encoderMatrix z) := by
      have h1 : Pauli.toMatrix (GenPauli.ofSymp v) * F.encoderMatrix z =
          F.encoderMatrix z * Pauli.toMatrix (F.toLogicalFrame.logicalHom
            ⟨GenPauli.ofSymp v, hN⟩) :=
        F.toLogicalFrame.toMatrix_mul_encoderMatrix z ⟨GenPauli.ofSymp v, hN⟩
      rw [hUE, Matrix.mul_assoc, h1, encodedGate, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (F.encoderMatrix z)ᴴ, hEE, Matrix.one_mul,
        Clifford.mul_toMatrix, ← Matrix.mul_assoc,
        ← F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z, Matrix.mul_assoc]
    have hmem : v + (F.toLogicalFrame.toHom (F.toLogicalFrame.logicalHom
        ⟨GenPauli.ofSymp v, hN⟩)).toSymp ∈ S.hat := by
      have := StabCode.toSymp_mem_hat
        (F.toLogicalFrame.toHom_logicalHom_inv_mul_mem ⟨GenPauli.ofSymp v, hN⟩)
      rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp, f2_neg,
        add_comm] at this
    have h0 : cliffordAction F.toLogicalFrame C (v + (F.toLogicalFrame.toHom
        (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩)).toSymp) = 0 := by
      rw [cliffordAction, logicalAction_apply, logCoords_eq_zero _ hmem, map_zero, map_zero]
    have hsymp : (F.toLogicalFrame.toHom (Clifford.conjAut C
        (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp v, hN⟩))).toSymp =
        cliffordAction F.toLogicalFrame C v := by
      rw [← cliffordAction_toHom]
      rw [map_add] at h0
      rw [← neg_eq_of_add_eq_zero_right h0, f2_neg]
    refine ⟨c, fun χ hχ => ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y, χ = F.encoderMatrix z *ᵥ y :=
      ⟨(F.encoderMatrix z)ᴴ *ᵥ χ, by
        rw [Matrix.mulVec_mulVec]
        exact (F.toLogicalFrame.encoderMatrix_mul_conjTranspose_mulVec z hχ).symm⟩
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, hc, hsymp,
      Matrix.smul_mul, Matrix.smul_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Encoded

/-! ### Theorem 13.2 in Hilbert space, unconditionally -/

section Unconditional

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

/-- **Theorem 13.2 in Hilbert space, unconditionally** (Gottesman, Theorem 13.2 and its proof,
Protocol 13.1). For every stabilizer code of distance at least `2 t + 1`, every frame of least
weight and every logical Clifford unitary `C` of its logical qubits, gate teleportation with
* the ancilla `(I ⊗ C̄)|Φ̄⟩` (`C̄ = enc C enc†`) from its ideal preparation followed by a fault
  location on each of its qubits,
* Knill's transversal Bell measurement of the data and the first ancilla block,
* the minimum-weight decoder of the Bell record (for the whole stabilizer as generating family)
  and the transversal Pauli correction `C̄ P C̄†` on the second ancilla block,

is a fault-tolerant gate gadget for `C` in the sense of the general definitions (GPP and GCP,
Definitions 10.10 and 10.11, for the ideal decoder of the code space): for every Bell record,
every fault path `Φ` and every choice of Kraus operators of arbitrary CP maps at the locations of
`Φ`, the Kraus operator of the noisy circuit satisfies GPP and GCP with `#Φ` faults. -/
theorem teleCircuit_clifford_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (C : Clifford lam) (mx mz : ι → F2) {Φ : Finset (KnillLoc ι (Fin 2 × ι))}
    {A : KnillLoc ι (Fin 2 × ι) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (teleCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
      (cliffordAction F.toLogicalFrame C) (idealPrep (cliffordAncState S (encodedGate F z
        ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx
          mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin hd).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      ((teleCircuit (Subtype.val : S.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
        (cliffordAction F.toLogicalFrame C) (idealPrep (cliffordAncState S (encodedGate F z
          ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx
            mz).krausOp K a) Φ.card :=
  (Gadget.isGa_iff_isFTGate F z hMin hd).mp
    (teleCircuit_hilbert_isGa (span_range_subtype_val S.hat) hd
      (isSympDecoder_minWeightSympDecoder _ t) (implementsAction_encodedGate F z C)
      (isFrameAction_cliffordAction _ C) (TwoPrepGadget.idealWithError_isPPP _ t)
      (TwoPrepGadget.idealWithError_isPCP_of_zero_mem _ t)
      (fun _ _ hPf => idealPrep_realizesTwoPrep _ hPf) F z hMin
      (encodedGate_mul_encoderMatrix F z _) mx mz hK a)

end Unconditional

/-! ### Several blocks: Theorem 13.2 across blocks and Figure 13.5 -/

section Blocks

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The stabilizer space of `m` blocks of a code is the multi-block stabilizer space of the
frame model: every block in the stabilizer space of the code. -/
theorem hat_blockPower_eq_blockHat (S : StabCode ι) (m : ℕ) :
    (S.blockPower (Fin m)).hat = blockHat S.hat m := by
  ext v
  rw [StabCode.mem_hat_blockPower_iff, mem_blockHat]
  have h : ∀ b, StabCode.sympSlice b v = blkSlice b v := fun b => by
    funext s
    rcases s with i | i <;> rfl
  simp only [h]

omit [DecidableEq ι] in
/-- `m` blocks of a code of distance at least `d` have distance at least `d`. -/
theorem distGE_blockPower {S : StabCode ι} {d : ℕ} (hd : S.DistGE d) (m : ℕ) :
    (S.blockPower (Fin m)).DistGE d := by
  rw [StabCode.distGE_iff_frame, hat_blockPower_eq_blockHat]
  exact distGE_blockHat (StabCode.distGE_iff_frame.1 hd)

/-- **Theorem 13.2 across `m` blocks in Hilbert space** (Gottesman, proof of Theorem 13.2: "if
`U` is intended to interact qubits encoded in `m` separate blocks of the code, the state to
construct will consist of `2 m` code blocks, as in figure 13.5"). For every stabilizer code `S`
of distance at least `2 t + 1`, every `m`, every frame of least weight of the `m` blocks (on the
qubits `Fin m × ι`) and every logical Clifford unitary `C` of the logical qubits of the `m`
blocks, the teleportation circuit on `3 m` blocks (`m` data blocks, the `2 m`-block ancilla
`(I ⊗ C̄)|Φ̄⟩` from its ideal preparation followed by a fault location on each qubit, the
transversal Bell measurement of every data block with its partner ancilla block, the
minimum-weight decoder and the transversal Pauli correction on the other `m` ancilla blocks) is
a fault-tolerant gate gadget for `C` under arbitrary CP faults at every location of a fault path
(GPP and GCP for the ideal decoder of the `m` blocks, with the filters counting the errors on all
blocks). -/
theorem teleCircuit_blocks_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (m : ℕ) (F : (S.blockPower (Fin m)).Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (C : Clifford lam) (mx mz : Fin m × ι → F2)
    {Φ : Finset (KnillLoc (Fin m × ι) (Fin 2 × (Fin m × ι)))}
    {A : KnillLoc (Fin m × ι) (Fin 2 × (Fin m × ι)) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × (Fin m × ι) → F2) (Fin 3 × (Fin m × ι) → F2) ℂ}
    (hK : (teleCircuit (Subtype.val : (S.blockPower (Fin m)).hat → Symp (Fin m × ι) F2)
      (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame C)
      (idealPrep (cliffordAncState (S.blockPower (Fin m)) (encodedGate F z
        ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx
          mz).IsKrausFault Φ K) (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin (distGE_blockPower hd m)).IsFTGate
      ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)
      ((teleCircuit (Subtype.val : (S.blockPower (Fin m)).hat → Symp (Fin m × ι) F2)
        (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame C)
        (idealPrep (cliffordAncState (S.blockPower (Fin m)) (encodedGate F z
          ((C : Matrix.unitaryGroup (lam → F2) ℂ) : Matrix (lam → F2) (lam → F2) ℂ)))) mx
            mz).krausOp K a) Φ.card :=
  teleCircuit_clifford_isFTGate (S.blockPower (Fin m)) (distGE_blockPower hd m) F z hMin C
    mx mz hK a

/-- **Figure 13.5 in Hilbert space: the logical `CNOT` between two blocks of every stabilizer
code by teleportation.** For every stabilizer code of distance at least `2 t + 1` and every frame
of least weight of two blocks whose logical qubits are `Fin 2 × lam` (block `0` and block `1`, as
for the block frame `StabCode.LogicalFrame.blockPower`), the two-block teleportation circuit for
the logical `CNOT` from the logical qubit `j` of block `0` to the logical qubit `j` of block `1`
is a fault-tolerant two-block gate gadget under arbitrary CP faults. -/
theorem teleCircuit_pairCNOT_isFTGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (F : (S.blockPower (Fin 2)).Frame (Fin 2 × lam) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (j : lam) (mx mz : Fin 2 × ι → F2)
    {Φ : Finset (KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)))}
    {A : KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × (Fin 2 × ι) → F2) (Fin 3 × (Fin 2 × ι) → F2) ℂ}
    (hK : (teleCircuit (Subtype.val : (S.blockPower (Fin 2)).hat → Symp (Fin 2 × ι) F2)
      (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame (pairCNOT j))
      (idealPrep (cliffordAncState (S.blockPower (Fin 2)) (encodedGate F z
        (((pairCNOT j : Clifford (Fin 2 × lam)) : Matrix.unitaryGroup (Fin 2 × lam → F2) ℂ) :
          Matrix (Fin 2 × lam → F2) (Fin 2 × lam → F2) ℂ)))) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    (F.toIdealDecoder z hMin (distGE_blockPower hd 2)).IsFTGate
      (((pairCNOT j : Clifford (Fin 2 × lam)) : Matrix.unitaryGroup (Fin 2 × lam → F2) ℂ) :
        Matrix (Fin 2 × lam → F2) (Fin 2 × lam → F2) ℂ)
      ((teleCircuit (Subtype.val : (S.blockPower (Fin 2)).hat → Symp (Fin 2 × ι) F2)
        (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame (pairCNOT j))
        (idealPrep (cliffordAncState (S.blockPower (Fin 2)) (encodedGate F z
          (((pairCNOT j : Clifford (Fin 2 × lam)) : Matrix.unitaryGroup (Fin 2 × lam → F2) ℂ) :
            Matrix (Fin 2 × lam → F2) (Fin 2 × lam → F2) ℂ)))) mx mz).krausOp K a) Φ.card :=
  teleCircuit_blocks_isFTGate S hd 2 F z hMin (pairCNOT j) mx mz hK a

end Blocks

end ECCircuit

end PauliFrame
