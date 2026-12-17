/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordTeleport
import FTQCLean.FT.Counting.Peierls

/-!
# Constant-overhead fault tolerance: logical gates by teleportation, in Hilbert space

Gottesman's constant-overhead scheme (`arXiv:1310.2984v3`, Section 6; the book's Chapter 16,
titled only in the 2026 draft) stores the data in blocks of a constant-rate LDPC code and does
every logical gate `U` by **gate teleportation** (Knill's method): an ancilla `(I ⊗ Ū)|Φ̄⟩` of two
code blocks is prepared by a separate factory, the data block and the first ancilla block are
measured by a transversal Bell measurement (a transversal `CNOT`, the transversal `X`
measurement of the data and the transversal `Z` measurement of the first ancilla block), the
Bell record is decoded classically, and a logical Pauli correction is applied to the second
ancilla block, which becomes the data block. `FTQCLean.FT.ConstantOverheadCSS` proves the memory
part of the scheme and assumes the logical gates (the hypothesis on `runComposed`); this file
proves the gates **at the level of Hilbert space**, for every Pauli error on the data block and
on the ancilla, with the decoding done by any classical estimate of the record error, and in
particular by the binary decoders of the LDPC code (the cluster-halving decoders of
`FTQCLean.FT.Counting.Peierls`). There is no bound on the weight of the errors: what matters is
only that the decoder identifies the record error up to a stabilizer, which for an LDPC code
under local stochastic noise is the event controlled by the Peierls bound
(`FTQCLean.FT.ConstantOverheadTeleportNoise`).

## The model

* The code is any stabilizer code `S` on the qubits `ι` (one block, or several blocks as one
  register, `StabCode.blockPower`). The ancilla is the vectorized operator `vecState (Ū Π)`,
  that is `(I ⊗ Ū)|Φ̄⟩` (`PauliFrame.ECCircuit.cliffordAncState`), for an arbitrary matrix `Ū`
  that maps the code space into itself: a logical Clifford gate, or a logical `T` or `CCZ`.
* A **branch** of the noisy teleportation (`teleBranch`): the data carries a Pauli error `E`,
  the ancilla blocks carry Pauli errors `a₁`, `a₂` (the output errors of the factory), the
  transversal `CNOT` is followed by a Pauli fault layer `G` on the data and the first ancilla
  block, the two transversal measurements are preceded by fault layers `Mx`, `Mz` (their flips),
  the correction is the Pauli operator of the symplectic vector `c` on the output block,
  followed by a fault layer `Cf`; the measurement records are `mz` (data, `X` basis) and `mx`
  (first ancilla block, `Z` basis). This is `PauliFrame.ECCircuit.teleport_chain` with a free
  correction.
* The **record error** (`recErr`) is the shift of the Bell record caused by `E`, `a₁` and the
  faults of the Bell measurement (`PauliFrame.bellRecord`). The decoder knows the record `(mx |
  mz)`, and outputs an estimate `est` of the record error; the decoded logical Bell outcome is
  `u = (mx | mz) + est`.

## Results

* `teleBranch_eq_of_residual` (**gate teleportation with an arbitrary Pauli error and any
  successful decoder**): if the estimate is right up to a stabilizer (`est + recErr ∈ S.hat`,
  needed only on the branches where the record is consistent), then for every codeword `χ`
  the output of the branch is `z • P(Cf₂ + c + a₂) Ū P_u χ`, with `z` independent of `χ`: the
  gate `Ū` is applied after the logical Pauli `P_u` read off the decoded record, and the output
  block carries only the error of the second ancilla block `a₂`, the correction `c` and the fault
  `Cf₂` of the correction. **The error of the data block does not reach the output**: it only
  enters the decoding.
* `teleBranch_eq_of_exact`: the hypothesis holds for the exact estimate (non-vacuity).
* `teleBranch_eq_of_implements` (**Clifford gates**): if `Ū` implements the frame action `w`
  (`PauliFrame.ECCircuit.ImplementsAction`) and the correction is `c = w u` (the logical Pauli
  `Ū P_u Ū†`), the output is `z • P(Cf₂ + a₂) Ū χ`: the logical gate is exactly applied.
* `css_teleBranch_readout`: for a CSS code with `X`-checks `Hp` and `Z`-checks `Hb`, decoding
  the transversal readouts with binary decoders of the phase problem `C.zDistProblem Hp` and the
  bit problem `C.xDistProblem Hb` is a successful estimate exactly when both binary decoders
  succeed on the components of the record error (`DistProblem.L *ᵥ (e + dec (H *ᵥ e)) = 0`, the
  complement of the logical-failure event bounded by
  `Decoder.IsClusterHalving.prob_logicalFail_le`).
* `run_eq` (**a computation by successive teleportations**): a sequence of teleportation
  branches, with arbitrary Pauli errors accumulated by the block between two teleportations
  (memory noise), each decoded successfully, outputs `z • P(f) Ū_{n-1} P_{u_{n-1}} ⋯ Ū_0 P_{u_0} χ₀`
  with `f` the error of the last output block: the logical computation is exactly the ideal one,
  with the Pauli frame `P_{u_t}` of every teleportation known to the controller.
  `run_eq_of_implements`: for Clifford steps corrected by `w u`, exactly
  `z • P(f) Ū_{n-1} ⋯ Ū_0 χ₀`.

## Restrictions

* The branches are Pauli branches (Pauli errors and faults, the measurement records fixed); the
  statements are per branch, with a scalar `z` that is zero on the branches of probability zero.
  CP faults reduce to Pauli branches as in `FTQCLean.FT.HilbertCliffordTeleport`.
* The ancilla is the ideal state `(I ⊗ Ū)|Φ̄⟩` with Pauli errors on its qubits; its preparation by
  a factory is modelled in `FTQCLean.FT.ConstantOverheadTeleportNoise` (an error law that is
  local stochastic except with a small probability of complete failure, as in Gottesman,
  Section 7).
* The syndrome-extraction rounds between teleportations are not modelled in Hilbert space: their
  effect on the data is a Pauli error (`Step.mem`), whose binary part is that of the Pauli-frame
  model of `FTQCLean.FT.ConstantOverheadCSS`. The estimate `est` may use the whole syndrome
  history; `css_teleBranch_readout` uses the final readout only.
* The register is one code (one block, or several blocks as the block power); the spectator
  blocks of a computation on many blocks, on which the gate acts trivially, are not modelled.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
  14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6 and 7;
* E. Knill, *Quantum computing with realistically noisy devices*, Nature 434, 39 (2005);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Protocol
  13.1, Theorem 13.2, Section 12.4.1 and Chapter 16 (titled only).
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit

namespace ConstantOverheadTeleport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Pauli matrices up to phases -/

section Phases

/-- Two Pauli operators with the same symplectic vector have proportional matrices, with a
nonzero factor. -/
theorem toMatrix_eq_smul_of_toSymp_eq {P Q : Pauli ι} (h : P.toSymp = Q.toSymp) :
    ∃ c : ℂ, c ≠ 0 ∧ Pauli.toMatrix Q = c • Pauli.toMatrix P := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  refine ⟨Complex.I ^ a.val, pow_ne_zero _ Complex.I_ne_zero, ?_⟩
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- The Pauli operator of a sum is the product of the Pauli operators, up to a phase. -/
theorem toMatrix_ofSymp_add (v w : Symp ι F2) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp (v + w)) =
      c • (Pauli.toMatrix (GenPauli.ofSymp v) * Pauli.toMatrix (GenPauli.ofSymp w)) := by
  obtain ⟨c, -, hc⟩ := toMatrix_eq_smul_of_toSymp_eq
    (P := (GenPauli.ofSymp v * GenPauli.ofSymp w : Pauli ι)) (Q := GenPauli.ofSymp (v + w))
    (by simp)
  exact ⟨c, by rw [hc, map_mul]⟩

/-- The square of a Pauli operator is a phase. -/
theorem toMatrix_ofSymp_mul_self (v : Symp ι F2) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp v) * Pauli.toMatrix (GenPauli.ofSymp v) =
      c • (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  obtain ⟨c, -, hc⟩ := toMatrix_eq_smul_of_toSymp_eq (P := (1 : Pauli ι))
    (Q := GenPauli.ofSymp v * GenPauli.ofSymp v)
    (by rw [GenPauli.toSymp_one, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, F2.vec_add_self])
  exact ⟨c, by rw [← map_mul, hc, map_one]⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The Pauli operator of the zero vector is the identity. -/
theorem ofSymp_zero : (GenPauli.ofSymp (0 : Symp ι F2) : Pauli ι) = 1 := by
  ext1 <;> simp [GenPauli.ofSymp]

/-- A stabilizer element acts on the code space as a phase. -/
theorem exists_toMatrix_ofSymp_mulVec_of_mem_hat (S : StabCode ι) {s : Symp ι F2}
    (hs : s ∈ S.hat) :
    ∃ c : ℂ, ∀ χ ∈ S.codeSpace, Pauli.toMatrix (GenPauli.ofSymp s) *ᵥ χ = c • χ := by
  obtain ⟨P, hP, hPs⟩ := StabCode.mem_hat.1 hs
  obtain ⟨c, -, hc⟩ := toMatrix_eq_smul_of_toSymp_eq (P := P) (Q := GenPauli.ofSymp s)
    (by rw [hPs, GenPauli.toSymp_ofSymp])
  refine ⟨c, fun χ hχ => ?_⟩
  rw [hc, Matrix.smul_mulVec, StabCode.mem_codeSpace.1 hχ P hP]

/-- A Pauli operator of the normalizer maps the code space into itself. -/
theorem toMatrix_ofSymp_mulVec_mem (S : StabCode ι) {v : Symp ι F2}
    (hv : v ∈ Symp.dual S.hat) {χ : (ι → F2) → ℂ} (hχ : χ ∈ S.codeSpace) :
    Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ ∈ S.codeSpace := by
  have hN : (GenPauli.ofSymp v : Pauli ι) ∈ S.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    exact hv
  exact StabCode.toMatrix_mulVec_mem_codeSpace hN hχ

end Phases

/-! ## One branch of the noisy teleportation -/

section Branch

/-- **The record error**: the shift of the Bell record caused by the data error `e`, the error
`a₁` of the first ancilla block and the faults of the transversal Bell measurement (the fault
layer `G` after the `CNOT` and the flips `Mx`, `Mz` of the two measurements). -/
def recErr (e a₁ : Symp ι F2) (G Mx Mz : Pauli (Fin 3 × ι)) : Symp ι F2 :=
  bellRecord e a₁ ⟨blkSymp 0 G, blkSymp 1 G, fun i => Mz.x (1, i), fun i => Mx.z (0, i)⟩

/-- **A branch of the noisy gate teleportation** through the ancilla `vecState A` (for `A = Ū Π`,
`(I ⊗ Ū)|Φ̄⟩`), with the input state `ψ` of the data block (block `0`), the Pauli errors `a₁`,
`a₂` of the two ancilla blocks, the transversal `CNOT` from the data to block `1` followed by the
fault layer `G`, the fault layers `Mx`, `Mz` before the transversal `X` measurement of the data
(record `mz`) and the transversal `Z` measurement of block `1` (record `mx`), and the Pauli
correction `c` on block `2` followed by the fault layer `Cf`. The value is the (unnormalized)
state of the output block `2`. -/
noncomputable def teleBranch (A : Matrix (ι → F2) (ι → F2) ℂ) (c : Symp ι F2)
    (G Mx Mz Cf : Pauli (Fin 3 × ι)) (a₁ a₂ : Symp ι F2) (mx mz : ι → F2)
    (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  contract (knillEquiv ι) mz mx *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix (blockPauli 2 c) *ᵥ
    (Pauli.toMatrix Mz *ᵥ (Pauli.toMatrix Mx *ᵥ (Pauli.toMatrix G *ᵥ (cnotMat 0 1 *ᵥ
      tensor (dataAncEquiv ι) ψ (Pauli.toMatrix (glueP (pairEquiv ι)
        (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)) *ᵥ vecState A)))))))

/-- The branch is linear in the input state. -/
theorem teleBranch_smul (A : Matrix (ι → F2) (ι → F2) ℂ) (c : Symp ι F2)
    (G Mx Mz Cf : Pauli (Fin 3 × ι)) (a₁ a₂ : Symp ι F2) (mx mz : ι → F2) (z : ℂ)
    (ψ : (ι → F2) → ℂ) :
    teleBranch A c G Mx Mz Cf a₁ a₂ mx mz (z • ψ) =
      z • teleBranch A c G Mx Mz Cf a₁ a₂ mx mz ψ := by
  simp only [teleBranch, tensor_smul_left, Matrix.mulVec_smul]

/-- The branch on an input with a Pauli error, by `PauliFrame.ECCircuit.teleport_chain`. -/
theorem teleBranch_toMatrix (A : Matrix (ι → F2) (ι → F2) ℂ) (c : Symp ι F2)
    (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι) (a₁ a₂ : Symp ι F2) (mx mz : ι → F2)
    (χ : (ι → F2) → ℂ) :
    teleBranch A c G Mx Mz Cf a₁ a₂ mx mz (Pauli.toMatrix E *ᵥ χ) =
      knillAmp mx mz (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂) •
        (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2
          (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂))) *ᵥ
          (A *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (knillRecord mx mz (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂))) *ᵥ χ))) :=
  teleport_chain A mx mz G Mx Mz Cf (blockPauli 2 c) E a₁ a₂ χ

omit [DecidableEq ι] in
/-- The shifted Bell record of a branch is the measured record plus the record error. -/
theorem knillRecord_total (c : Symp ι F2) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι)
    (a₁ a₂ : Symp ι F2) (mx mz : ι → F2)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0))
    (hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0)) :
    knillRecord mx mz (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂) =
      Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [recErr, knillRecord, knillTotal, blockPauli, Fin.isValue, Symp.x_apply,
      Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
      GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, Fin.reduceEq,
      ↓reduceIte, cnotMap, dataAncEquiv_symm_one, Sum.elim_inr, pairEquiv_symm_zero, Sum.elim_inl,
      dataAncEquiv_symm_zero, zero_add, GenPauli.mul_z, cnotConj_z, cnotAdj, bellRecord,
      GenPauli.toSymp, blkSymp, Symp.x_mk, Symp.z_mk, hCf i, hMx i, hMz i] <;>
    f2_abel

omit [DecidableEq ι] in
/-- The output block of a branch carries the fault of the correction, the correction and the
error of the second ancilla block. -/
theorem blkSymp_two_total (c : Symp ι F2) (G Mx Mz Cf : Pauli (Fin 3 × ι)) (E : Pauli ι)
    (a₁ a₂ : Symp ι F2) (hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0)
    (hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0))
    (hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0)) :
    blkSymp 2 (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂) = blkSymp 2 Cf + c + a₂ := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [blkSymp, knillTotal, blockPauli, Fin.isValue, Symp.x_apply,
      Pi.add_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x,
      GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x, ↓reduceIte, cnotMap,
      dataAncEquiv_symm_two, Sum.elim_inr, pairEquiv_symm_one, Fin.reduceEq, add_zero,
      GenPauli.mul_z, cnotConj_z, cnotAdj, hMz i, hMx i, hG i, zero_add] <;>
    f2_abel

/-- The supports of the fault layers of a branch: the layer after the `CNOT` acts on blocks `0`
and `1`, the flips of the measurement of block `0` (resp. `1`) on block `0` (resp. `1`), the fault
of the correction on block `2`. -/
structure FaultSupports (G Mx Mz Cf : Pauli (Fin 3 × ι)) : Prop where
  hG : ∀ i, G.x (2, i) = 0 ∧ G.z (2, i) = 0
  hMx : ∀ i, (Mx.x (1, i) = 0 ∧ Mx.z (1, i) = 0) ∧ (Mx.x (2, i) = 0 ∧ Mx.z (2, i) = 0)
  hMz : ∀ i, (Mz.x (0, i) = 0 ∧ Mz.z (0, i) = 0) ∧ (Mz.x (2, i) = 0 ∧ Mz.z (2, i) = 0)
  hCf : ∀ i, (Cf.x (0, i) = 0 ∧ Cf.z (0, i) = 0) ∧ (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0)

omit [Fintype ι] [DecidableEq ι] in
/-- The fault-free branch has fault layers with the right supports. -/
theorem faultSupports_one : FaultSupports (ι := ι) 1 1 1 1 :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩,
    fun _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- **Gate teleportation with arbitrary Pauli errors and a successful decoder.** Let `S` be a
stabilizer code, `Ū` any matrix mapping the code space into itself, and consider a branch of the
teleportation through `(I ⊗ Ū)|Φ̄⟩` with data error `E`, ancilla errors `a₁`, `a₂`, faults `G`,
`Mx`, `Mz`, `Cf` of the Bell measurement and of the correction `c`, and records `(mx | mz)`. If
the decoded logical Bell outcome `u` is right up to a stabilizer whenever the shifted record is
consistent (`u + ρ ∈ S.hat`, `ρ = (mx | mz) + recErr`), then there is a scalar `z` such that every
codeword `χ` is mapped to `z • P(Cf₂ + c + a₂) Ū P_u χ`, and `z ≠ 0` only if `u` is in the
normalizer. -/
theorem teleBranch_eq_of_residual (S : StabCode ι) (U : Matrix (ι → F2) (ι → F2) ℂ)
    (c : Symp ι F2) {G Mx Mz Cf : Pauli (Fin 3 × ι)} (hF : FaultSupports G Mx Mz Cf)
    (E : Pauli ι) (a₁ a₂ u : Symp ι F2) (mx mz : ι → F2)
    (hres : Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz ∈ Symp.dual S.hat →
      u + (Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz) ∈ S.hat) :
    ∃ z : ℂ, (z ≠ 0 → u ∈ Symp.dual S.hat) ∧ ∀ χ ∈ S.codeSpace,
      teleBranch (U * S.projector) c G Mx Mz Cf a₁ a₂ mx mz (Pauli.toMatrix E *ᵥ χ) =
        z • (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 Cf + c + a₂)) *ᵥ
          (U *ᵥ (Pauli.toMatrix (GenPauli.ofSymp u) *ᵥ χ))) := by
  set ρ := Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz with hρdef
  set amp := knillAmp mx mz (knillTotal G Mx Mz Cf (blockPauli 2 c) E a₁ a₂)
  have hbr : ∀ χ, teleBranch (U * S.projector) c G Mx Mz Cf a₁ a₂ mx mz
      (Pauli.toMatrix E *ᵥ χ) = amp • (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 Cf + c + a₂)) *ᵥ
        (U *ᵥ (S.projector *ᵥ (Pauli.toMatrix (GenPauli.ofSymp ρ) *ᵥ χ)))) := by
    intro χ
    rw [teleBranch_toMatrix, knillRecord_total c G Mx Mz Cf E a₁ a₂ mx mz hF.hMx hF.hMz hF.hCf,
      blkSymp_two_total c G Mx Mz Cf E a₁ a₂ hF.hG hF.hMx hF.hMz, ← Matrix.mulVec_mulVec]
  by_cases hρ : ρ ∈ Symp.dual S.hat
  · have hs := hres hρ
    have hu : u ∈ Symp.dual S.hat := by
      have h := (Symp.dual S.hat).add_mem (S.hat_le_dual hs) hρ
      rwa [add_assoc, F2.vec_add_self, add_zero] at h
    have hρu : ρ = u + (u + ρ) := by rw [← add_assoc, F2.vec_add_self, zero_add]
    obtain ⟨c₁, hc₁⟩ := toMatrix_ofSymp_add u (u + ρ)
    obtain ⟨c₂, hc₂⟩ := exists_toMatrix_ofSymp_mulVec_of_mem_hat S hs
    refine ⟨amp * (c₁ * c₂), fun _ => hu, fun χ hχ => ?_⟩
    rw [hbr, projector_mulVec_toMatrix_of_mem S hχ hρ, hρu, hc₁, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hc₂ χ hχ]
    simp only [Matrix.mulVec_smul, smul_smul]
  · refine ⟨0, fun h => absurd rfl h, fun χ hχ => ?_⟩
    rw [hbr, projector_mulVec_toMatrix_of_notMem S hχ hρ, Matrix.mulVec_zero, Matrix.mulVec_zero,
      smul_zero, zero_smul]

/-- **Non-vacuity**: the decoded outcome equal to the shifted record (an estimate equal to the
record error) satisfies the hypothesis of `teleBranch_eq_of_residual`. -/
theorem teleBranch_eq_of_exact (S : StabCode ι) (U : Matrix (ι → F2) (ι → F2) ℂ)
    (c : Symp ι F2) {G Mx Mz Cf : Pauli (Fin 3 × ι)} (hF : FaultSupports G Mx Mz Cf)
    (E : Pauli ι) (a₁ a₂ : Symp ι F2) (mx mz : ι → F2) :
    ∃ z : ℂ, ∀ χ ∈ S.codeSpace,
      teleBranch (U * S.projector) c G Mx Mz Cf a₁ a₂ mx mz (Pauli.toMatrix E *ᵥ χ) =
        z • (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 Cf + c + a₂)) *ᵥ
          (U *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz)) *ᵥ χ))) := by
  obtain ⟨z, -, h⟩ := teleBranch_eq_of_residual S U c hF E a₁ a₂ _ mx mz fun _ => by
    rw [F2.vec_add_self]
    exact S.hat.zero_mem
  exact ⟨z, h⟩

/-- **Clifford gates by teleportation.** If `Ū` implements the frame action `w` on the code
space (a logical Clifford gate, `PauliFrame.ECCircuit.implementsAction_encodedGate`) and the
correction is the logical Pauli `w u` (`Ū P_u Ū†`) of the decoded Bell outcome `u`, every
codeword `χ` is mapped to `z • P(Cf₂ + a₂) Ū χ`: the logical gate is applied exactly, and the
output block carries the error of the second ancilla block and the fault of the correction
only. -/
theorem teleBranch_eq_of_implements (S : StabCode ι) {U : Matrix (ι → F2) (ι → F2) ℂ}
    {w : Symp ι F2 →+ Symp ι F2} (hU : ImplementsAction S U w) {G Mx Mz Cf : Pauli (Fin 3 × ι)}
    (hF : FaultSupports G Mx Mz Cf) (E : Pauli ι) (a₁ a₂ u : Symp ι F2) (mx mz : ι → F2)
    (hres : Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz ∈ Symp.dual S.hat →
      u + (Symp.mk mx mz + recErr E.toSymp a₁ G Mx Mz) ∈ S.hat) :
    ∃ z : ℂ, ∀ χ ∈ S.codeSpace,
      teleBranch (U * S.projector) (w u) G Mx Mz Cf a₁ a₂ mx mz (Pauli.toMatrix E *ᵥ χ) =
        z • (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 Cf + a₂)) *ᵥ (U *ᵥ χ)) := by
  obtain ⟨z, hz, hbr⟩ := teleBranch_eq_of_residual S U (w u) hF E a₁ a₂ u mx mz hres
  by_cases hz0 : z = 0
  · exact ⟨0, fun χ hχ => by rw [hbr χ hχ, hz0, zero_smul, zero_smul]⟩
  obtain ⟨c₃, hc₃⟩ := hU.conj u (hz hz0)
  obtain ⟨c₄, hc₄⟩ := toMatrix_ofSymp_add (blkSymp 2 Cf + a₂) (w u)
  obtain ⟨c₅, hc₅⟩ := toMatrix_ofSymp_mul_self (w u)
  refine ⟨z * (c₃ * (c₄ * c₅)), fun χ hχ => ?_⟩
  have e1 : blkSymp 2 Cf + w u + a₂ = blkSymp 2 Cf + a₂ + w u := add_right_comm _ _ _
  have hsq : ∀ v : (ι → F2) → ℂ, Pauli.toMatrix (GenPauli.ofSymp (w u)) *ᵥ
      (Pauli.toMatrix (GenPauli.ofSymp (w u)) *ᵥ v) = c₅ • v := by
    intro v
    rw [Matrix.mulVec_mulVec, hc₅, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hbr χ hχ, hc₃ χ hχ, e1, hc₄, Matrix.mulVec_smul, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hsq]
  simp only [Matrix.mulVec_smul, smul_smul]

end Branch

/-! ## CSS codes decoded by binary decoders -/

section CSS

variable (C : CSSCode ι)

omit [DecidableEq ι] in
/-- An estimate of the record error is right up to a stabilizer of a CSS code exactly when its
`X` part is right up to an element of `C_X` and its `Z` part up to an element of `C_Z`. -/
theorem add_mem_hat_iff {est e : Symp ι F2} :
    est + e ∈ C.toStabCode.hat ↔
      Symp.x est + Symp.x e ∈ C.C_X ∧ Symp.z est + Symp.z e ∈ C.C_Z := by
  rw [CSSCode.mem_hat_toStabCode, map_add, map_add]

variable {Cp Cb : Type*} [Fintype Cp] [Fintype Cb]

/-- The **readout estimate** of the record error: the binary decoder `decB` of the bit problem
`C.xDistProblem Hb` (the `Z`-checks `Hb`) applied to the syndrome of the `Z` record `mx`, and the
binary decoder `decP` of the phase problem `C.zDistProblem Hp` (the `X`-checks `Hp`) applied to
the syndrome of the `X` record `mz`. -/
def readoutEst {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2}
    (decP : Decoder (C.zDistProblem Hp)) (decB : Decoder (C.xDistProblem Hb))
    (mx mz : ι → F2) : Symp ι F2 :=
  Symp.mk (decB.decode (Hb *ᵥ mx)) (decP.decode (Hp *ᵥ mz))

omit [DecidableEq ι] [Fintype Cp] in
/-- On a consistent record the syndromes of the `X` checks of the `Z` part vanish. -/
theorem mulVec_z_eq_zero_of_mem_dual {Hp : Matrix Cp ι F2} (hHp : ∀ j, Hp j ∈ C.C_X)
    {ρ : Symp ι F2} (hρ : ρ ∈ Symp.dual C.toStabCode.hat) : Hp *ᵥ Symp.z ρ = 0 := by
  funext j
  have h := Symp.mem_dual.1 hρ (Symp.mk (Hp j) 0)
    (CSSCode.mem_hat_toStabCode.2 ⟨hHp j, C.C_Z.zero_mem⟩)
  rw [Symp.form_apply, Symp.z_mk, Symp.x_mk, zero_dotProduct, zero_sub, neg_eq_zero] at h
  exact h

omit [DecidableEq ι] [Fintype Cb] in
/-- On a consistent record the syndromes of the `Z` checks of the `X` part vanish. -/
theorem mulVec_x_eq_zero_of_mem_dual {Hb : Matrix Cb ι F2} (hHb : ∀ j, Hb j ∈ C.C_Z)
    {ρ : Symp ι F2} (hρ : ρ ∈ Symp.dual C.toStabCode.hat) : Hb *ᵥ Symp.x ρ = 0 := by
  funext j
  have h := Symp.mem_dual.1 hρ (Symp.mk 0 (Hb j))
    (CSSCode.mem_hat_toStabCode.2 ⟨C.C_X.zero_mem, hHb j⟩)
  rw [Symp.form_apply, Symp.z_mk, Symp.x_mk, zero_dotProduct, sub_zero] at h
  exact h

omit [DecidableEq ι] in
/-- **The readout estimate is successful when both binary decoders succeed.** For a CSS code
whose checks `Hp`, `Hb` lie in `C_X`, `C_Z`, if the phase decoder succeeds on the `Z` part of
the record error and the bit decoder on its `X` part (the complements of the logical-failure
events of `FTQCLean.FT.Counting.Peierls`), then on every consistent record the decoded logical
Bell outcome `(mx | mz) + readoutEst` is the shifted record up to a stabilizer. -/
theorem readoutEst_residual {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2}
    (hHp : ∀ j, Hp j ∈ C.C_X) (hHb : ∀ j, Hb j ∈ C.C_Z)
    (decP : Decoder (C.zDistProblem Hp)) (decB : Decoder (C.xDistProblem Hb))
    (e : Symp ι F2) (mx mz : ι → F2)
    (hP : (C.zDistProblem Hp).L *ᵥ
      (Symp.z e + decP.decode ((C.zDistProblem Hp).H *ᵥ Symp.z e)) = 0)
    (hB : (C.xDistProblem Hb).L *ᵥ
      (Symp.x e + decB.decode ((C.xDistProblem Hb).H *ᵥ Symp.x e)) = 0) :
    Symp.mk mx mz + e ∈ Symp.dual C.toStabCode.hat →
      (Symp.mk mx mz + readoutEst C decP decB mx mz) + (Symp.mk mx mz + e) ∈
        C.toStabCode.hat := by
  intro hρ
  have hx := mulVec_x_eq_zero_of_mem_dual C hHb hρ
  have hz := mulVec_z_eq_zero_of_mem_dual C hHp hρ
  rw [map_add, Symp.x_mk, Matrix.mulVec_add] at hx
  rw [map_add, Symp.z_mk, Matrix.mulVec_add] at hz
  have hmx : Hb *ᵥ mx = Hb *ᵥ Symp.x e :=
    calc Hb *ᵥ mx = Hb *ᵥ mx + Hb *ᵥ Symp.x e + Hb *ᵥ Symp.x e := by
          rw [add_assoc, F2.vec_add_self, add_zero]
      _ = Hb *ᵥ Symp.x e := by rw [hx, zero_add]
  have hmz : Hp *ᵥ mz = Hp *ᵥ Symp.z e :=
    calc Hp *ᵥ mz = Hp *ᵥ mz + Hp *ᵥ Symp.z e + Hp *ᵥ Symp.z e := by
          rw [add_assoc, F2.vec_add_self, add_zero]
      _ = Hp *ᵥ Symp.z e := by rw [hz, zero_add]
  have e1 : Symp.mk mx mz + readoutEst C decP decB mx mz + (Symp.mk mx mz + e) =
      readoutEst C decP decB mx mz + e := by
    rw [add_comm (Symp.mk mx mz) (readoutEst C decP decB mx mz), add_assoc,
      ← add_assoc (Symp.mk mx mz), F2.vec_add_self, zero_add]
  rw [e1, add_mem_hat_iff]
  refine ⟨?_, ?_⟩
  · rw [readoutEst, Symp.x_mk, hmx, add_comm, ← CSSCode.xDistProblem_L_mulVec_eq_zero_iff C Hb]
    exact hB
  · rw [readoutEst, Symp.z_mk, hmz, add_comm, ← CSSCode.zDistProblem_L_mulVec_eq_zero_iff C Hp]
    exact hP

/-- **Gate teleportation on a CSS block with binary decoders** (Gottesman `1310.2984v3`,
Section 6). For a CSS code with checks `Hp ⊆ C_X`, `Hb ⊆ C_Z`, any matrix `Ū` mapping the code
space into itself, and a branch whose record error `e` is decoded successfully by the phase and
bit decoders, every codeword `χ` is mapped to `z • P(Cf₂ + c + a₂) Ū P_u χ`, `u` the decoded
logical Bell outcome `(mx | mz) + readoutEst`. -/
theorem css_teleBranch_readout {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2}
    (hHp : ∀ j, Hp j ∈ C.C_X) (hHb : ∀ j, Hb j ∈ C.C_Z)
    (decP : Decoder (C.zDistProblem Hp)) (decB : Decoder (C.xDistProblem Hb))
    (U : Matrix (ι → F2) (ι → F2) ℂ) (c : Symp ι F2) {G Mx Mz Cf : Pauli (Fin 3 × ι)}
    (hF : FaultSupports G Mx Mz Cf) (E : Pauli ι) (a₁ a₂ : Symp ι F2) (mx mz : ι → F2)
    (hP : (C.zDistProblem Hp).L *ᵥ (Symp.z (recErr E.toSymp a₁ G Mx Mz) +
      decP.decode ((C.zDistProblem Hp).H *ᵥ Symp.z (recErr E.toSymp a₁ G Mx Mz))) = 0)
    (hB : (C.xDistProblem Hb).L *ᵥ (Symp.x (recErr E.toSymp a₁ G Mx Mz) +
      decB.decode ((C.xDistProblem Hb).H *ᵥ Symp.x (recErr E.toSymp a₁ G Mx Mz))) = 0) :
    ∃ z : ℂ, ∀ χ ∈ C.toStabCode.codeSpace,
      teleBranch (U * C.toStabCode.projector) c G Mx Mz Cf a₁ a₂ mx mz
          (Pauli.toMatrix E *ᵥ χ) =
        z • (Pauli.toMatrix (GenPauli.ofSymp (blkSymp 2 Cf + c + a₂)) *ᵥ
          (U *ᵥ (Pauli.toMatrix (GenPauli.ofSymp
            (Symp.mk mx mz + readoutEst C decP decB mx mz)) *ᵥ χ))) := by
  obtain ⟨z, -, h⟩ := teleBranch_eq_of_residual C.toStabCode U c hF E a₁ a₂ _ mx mz
    (readoutEst_residual C hHp hHb decP decB _ mx mz hP hB)
  exact ⟨z, h⟩

end CSS

/-! ## A computation by successive teleportations -/

section Chain

/-- The data of one teleportation step of a computation: the gate `Ū`, the Pauli error `mem`
accumulated by the data block since the previous step (memory noise, before the Bell
measurement), the errors `a₁`, `a₂` of the ancilla, the faults, the records, the correction `c`
and the decoder's estimate `est` of the record error. -/
structure Step (ι : Type*) [Fintype ι] where
  /-- The gate of the ancilla `(I ⊗ Ū)|Φ̄⟩`. -/
  U : Matrix (ι → F2) (ι → F2) ℂ
  /-- The memory error of the data block before the Bell measurement. -/
  mem : Pauli ι
  /-- The fault layer after the transversal `CNOT`. -/
  G : Pauli (Fin 3 × ι)
  /-- The flips of the `X` measurement of the data. -/
  Mx : Pauli (Fin 3 × ι)
  /-- The flips of the `Z` measurement of the first ancilla block. -/
  Mz : Pauli (Fin 3 × ι)
  /-- The fault of the correction. -/
  Cf : Pauli (Fin 3 × ι)
  /-- The error of the first ancilla block. -/
  a₁ : Symp ι F2
  /-- The error of the second ancilla block. -/
  a₂ : Symp ι F2
  /-- The record of the `Z` measurement of the first ancilla block. -/
  mx : ι → F2
  /-- The record of the `X` measurement of the data. -/
  mz : ι → F2
  /-- The Pauli correction on the output block. -/
  c : Symp ι F2
  /-- The decoder's estimate of the record error. -/
  est : Symp ι F2

namespace Step

variable (S : StabCode ι)

/-- The decoded logical Bell outcome of a step. -/
def out (s : Step ι) : Symp ι F2 := Symp.mk s.mx s.mz + s.est

/-- The error of the output block of a step: the fault of the correction, the correction and the
error of the second ancilla block. -/
def outErr (s : Step ι) : Symp ι F2 := blkSymp 2 s.Cf + s.c + s.a₂

/-- The branch of a step on the input state `ψ` of the data block (before its memory error). -/
noncomputable def apply (s : Step ι) (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  teleBranch (s.U * S.projector) s.c s.G s.Mx s.Mz s.Cf s.a₁ s.a₂ s.mx s.mz
    (Pauli.toMatrix s.mem *ᵥ ψ)

/-- A step **decodes** the incoming error `f` (the error of the previous output block) when, on
the consistent records, the estimate is the record error of the data error `mem + f` up to a
stabilizer. -/
def Decodes (s : Step ι) (f : Symp ι F2) : Prop :=
  Symp.mk s.mx s.mz + recErr (s.mem.toSymp + f) s.a₁ s.G s.Mx s.Mz ∈ Symp.dual S.hat →
    s.est + recErr (s.mem.toSymp + f) s.a₁ s.G s.Mx s.Mz ∈ S.hat

end Step

/-- The state of the data block after `t` steps (unnormalized, on the branch). -/
noncomputable def run (S : StabCode ι) (steps : ℕ → Step ι) (χ₀ : (ι → F2) → ℂ) :
    ℕ → (ι → F2) → ℂ
  | 0 => χ₀
  | t + 1 => (steps t).apply S (run S steps χ₀ t)

/-- The ideal logical state after `t` steps: the gates `Ū` after the Pauli operators of the
decoded Bell outcomes, which the controller knows. -/
noncomputable def ideal (steps : ℕ → Step ι) (χ₀ : (ι → F2) → ℂ) : ℕ → (ι → F2) → ℂ
  | 0 => χ₀
  | t + 1 => (steps t).U *ᵥ (Pauli.toMatrix (GenPauli.ofSymp (steps t).out) *ᵥ
      ideal steps χ₀ t)

/-- The error carried into step `t` by the output block of step `t - 1` (none at the start). -/
def frameIn (steps : ℕ → Step ι) : ℕ → Symp ι F2
  | 0 => 0
  | t + 1 => (steps t).outErr

/-- **A computation by successive teleportations, in Hilbert space.** Let every gate `Ū_t` map
the code space into itself, let the fault layers of every step have the right supports, and let
every step decode its record error (`Step.Decodes`, for the error `mem_t + f_t` of the data, `f_t`
the error of the previous output block). Then after `n` steps the data block is
`z • P(f_n) Ū_{n-1} P_{u_{n-1}} ⋯ Ū_0 P_{u_0} χ₀` for some scalar `z`, with `u_t` the decoded
Bell outcomes: the logical computation is the ideal one, up to the known Pauli frames, and the
block carries the error of the last output block only. -/
theorem run_eq (S : StabCode ι) (steps : ℕ → Step ι) {χ₀ : (ι → F2) → ℂ}
    (hχ₀ : χ₀ ∈ S.codeSpace)
    (hU : ∀ t, ∀ χ ∈ S.codeSpace, (steps t).U *ᵥ χ ∈ S.codeSpace)
    (hF : ∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf)
    (n : ℕ) (hdec : ∀ t < n, (steps t).Decodes S (frameIn steps t)) :
    ∃ z : ℂ, (z ≠ 0 → ideal steps χ₀ n ∈ S.codeSpace) ∧
      run S steps χ₀ n =
        z • (Pauli.toMatrix (GenPauli.ofSymp (frameIn steps n)) *ᵥ ideal steps χ₀ n) := by
  induction n with
  | zero =>
    refine ⟨1, fun _ => hχ₀, ?_⟩
    rw [one_smul, frameIn, ofSymp_zero, map_one, Matrix.one_mulVec]
    rfl
  | succ t ih =>
    obtain ⟨z, hzc, hz⟩ := ih fun t' ht' => hdec t' (Nat.lt_succ_of_lt ht')
    set s := steps t
    set f := frameIn steps t
    have hE : (s.mem * GenPauli.ofSymp f : Pauli ι).toSymp = s.mem.toSymp + f := by
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
    have hd := hdec t (Nat.lt_succ_self t)
    obtain ⟨z', hz'u, hz'⟩ := teleBranch_eq_of_residual S s.U s.c (hF t)
      (s.mem * GenPauli.ofSymp f) s.a₁ s.a₂ s.out s.mx s.mz (by
        rw [hE]
        intro hρ
        have h := hd hρ
        rwa [Step.out, add_add_add_comm, F2.vec_add_self, zero_add])
    by_cases hz0 : z = 0
    · refine ⟨0, fun h => absurd rfl h, ?_⟩
      change s.apply S (run S steps χ₀ t) = _
      rw [hz, hz0, zero_smul, zero_smul, Step.apply, Matrix.mulVec_zero]
      have h0 := teleBranch_smul (s.U * S.projector) s.c s.G s.Mx s.Mz s.Cf s.a₁ s.a₂ s.mx s.mz 0
        (0 : (ι → F2) → ℂ)
      rwa [zero_smul, zero_smul] at h0
    have hχ := hzc hz0
    refine ⟨z * z', fun hzz => ?_, ?_⟩
    · have hu := hz'u (right_ne_zero_of_mul hzz)
      exact hU t _ (toMatrix_ofSymp_mulVec_mem S hu hχ)
    · change s.apply S (run S steps χ₀ t) = _
      rw [hz, Step.apply, Matrix.mulVec_smul, teleBranch_smul, Matrix.mulVec_mulVec,
        ← map_mul, hz' _ hχ, smul_smul]
      rfl

/-- The ideal state of a Clifford computation: the gates applied to the initial codeword. -/
noncomputable def cliffordIdeal (steps : ℕ → Step ι) (χ₀ : (ι → F2) → ℂ) : ℕ → (ι → F2) → ℂ
  | 0 => χ₀
  | t + 1 => (steps t).U *ᵥ cliffordIdeal steps χ₀ t

/-- The error carried into step `t` of a Clifford computation: the correction cancels the
logical Pauli of the teleportation, and the output block carries the fault of the correction and
the error of the second ancilla block. -/
def cliffordFrame (steps : ℕ → Step ι) : ℕ → Symp ι F2
  | 0 => 0
  | t + 1 => blkSymp 2 (steps t).Cf + (steps t).a₂

/-- **A Clifford computation by successive teleportations**: if every step implements a
logical Clifford gate (`Ū_t` implements `w_t`) and is corrected by the logical Pauli `w_t u_t` of
its decoded Bell outcome, and every step decodes its record error, then after `n` steps the data
block is `z • P(f_n) Ū_{n-1} ⋯ Ū_0 χ₀`: exactly the ideal logical computation. -/
theorem run_eq_of_implements (S : StabCode ι) (steps : ℕ → Step ι)
    (w : ℕ → Symp ι F2 →+ Symp ι F2) {χ₀ : (ι → F2) → ℂ} (hχ₀ : χ₀ ∈ S.codeSpace)
    (hU : ∀ t, ImplementsAction S (steps t).U (w t)) (hc : ∀ t, (steps t).c = w t (steps t).out)
    (hF : ∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf)
    (n : ℕ) (hdec : ∀ t < n, (steps t).Decodes S (cliffordFrame steps t)) :
    ∃ z : ℂ, run S steps χ₀ n =
      z • (Pauli.toMatrix (GenPauli.ofSymp (cliffordFrame steps n)) *ᵥ
        cliffordIdeal steps χ₀ n) := by
  have hcl : ∀ n, cliffordIdeal steps χ₀ n ∈ S.codeSpace := by
    intro n
    induction n with
    | zero => exact hχ₀
    | succ t ih => exact (hU t).mapsTo _ ih
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [one_smul, cliffordFrame, ofSymp_zero, map_one, Matrix.one_mulVec]
    rfl
  | succ t ih =>
    obtain ⟨z, hz⟩ := ih fun t' ht' => hdec t' (Nat.lt_succ_of_lt ht')
    have hE : ((steps t).mem * GenPauli.ofSymp (cliffordFrame steps t) : Pauli ι).toSymp =
        (steps t).mem.toSymp + cliffordFrame steps t := by
      rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
    have hd := hdec t (Nat.lt_succ_self t)
    obtain ⟨z', hz'⟩ := teleBranch_eq_of_implements S (hU t) (hF t)
      ((steps t).mem * GenPauli.ofSymp (cliffordFrame steps t)) (steps t).a₁ (steps t).a₂
      (steps t).out (steps t).mx (steps t).mz (by
        rw [hE]
        intro hρ
        have h := hd hρ
        rwa [Step.out, add_add_add_comm, F2.vec_add_self, zero_add])
    refine ⟨z * z', ?_⟩
    have e1 : run S steps χ₀ (t + 1) = (steps t).apply S (run S steps χ₀ t) := rfl
    have e2 : cliffordIdeal steps χ₀ (t + 1) = (steps t).U *ᵥ cliffordIdeal steps χ₀ t := rfl
    have e3 : cliffordFrame steps (t + 1) = blkSymp 2 (steps t).Cf + (steps t).a₂ := rfl
    rw [e1, e2, e3, hz, Step.apply, Matrix.mulVec_smul, teleBranch_smul, Matrix.mulVec_mulVec,
      ← map_mul, hc t, hz' _ (hcl t), smul_smul]

end Chain

end ConstantOverheadTeleport
