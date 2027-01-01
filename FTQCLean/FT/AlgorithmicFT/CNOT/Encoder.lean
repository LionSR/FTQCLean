/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Fold.Encoder

/-!
# Transversal `CNOT` acts on the surface-code space as the logical `CNOT`

Zhou et al., arXiv:2406.17653v2, transversal realization: on `B` blocks of the unrotated surface
code `surfaceCode m`, the gate list of transversal `CNOT` from block `c` to block `t`
(`CNOT` from qubit `(c, q)` to qubit `(t, q)` for every position `q`,
`AFT.FoldCode.cnotLayerGates`) maps the code space onto itself and acts on the encoded qubits as
the `CNOT` from the encoded qubit of block `c` to that of block `t`, with no Pauli frame and up
to a global phase. With `AFT.FoldEncoder.foldH_encoder` and `AFT.FoldEncoder.foldS_encoder` this
gives the encoder identity `U E = E V` for every layer of the joint-frame circuits
(`AFT.JLayer`): `CNOT`, `H` and `S` generate the logical Clifford group.

## Main results

* `AFT.CNOTEncoder.apply_cnotLayerGates`: the gates of transversal `CNOT` on Pauli operators.
* `AFT.CNOTEncoder.cnot_logical_X`, `AFT.CNOTEncoder.cnot_logical_Z`: the images of the logical
  operators, signs included: `X̄_c ↦ X̄_c X̄_t`, `Z̄_t ↦ Z̄_c Z̄_t`, all others fixed.
* `AFT.CNOTEncoder.cnot_encoder`: the encoder identity.
* `AFT.CNOTEncoder.layer_encoder`: the encoder identity for every layer `L : JLayer B`, with `V`
  acting on the encoded qubits as `JLayer.logicalAut L` (`CNOT`, `H` or `S`).
-/

open Matrix Pauli Finset

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace CNOTEncoder

open FoldEncoder

variable (m B : ℕ)

/-- **The gates of transversal `CNOT` on Pauli operators** (Zhou et al., arXiv:2406.17653v2,
transversal realization): the `x` bits of block `c` are added to block `t`, the `z` bits of block
`t` to block `c`, and the phase is unchanged. -/
theorem apply_cnotLayerGates {c t : Fin B} (h : c ≠ t) (P : Pauli (Fin B × SurfaceQubit m)) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.cnot c t h)) P =
      ⟨fun p => P.x p + if p.1 = t then P.x (c, p.2) else 0,
        fun p => P.z p + if p.1 = c then P.z (t, p.2) else 0, P.phase⟩ := by
  rw [FoldCode.layerGates, FoldCode.cnotLayerGates, LOp.apply_cnotGates]
  · ext1
    · funext p
      simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [FoldCode.sum_ite_blk univ t]
      simp
    · funext p
      simp only [List.map_map, Function.comp_def, Finset.sum_map_toList]
      rw [FoldCode.sum_ite_blk univ c]
      simp
    · rfl
  · intro a ha a' ha'
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at ha ha'
    obtain ⟨q, rfl⟩ := ha
    obtain ⟨q', rfl⟩ := ha'
    simp [h]

/-- **Transversal `CNOT` on `X̄`** (Zhou et al., arXiv:2406.17653v2, transversal realization):
`X̄_c ↦ X̄_c X̄_t` and `X̄_j ↦ X̄_j` for `j ≠ c`, signs included. -/
theorem cnot_logical_X {c t : Fin B} (h : c ≠ t) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.cnot c t h)) ((frame m B).xbar j) =
      if j.1 = c then (frame m B).xbar j * (frame m B).xbar (t, ()) else (frame m B).xbar j := by
  rw [apply_cnotLayerGates m B h]
  by_cases hj : j.1 = c
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      by_cases hp : p.1 = t
      · simp [frame_xbar, hp, hj, Ne.symm h]
      · simp [frame_xbar, hp, hj]
    · funext p
      simp [frame_xbar]
    · simp only [frame_xbar, GenPauli.mul_phase, embedBlock_phase]
      rw [show ((embedBlock j.1) (ofX (surfaceCodeXLog m))).z = 0 from
        funext fun p => by simp, zero_dotProduct]
      simp
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      by_cases hp : p.1 = t
      · simp [frame_xbar, hp, Ne.symm hj]
      · simp [frame_xbar, hp]
    · funext p
      simp [frame_xbar]
    · simp [frame_xbar]

/-- **Transversal `CNOT` on `Z̄`** (Zhou et al., arXiv:2406.17653v2, transversal realization):
`Z̄_t ↦ Z̄_c Z̄_t` and `Z̄_j ↦ Z̄_j` for `j ≠ t`, signs included. -/
theorem cnot_logical_Z {c t : Fin B} (h : c ≠ t) (j : Fin B × Unit) :
    CliffordCircuit.apply ((surfaceFoldCode m).layerGates (.cnot c t h)) ((frame m B).zbar j) =
      if j.1 = t then (frame m B).zbar (c, ()) * (frame m B).zbar j else (frame m B).zbar j := by
  rw [apply_cnotLayerGates m B h]
  by_cases hj : j.1 = t
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      simp [frame_zbar]
    · funext p
      by_cases hp : p.1 = c
      · simp [frame_zbar, hp, hj, h]
      · simp [frame_zbar, hp, hj]
    · simp only [frame_zbar, GenPauli.mul_phase, embedBlock_phase]
      rw [show ((embedBlock j.1) (ofZ (surfaceCodeZLog m))).x = 0 from
        funext fun p => by simp, dotProduct_zero]
      simp
  · simp only [hj, ↓reduceIte]
    ext1
    · funext p
      simp [frame_zbar]
    · funext p
      by_cases hp : p.1 = c
      · simp [frame_zbar, hp, Ne.symm hj]
      · simp [frame_zbar, hp]
    · simp [frame_zbar]

/-- The encoded qubits of distinct blocks are distinct. -/
theorem pair_ne {c t : Fin B} (h : c ≠ t) : ((c, ()) : Fin B × Unit) ≠ (t, ()) :=
  fun he => h (congrArg Prod.fst he)

/-- **Transversal `CNOT` acts on the code space as the logical `CNOT`** (Zhou et al.,
arXiv:2406.17653v2, transversal realization): for the encoder `E` of `B` blocks of
`surfaceCode m` with the logical frame `X̄_b = X(x̄)`, `Z̄_b = Z(z̄)`, the unitary `U` of the gates
of transversal `CNOT` from block `c` to block `t` satisfies `U E = E V` for a Clifford unitary `V`
of the encoded qubits acting on Pauli operators as the `CNOT` from the encoded qubit of block `c`
to that of block `t` (so `V` is that `CNOT` up to a global phase; no Pauli frame). -/
theorem cnot_encoder (z : (frame m B).ZeroState) {c t : Fin B} (h : c ≠ t) :
    ∃ V : Clifford (Fin B × Unit),
      Clifford.conjAut V = PauliAut.cnot (c, ()) (t, ()) (pair_ne B h) ∧
      ((layerU m B (.cnot c t h) : Matrix.unitaryGroup (Fin B × SurfaceQubit m → F2) ℂ) :
          Matrix (Fin B × SurfaceQubit m → F2) (Fin B × SurfaceQubit m → F2) ℂ) *
          (frame m B).encoderMatrix z =
        (frame m B).encoderMatrix z * ((V : Matrix.unitaryGroup (Fin B × Unit → F2) ℂ) :
          Matrix (Fin B × Unit → F2) (Fin B × Unit → F2) ℂ) := by
  obtain ⟨V, hV, hUE⟩ := (frame m B).exists_clifford_mul_encoderMatrix z
    (layerU m B (.cnot c t h)) (mapAut_layerU m B _)
  refine ⟨V, hV.trans ((frame m B).autLogical_ext _ (fun j => ?_) (fun j => ?_)), hUE⟩
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, cnot_logical_X m B h]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = c
    · subst hb
      rw [PauliAut.cnot_X_control, map_mul, StabCode.LogicalFrame.toHom_X,
        StabCode.LogicalFrame.toHom_X]
      simp only [↓reduceIte, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.cnot_apply_of_eq_zero _ _ _ (by simp [X, hb]) (by simp [X]),
        StabCode.LogicalFrame.toHom_X]
      simp only [hb, ↓reduceIte, inv_mul_cancel]
      exact one_mem _
  · rw [conjAut_layerU, CliffordCircuit.toPauliAut_apply, cnot_logical_Z m B h]
    obtain ⟨b', ⟨⟩⟩ := j
    by_cases hb : b' = t
    · subst hb
      rw [PauliAut.cnot_Z_target, map_mul, StabCode.LogicalFrame.toHom_Z,
        StabCode.LogicalFrame.toHom_Z]
      simp only [↓reduceIte, inv_mul_cancel]
      exact one_mem _
    · rw [PauliAut.cnot_apply_of_eq_zero _ _ _ (by simp [Z]) (by simp [Z, hb]),
        StabCode.LogicalFrame.toHom_Z]
      simp only [hb, ↓reduceIte, inv_mul_cancel]
      exact one_mem _

/-- **The logical action of a layer** (Zhou et al., arXiv:2406.17653v2, transversal and
surface-code realizations): the `CNOT` of the encoded qubits for transversal `CNOT`, the Hadamard
gate for fold `H` and the phase gate for fold `S`. -/
def logicalAut : JLayer B → PauliAut (Fin B × Unit)
  | .cnot c t h => PauliAut.cnot (c, ()) (t, ()) (pair_ne B h)
  | .foldH b => PauliAut.hadamard (b, ())
  | .foldS b => PauliAut.phaseGate (b, ())

/-- **Every layer acts on the code space as its logical Clifford gate** (Zhou et al.,
arXiv:2406.17653v2, transversal and surface-code realizations): for every layer `L` of the
joint-frame circuits on `B` blocks of `surfaceCode m` (transversal `CNOT`, fold `H`, fold `S`),
the unitary `U` of its gates satisfies `U E = E V` for the encoder `E` and a Clifford unitary `V`
of the encoded qubits acting on Pauli operators as `logicalAut B L`. -/
theorem layer_encoder (z : (frame m B).ZeroState) (L : JLayer B) :
    ∃ V : Clifford (Fin B × Unit), Clifford.conjAut V = logicalAut B L ∧
      ((layerU m B L : Matrix.unitaryGroup (Fin B × SurfaceQubit m → F2) ℂ) :
          Matrix (Fin B × SurfaceQubit m → F2) (Fin B × SurfaceQubit m → F2) ℂ) *
          (frame m B).encoderMatrix z =
        (frame m B).encoderMatrix z * ((V : Matrix.unitaryGroup (Fin B × Unit → F2) ℂ) :
          Matrix (Fin B × Unit → F2) (Fin B × Unit → F2) ℂ) := by
  cases L with
  | cnot c t h => exact cnot_encoder m B z h
  | foldH b => exact foldH_encoder m B z b
  | foldS b => exact foldS_encoder m B z b

end CNOTEncoder

end AFT
