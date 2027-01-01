/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Rotation
import FTQCLean.FT.Surface.Universal.RotationRounds

/-!
# The rotated Hadamard of a patch from the rotation with repeated rounds

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.4 (Figure 17.24) and
§17.3.5.

`SurfaceComputation.RotatedHadamard` asks for a Kraus operator on one patch that, on runs
without failure, preserves `surfaceCode m` and exchanges `X̄` and `Z̄`. This file gives the
instance whose operator is the physical one: the patch is embedded in the register of the
rotation, the rounds of `PatchRotation.rotProtoT` are run with Pauli faults and the decoders'
corrections, the transversal Hadamard is applied and the rotated patch is read back.

## Main definitions

* `RotationEmbedding L`: the embedding of a patch (with the ancilla patches in their stabilizer
  states) into the register of the rotation, and the readout of the rotated patch, with the
  properties that identify the data patch and the rotated patch with `surfaceCode (L - 1)`.
* `RotationDecoder L T Ω Loc path p β`: a noisy run of `rotProtoT L T` on every `ω`, cut into
  segments, with a final Pauli operator, a witnessed failure event, and the property that on
  runs without failure the corrected run takes the initial stage to the rotated stage with
  trivial signs and the logical operators to the logical operators.
* `RotationDecoder.op`, `RotationDecoder.toRotatedHadamard`: the gadget.

## Restrictions

Both structures are hypotheses of the instance. The embedding is constructed in
`FTQCLean.FT.Surface.Universal.RotationEmbed` (`rotationEmbedding`); a `RotationDecoder`, from the
sixteen transition problems of `FTQCLean.FT.Gadget.CodeSurgery.RotationTransitions` through
`PatchRotation.rotation_segs_frame`, is not. The threshold for circuits
(`SurfaceComputation.Src.surface_threshold_words_had`) performs the Hadamard gate by teleportation
instead and does not use this gadget.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery CodeDeformation PatchRotation

/-- **The patch inside the register of the rotation.** `Ein` embeds a state of the patch, with
the four ancilla patches in their stabilizer states, as a state of the initial stage with trivial
signs; `Eout` reads the rotated patch back after the transversal Hadamard. The logical
operators of `surfaceCode (L - 1)` correspond to those of the two stages. -/
structure RotationEmbedding (L : ℕ) where
  /-- The embedding of the patch. -/
  Ein : Matrix (Fin (N L) → F2) (SurfaceQubit (L - 1) → F2) ℂ
  /-- The readout of the rotated patch. -/
  Eout : Matrix (SurfaceQubit (L - 1) → F2) (Fin (N L) → F2) ℂ
  /-- Code states embed as states of the initial stage with trivial signs. -/
  in_stage : ∀ ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace,
    InStage (stageD L) 0 (Ein *ᵥ ψ)
  /-- `X̄` of the patch is `X̄_D`. -/
  in_X : ∀ ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace,
    Ein *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ ψ) =
      op true (X0 L) *ᵥ (Ein *ᵥ ψ)
  /-- `Z̄` of the patch is `Z̄_D`. -/
  in_Z : ∀ ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace,
    Ein *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ ψ) =
      op false (Z0 L) *ᵥ (Ein *ᵥ ψ)
  /-- A state stabilized by the Hadamard images of the generators of the rotated stage, with
  trivial signs, is read out as a code state. -/
  out_mem : ∀ φ : (Fin (N L) → F2) → ℂ, (∀ τ, Stab (!τ) ((stageRot L).gens τ) 0 φ) →
    Eout *ᵥ φ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace
  /-- The Hadamard image of `X̄_rot` is `Z̄` of the patch. -/
  out_X : ∀ φ : (Fin (N L) → F2) → ℂ, (∀ τ, Stab (!τ) ((stageRot L).gens τ) 0 φ) →
    Eout *ᵥ (op false (Xr L) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ (Eout *ᵥ φ)
  /-- The Hadamard image of `Z̄_rot` is `X̄` of the patch. -/
  out_Z : ∀ φ : (Fin (N L) → F2) → ℂ, (∀ τ, Stab (!τ) ((stageRot L).gens τ) 0 φ) →
    Eout *ᵥ (op true (Zr L) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ (Eout *ᵥ φ)

/-- **A decoded noisy run of the rotation with repeated rounds.** On the run `ω` the rounds of
`rotProtoT L T` are executed in the segments `segs ω` (Pauli errors before every round, and the
decoders' corrections at the ends of the segments), followed by the Pauli operator
`X^{fx ω} Z^{fz ω}` that fixes the signs and the logical frame. The failure event is witnessed;
on every other run the corrected run takes the states of the initial stage with trivial signs
to states of the rotated stage with trivial signs, and `X̄_D`, `Z̄_D` to `X̄_rot`, `Z̄_rot`. -/
structure RotationDecoder (L T : ℕ) (Ω Loc : Type*) (path : Ω → Finset Loc) (p β : ℝ) where
  /-- The segments of the run. -/
  segs : Ω → List (Seg (N L))
  /-- The segments run the rounds of the rotation with repeated rounds. -/
  proto : ∀ ω, (segs ω).flatMap Seg.P = rotProtoT L T
  /-- The `X` part of the final Pauli operator. -/
  fx : Ω → Fin (N L) → F2
  /-- The `Z` part of the final Pauli operator. -/
  fz : Ω → Fin (N L) → F2
  /-- The failure event. -/
  fails : Ω → Prop
  /-- The fault locations of the gadget. -/
  region : Finset Loc
  /-- **Soundness of the decoders**: without failure the corrected run is the rotation with
  trivial signs and trivial frame. -/
  frame : ∀ ω, ¬ fails ω → ∀ ψ : (Fin (N L) → F2) → ℂ, InStage (stageD L) 0 ψ →
    InStage (stageRot L) 0 ((pauliErr (fx ω) (fz ω) * segsOp (segs ω)) *ᵥ ψ) ∧
    op true (Xr L) *ᵥ ((pauliErr (fx ω) (fz ω) * segsOp (segs ω)) *ᵥ ψ) =
      (pauliErr (fx ω) (fz ω) * segsOp (segs ω)) *ᵥ (op true (X0 L) *ᵥ ψ) ∧
    op false (Zr L) *ᵥ ((pauliErr (fx ω) (fz ω) * segsOp (segs ω)) *ᵥ ψ) =
      (pauliErr (fx ω) (fz ω) * segsOp (segs ω)) *ᵥ (op false (Z0 L) *ᵥ ψ)
  /-- The failure event has a cluster witness of weight `β`. -/
  witnessed : Witnessed path (fun _ => p) region fails β

namespace RotationDecoder

variable {L T : ℕ} {Ω Loc : Type*} {path : Ω → Finset Loc} {p β : ℝ}

/-- **The Kraus operator of the rotated Hadamard on a patch**: embed the patch, run the noisy
rotation with its corrections, apply the transversal Hadamard, read the rotated patch. -/
noncomputable def op (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L) (ω : Ω) :
    Matrix (SurfaceQubit (L - 1) → F2) (SurfaceQubit (L - 1) → F2) ℂ :=
  E.Eout * (had (N L) * (pauliErr (D.fx ω) (D.fz ω) * segsOp (D.segs ω))) * E.Ein

/-- The transversal Hadamard takes a state of a stage with trivial signs to a state stabilized,
with trivial signs, by the generators of the stage with their types exchanged. -/
theorem stab_had_of_inStage {n : ℕ} {s : Stage n} {χ : (Fin n → F2) → ℂ}
    (h : InStage s 0 χ) (τ : Bool) : Stab (!τ) (s.gens τ) 0 (had n *ᵥ χ) := by
  intro j hj
  rw [mulVec_mulVec, ← had_mul_op, ← mulVec_mulVec, h τ j hj, mulVec_smul]
  rfl

/-- Without failure the corrected run takes the embedded code state to the rotated stage. -/
theorem stab_had_run (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L)
    (ω : Ω) (hω : ¬ D.fails ω) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) (τ : Bool) :
    Stab (!τ) ((stageRot L).gens τ) 0
      (had (N L) *ᵥ ((pauliErr (D.fx ω) (D.fz ω) * segsOp (D.segs ω)) *ᵥ (E.Ein *ᵥ ψ))) :=
  stab_had_of_inStage (D.frame ω hω _ (E.in_stage ψ hψ)).1 τ

/-- The gadget applied to a vector, as the readout of the Hadamard of the corrected run. -/
theorem op_mulVec (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L) (ω : Ω)
    (ψ : (SurfaceQubit (L - 1) → F2) → ℂ) :
    D.op E ω *ᵥ ψ = E.Eout *ᵥ (had (N L) *ᵥ
      ((pauliErr (D.fx ω) (D.fz ω) * segsOp (D.segs ω)) *ᵥ (E.Ein *ᵥ ψ))) := by
  simp only [op, mulVec_mulVec, Matrix.mul_assoc]

/-- Without failure the gadget preserves the code space. -/
theorem op_mem (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L) (ω : Ω)
    (hω : ¬ D.fails ω) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    D.op E ω *ᵥ ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace := by
  rw [op_mulVec]
  exact E.out_mem _ (D.stab_had_run E ω hω ψ hψ)

/-- Without failure the gadget takes `X̄` to `Z̄`. -/
theorem op_logX (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L) (ω : Ω)
    (hω : ¬ D.fails ω) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    D.op E ω *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ (D.op E ω *ᵥ ψ) := by
  rw [op_mulVec, op_mulVec, E.in_X ψ hψ, ← (D.frame ω hω _ (E.in_stage ψ hψ)).2.1,
    mulVec_mulVec _ (had (N L)), had_mul_op, ← mulVec_mulVec, Bool.not_true]
  exact E.out_X _ (D.stab_had_run E ω hω ψ hψ)

/-- Without failure the gadget takes `Z̄` to `X̄`. -/
theorem op_logZ (D : RotationDecoder L T Ω Loc path p β) (E : RotationEmbedding L) (ω : Ω)
    (hω : ¬ D.fails ω) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    D.op E ω *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ (D.op E ω *ᵥ ψ) := by
  rw [op_mulVec, op_mulVec, E.in_Z ψ hψ, ← (D.frame ω hω _ (E.in_stage ψ hψ)).2.2,
    mulVec_mulVec _ (had (N L)), had_mul_op, ← mulVec_mulVec, Bool.not_false]
  exact E.out_Z _ (D.stab_had_run E ω hω ψ hψ)

/-- **The rotated Hadamard of Fig. 17.24 as an instance of `RotatedHadamard`**, with the
physical Kraus operator `RotationDecoder.op`. -/
noncomputable def toRotatedHadamard (D : RotationDecoder L T Ω Loc path p β)
    (E : RotationEmbedding L) : RotatedHadamard Ω Loc path (L - 1) p β where
  op := D.op E
  fails := D.fails
  region := D.region
  mem ω hω ψ hψ := D.op_mem E ω hω ψ hψ
  logX ω hω ψ hψ := D.op_logX E ω hω ψ hψ
  logZ ω hω ψ hψ := D.op_logZ E ω hω ψ hψ
  witnessed := D.witnessed

end RotationDecoder

end SurfaceComputation
