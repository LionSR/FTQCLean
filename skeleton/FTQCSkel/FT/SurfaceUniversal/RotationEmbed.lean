/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.RotationInstance
import FTQCLean.FT.SurfaceUniversal.PatchSites

/-!
# The patch inside the register of the rotation

The instance `rotationEmbedding` of `SurfaceComputation.RotationEmbedding`. A state of the
patch `surfaceCode (L - 1)` is embedded in the register of the rotation of Fig. 17.24 with the
four ancilla patches in the common `+1` eigenstate of their checks: the amplitude of a word
`y` is the amplitude of its restriction to the data patch if the rest of `y` lies in the span
of the `X`-type generators of the initial stage that do not meet the data patch, and zero
otherwise (`rotEin`). After the rotation and the transversal Hadamard the rotated patch is read
back at the words that vanish outside it (`rotEout`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4 ("Hadamard and Lattice Surgery", Fig. 17.24).
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery CodeDeformation PatchRotation

/-- The restriction of a word on the register of the rotation to the data patch. -/
def resD (L : ℕ) (y : Fin (N L) → F2) : SurfaceQubit (L - 1) → F2 :=
  fun q => ∑ i, if patchSite L q = site L i then y i else 0

/-- The span of the `X`-type generators of the initial stage that vanish on the data patch:
the `X`-type stabilizers of the four ancilla patches. -/
def ancSpan (L : ℕ) : Submodule F2 (Fin (N L) → F2) :=
  Submodule.span F2 {g | g ∈ (stageD L).gens true ∧ resD L g = 0}

open Classical in
/-- **The embedding of the patch in the register of the rotation**, the four ancilla patches
in the uniform superposition of their `X`-type stabilizers. -/
noncomputable def rotEin (L : ℕ) : Matrix (Fin (N L) → F2) (SurfaceQubit (L - 1) → F2) ℂ :=
  fun y x => if resD L y = x ∧ y + padD L x ∈ ancSpan L then 1 else 0

/-- **The readout of the rotated patch**: the amplitudes at the words that vanish outside the
rotated patch. -/
def rotEout (L : ℕ) : Matrix (SurfaceQubit (L - 1) → F2) (Fin (N L) → F2) ℂ :=
  fun x y => if y = padR L x then 1 else 0

variable {L : ℕ}

-- SKEL unit=g17.su3_rot_embedding size=S route=patchSite_mem_gq, site_injective
/-- Restriction to the data patch is a left inverse of the padding by zeros. -/
theorem resD_padD (hL : 1 ≤ L) (x : SurfaceQubit (L - 1) → F2) : resD L (padD L x) = x := by
  sorry

open Classical in
-- SKEL unit=g17.su3_rot_embedding size=S route=the sum over x has the single term x = resD L y
/-- The amplitudes of an embedded state. -/
theorem rotEin_mulVec_apply (ψ : (SurfaceQubit (L - 1) → F2) → ℂ) (y : Fin (N L) → F2) :
    (rotEin L *ᵥ ψ) y = if y + padD L (resD L y) ∈ ancSpan L then ψ (resD L y) else 0 := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=S route=rotEin_mulVec_apply, resD_padD, zero is in the span
/-- The embedding keeps the amplitudes of the patch: it is injective. -/
theorem rotEin_mulVec_padD (hL : 1 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (x : SurfaceQubit (L - 1) → F2) : (rotEin L *ᵥ ψ) (padD L x) = ψ x := by
  sorry

/-- The amplitudes read from the rotated patch. -/
theorem rotEout_mulVec_apply (φ : (Fin (N L) → F2) → ℂ) (x : SurfaceQubit (L - 1) → F2) :
    (rotEout L *ᵥ φ) x = φ (padR L x) := by
  simp [rotEout, Matrix.mulVec, dotProduct]

-- SKEL unit=g17.su3_rot_embedding size=L route=mem_gensOf, a check lies in patchD or off it
/-- Code states embed as states of the initial stage with trivial signs. -/
theorem rotEin_inStage (hL : 2 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    InStage (stageD L) 0 (rotEin L *ᵥ ψ) := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=S route=padD_logical, op true is a translation of words
/-- `X̄` of the patch is `X̄_D`. -/
theorem rotEin_X (hL : 2 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ) :
    rotEin L *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ ψ) =
      op true (X0 L) *ᵥ (rotEin L *ᵥ ψ) := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=M route=padD_logical, ofZ_mulVec_eq, zLeft_add_zRight_mem
/-- `Z̄` of the patch is `Z̄_D`. -/
theorem rotEin_Z (hL : 2 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    rotEin L *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ ψ) =
      op false (Z0 L) *ᵥ (rotEin L *ᵥ ψ) := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=L route=padR_hgpHX, padR_hgpHZ are generators of split4
/-- A state stabilized by the Hadamard images of the generators of the rotated stage, with
trivial signs, is read out as a code state. -/
theorem rotEout_mem (hL : 2 ≤ L) (φ : (Fin (N L) → F2) → ℂ)
    (hφ : ∀ τ, Stab (!τ) ((stageRot L).gens τ) 0 φ) :
    rotEout L *ᵥ φ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=M route=padR_logical, rotEout_mem, ofZ_mulVec_eq
/-- The Hadamard image of `X̄_rot` is `Z̄` of the patch. -/
theorem rotEout_X (hL : 2 ≤ L) (φ : (Fin (N L) → F2) → ℂ)
    (hφ : ∀ τ, Stab (!τ) ((stageRot L).gens τ) 0 φ) :
    rotEout L *ᵥ (op false (Xr L) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ (rotEout L *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su3_rot_embedding size=S route=padR_logical, op true is a translation of words
/-- The Hadamard image of `Z̄_rot` is `X̄` of the patch. -/
theorem rotEout_Z (hL : 2 ≤ L) (φ : (Fin (N L) → F2) → ℂ) :
    rotEout L *ᵥ (op true (Zr L) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ (rotEout L *ᵥ φ) := by
  sorry

/-- **The patch inside the register of the rotation** (the instance of `RotationEmbedding`),
for every `L ≥ 2`. -/
noncomputable def rotationEmbedding (hL : 2 ≤ L) : RotationEmbedding L where
  Ein := rotEin L
  Eout := rotEout L
  in_stage ψ hψ := rotEin_inStage hL ψ hψ
  in_X ψ _ := rotEin_X hL ψ
  in_Z ψ hψ := rotEin_Z hL ψ hψ
  out_mem φ hφ := rotEout_mem hL φ hφ
  out_X φ hφ := rotEout_X hL φ hφ
  out_Z φ _ := rotEout_Z hL φ

end SurfaceComputation
