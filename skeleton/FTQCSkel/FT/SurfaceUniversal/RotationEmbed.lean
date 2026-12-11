/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.RotationInstance
import FTQCLean.FT.SurfaceUniversal.PatchSites
import FTQCLean.FT.PatchRotationStages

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

/-- Every qubit site of the register is the site of a qubit. -/
theorem exists_site_eq {p : Site} (hp : p ∈ gq L) : ∃ i, site L i = p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  exact ⟨⟨i, hi⟩, rfl⟩

/-- A sum over the qubits of the register picking the qubit at a given site. -/
theorem sum_ite_site_eq {p : Site} {i : Fin (N L)} (hi : site L i = p) (g : Fin (N L) → F2) :
    ∑ j, (if p = site L j then g j else 0) = g i := by
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun (h : p = site L j) =>
    hj (site_injective L (h.symm.trans hi.symm))) (by simp), ite_eq_left hi.symm]

/-- A sum over the qubits of the patch picking the qubit with a given site, for an injective
placement of the qubits. -/
theorem sum_ite_eq_site {f : SurfaceQubit (L - 1) → Site} (hf : Function.Injective f)
    {q : SurfaceQubit (L - 1)} {i : Fin (N L)} (hi : site L i = f q)
    (u : SurfaceQubit (L - 1) → F2) :
    ∑ q', (if f q' = site L i then u q' else 0) = u q := by
  rw [Finset.sum_eq_single q (fun q' _ hq' => ite_eq_right fun h => hq' (hf (h.trans hi)))
    (by simp), ite_eq_left hi.symm]

/-- The pairing of a word padded along a placement of the qubits with a word on the register
is the pairing with the restriction along that placement. -/
theorem pad_dotProduct (f : SurfaceQubit (L - 1) → Site) (u : SurfaceQubit (L - 1) → F2)
    (y : Fin (N L) → F2) :
    (fun i => ∑ q, if f q = site L i then u q else 0) ⬝ᵥ y =
      u ⬝ᵥ fun q => ∑ i, if f q = site L i then y i else 0 := by
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  exact Finset.sum_comm

/-- Padding on the data patch is additive. -/
theorem padD_add (u v : SurfaceQubit (L - 1) → F2) : padD L (u + v) = padD L u + padD L v := by
  funext i
  simp only [padD, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- Padding on the rotated patch is additive. -/
theorem padR_add (u v : SurfaceQubit (L - 1) → F2) : padR L (u + v) = padR L u + padR L v := by
  funext i
  simp only [padR, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- Restriction to the data patch is additive. -/
theorem resD_add (y z : Fin (N L) → F2) : resD L (y + z) = resD L y + resD L z := by
  funext q
  simp only [resD, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The pairing of a word padded on the data patch with a word of the register. -/
theorem padD_dotProduct (u : SurfaceQubit (L - 1) → F2) (y : Fin (N L) → F2) :
    padD L u ⬝ᵥ y = u ⬝ᵥ resD L y :=
  pad_dotProduct (patchSite L) u y

/-- Padding on the rotated patch preserves the pairing of words. -/
theorem padR_dotProduct_padR (hL : 1 ≤ L) (u x : SurfaceQubit (L - 1) → F2) :
    padR L u ⬝ᵥ padR L x = u ⬝ᵥ x := by
  refine (pad_dotProduct (rotSite L) u (padR L x)).trans (congrArg _ (funext fun q => ?_))
  obtain ⟨i, hi⟩ := exists_site_eq (patchSite_mem_gq hL q).2
  rw [sum_ite_site_eq hi, padR, sum_ite_eq_site (rotSite_injective L) hi]

/-- Two words of the register agree after adding a padded word twice. -/
theorem add_add_add_self (y r p : Fin (N L) → F2) : y + p + (r + p) = y + r := by
  rw [add_add_add_comm, F2.vec_add_self, add_zero]

/-- Restriction to the data patch is a left inverse of the padding by zeros. -/
theorem resD_padD (hL : 1 ≤ L) (x : SurfaceQubit (L - 1) → F2) : resD L (padD L x) = x := by
  funext q
  obtain ⟨i, hi⟩ := exists_site_eq (patchSite_mem_gq hL q).1
  rw [resD, sum_ite_site_eq hi, padD, sum_ite_eq_site (patchSite_injective L) hi]

open Classical in
/-- The amplitudes of an embedded state. -/
theorem rotEin_mulVec_apply (ψ : (SurfaceQubit (L - 1) → F2) → ℂ) (y : Fin (N L) → F2) :
    (rotEin L *ᵥ ψ) y = if y + padD L (resD L y) ∈ ancSpan L then ψ (resD L y) else 0 := by
  simp only [mulVec, dotProduct, rotEin]
  rw [Finset.sum_eq_single (resD L y)]
  · by_cases h : y + padD L (resD L y) ∈ ancSpan L <;> simp [h]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- The embedding keeps the amplitudes of the patch: it is injective. -/
theorem rotEin_mulVec_padD (hL : 1 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (x : SurfaceQubit (L - 1) → F2) : (rotEin L *ᵥ ψ) (padD L x) = ψ x := by
  rw [rotEin_mulVec_apply, resD_padD hL, F2.vec_add_self, ite_eq_left (zero_mem _)]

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

/-- `X̄` of the patch is `X̄_D`. -/
theorem rotEin_X (hL : 2 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ) :
    rotEin L *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ ψ) =
      op true (X0 L) *ᵥ (rotEin L *ᵥ ψ) := by
  have h1 : 1 ≤ L := by omega
  funext y
  change _ = (Pauli.toMatrix (Pauli.ofX (X0 L)) *ᵥ _) y
  simp only [rotEin_mulVec_apply, SurfaceUniversal.toMatrix_ofX_mulVec_apply]
  rw [← (padD_logical h1).1, resD_add, resD_padD h1, padD_add, add_add_add_self]

/-- `Z̄` of the patch is `Z̄_D`. -/
theorem rotEin_Z (hL : 2 ≤ L) (ψ : (SurfaceQubit (L - 1) → F2) → ℂ)
    (hψ : ψ ∈ (surfaceCode (L - 1)).toStabCode.codeSpace) :
    rotEin L *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight (L - 1))) *ᵥ ψ) =
      op false (Z0 L) *ᵥ (rotEin L *ᵥ ψ) := by
  have h1 : 1 ≤ L := by omega
  rw [← SurfaceUniversal.ofZ_mulVec_eq hψ (SurfaceUniversal.zLeft_add_zRight_mem (L - 1))]
  funext y
  change _ = (Pauli.toMatrix (Pauli.ofZ (Z0 L)) *ᵥ _) y
  simp only [rotEin_mulVec_apply, SurfaceUniversal.toMatrix_ofZ_mulVec_apply]
  rw [← (padD_logical h1).2, padD_dotProduct]
  split_ifs <;> simp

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

/-- The Hadamard image of `Z̄_rot` is `X̄` of the patch. -/
theorem rotEout_Z (hL : 2 ≤ L) (φ : (Fin (N L) → F2) → ℂ) :
    rotEout L *ᵥ (op true (Zr L) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog (L - 1))) *ᵥ (rotEout L *ᵥ φ) := by
  have h1 : 1 ≤ L := by omega
  funext x
  rw [rotEout_mulVec_apply, SurfaceUniversal.toMatrix_ofX_mulVec_apply, rotEout_mulVec_apply,
    padR_add, (padR_logical h1).2]
  exact SurfaceUniversal.toMatrix_ofX_mulVec_apply _ _ _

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
