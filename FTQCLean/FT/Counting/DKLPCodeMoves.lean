/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates

/-!
# The local moves that change the triangulation of a surface code

Dennis, Kitaev, Landahl and Preskill, arXiv:quant-ph/0110143, §8.3 ("Encoding of unknown
states", Figure 13 and the circuits of Figure 14): a surface code is enlarged by adding one link
at a time. Adding a plaquette (splitting a plaquette by a new link `0` between the links `1` and
`2`) introduces the plaquette check `Z₁ Z₂ Z₀` and replaces `X₁ → X₁ X₀`, `X₂ → X₂ X₀` in the
site checks. It is done by preparing the new qubit in the `Z₀ = 1` eigenstate and applying two
controlled-NOTs with the new qubit as target. Adding a site is the same with `X` and `Z`
exchanged: `X₁ X₂ X₀` and `Z₁ → Z₁ Z₀`, `Z₂ → Z₂ Z₀`, by two controlled-NOTs with the new qubit as
control, from the `X₀ = 1` eigenstate.

* `mulVec_eq_of_conj`: **the generic statement.** If `U A = B U` and `A ψ = ψ`, then
  `B (U ψ) = U ψ`: a conjugation carries every stabilizer of the input to a stabilizer of the
  output.
* `plaquetteMove_mul_toMatrix`, `siteMove_mul_toMatrix`: the two circuits conjugate the matrix of
  every Pauli operator to the matrix of its image under two applications of
  `PauliAut.cnot` (instances of `Clifford.cnot_mul_toMatrix`).
* `plaquetteMove_Z_new`, `plaquetteMove_X_left`, `plaquetteMove_X_right`,
  `siteMove_X_new`, `siteMove_Z_left`, `siteMove_Z_right`: the images printed in DKLP §8.3.
* `plaquetteMove_stabilizes`, `siteMove_stabilizes`: the prepared qubit becomes the new check,
  and every old stabilizer `P` becomes its image.
-/

namespace DKLPGadgets

open Clifford Matrix Pauli

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Conjugation carries stabilizers.** If `U A = B U` and `A ψ = ψ`, then `B (U ψ) = U ψ`. -/
theorem mulVec_eq_of_conj {n : Type*} [Fintype n] {U A B : Matrix n n ℂ} (hU : U * A = B * U)
    {ψ : n → ℂ} (hψ : A *ᵥ ψ = ψ) : B *ᵥ (U *ᵥ ψ) = U *ᵥ ψ := by
  rw [mulVec_mulVec, ← hU, ← mulVec_mulVec, hψ]

/-- The plaquette move: controlled-NOTs from the links `a` and `b` onto the new link `o`
(DKLP §8.3, Figure 14 with qubit `0` as target). -/
def plaquetteMove (a b o : ι) : Matrix (ι → F2) (ι → F2) ℂ := cnot b o * cnot a o

/-- The site move: controlled-NOTs from the new link `o` onto the links `a` and `b`
(DKLP §8.3, Figure 14 with qubit `0` as control). -/
def siteMove (a b o : ι) : Matrix (ι → F2) (ι → F2) ℂ := cnot o b * cnot o a

/-- The plaquette move conjugates `P` to its image under the two controlled-NOTs. -/
theorem plaquetteMove_mul_toMatrix {a b o : ι} (ha : a ≠ o) (hb : b ≠ o) (P : Pauli ι) :
    plaquetteMove a b o * toMatrix P =
      toMatrix (PauliAut.cnot b o hb (PauliAut.cnot a o ha P)) * plaquetteMove a b o := by
  rw [plaquetteMove, Matrix.mul_assoc, cnot_mul_toMatrix a o ha, ← Matrix.mul_assoc,
    cnot_mul_toMatrix b o hb, Matrix.mul_assoc]

/-- The site move conjugates `P` to its image under the two controlled-NOTs. -/
theorem siteMove_mul_toMatrix {a b o : ι} (ha : o ≠ a) (hb : o ≠ b) (P : Pauli ι) :
    siteMove a b o * toMatrix P =
      toMatrix (PauliAut.cnot o b hb (PauliAut.cnot o a ha P)) * siteMove a b o := by
  rw [siteMove, Matrix.mul_assoc, cnot_mul_toMatrix o a ha, ← Matrix.mul_assoc,
    cnot_mul_toMatrix o b hb, Matrix.mul_assoc]

/-- `Z₀ ↦ Z₁ Z₂ Z₀`: the prepared qubit becomes the new plaquette check (DKLP §8.3). -/
theorem plaquetteMove_Z_new {a b o : ι} (ha : a ≠ o) (hb : b ≠ o) :
    PauliAut.cnot b o hb (PauliAut.cnot a o ha (Z o)) = Z a * (Z b * Z o) := by
  rw [PauliAut.cnot_Z_target, map_mul, PauliAut.cnot_Z_target,
    PauliAut.cnot_apply_of_eq_zero b o hb (by simp) (by simp [Ne.symm ha])]

/-- `X₁ ↦ X₁ X₀` (DKLP §8.3, eq. site_change). -/
theorem plaquetteMove_X_left {a b o : ι} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) :
    PauliAut.cnot b o hb (PauliAut.cnot a o ha (X a)) = X a * X o := by
  rw [PauliAut.cnot_X_control, map_mul, PauliAut.cnot_X_target,
    PauliAut.cnot_apply_of_eq_zero b o hb (by simp [Ne.symm hab]) (by simp)]

/-- `X₂ ↦ X₂ X₀` (DKLP §8.3, eq. site_change). -/
theorem plaquetteMove_X_right {a b o : ι} (ha : a ≠ o) (hb : b ≠ o) (hab : a ≠ b) :
    PauliAut.cnot b o hb (PauliAut.cnot a o ha (X b)) = X b * X o := by
  rw [PauliAut.cnot_apply_of_eq_zero a o ha (by simp [hab]) (by simp),
    PauliAut.cnot_X_control]

/-- `X₀ ↦ X₁ X₂ X₀`: the prepared qubit becomes the new site check (DKLP §8.3). -/
theorem siteMove_X_new {a b o : ι} (ha : o ≠ a) (hb : o ≠ b) :
    PauliAut.cnot o b hb (PauliAut.cnot o a ha (X o)) = X o * X b * X a := by
  rw [PauliAut.cnot_X_control, map_mul, PauliAut.cnot_X_control,
    PauliAut.cnot_apply_of_eq_zero o b hb (by simp [ha]) (by simp)]

/-- `Z₁ ↦ Z₁ Z₀` (DKLP §8.3, eq. plaq_change). -/
theorem siteMove_Z_left {a b o : ι} (ha : o ≠ a) (hb : o ≠ b) (hab : a ≠ b) :
    PauliAut.cnot o b hb (PauliAut.cnot o a ha (Z a)) = Z o * Z a := by
  rw [PauliAut.cnot_Z_target, map_mul, PauliAut.cnot_Z_control,
    PauliAut.cnot_apply_of_eq_zero o b hb (by simp) (by simp [Ne.symm hab])]

/-- `Z₂ ↦ Z₂ Z₀` (DKLP §8.3, eq. plaq_change). -/
theorem siteMove_Z_right {a b o : ι} (ha : o ≠ a) (hb : o ≠ b) (hab : a ≠ b) :
    PauliAut.cnot o b hb (PauliAut.cnot o a ha (Z b)) = Z o * Z b := by
  rw [PauliAut.cnot_apply_of_eq_zero o a ha (by simp) (by simp [hab]),
    PauliAut.cnot_Z_target]

/-- **The plaquette move prepares the new code** (DKLP §8.3). If the new qubit is in the
`Z₀ = 1` eigenstate, after the move the state satisfies the new plaquette check `Z₁ Z₂ Z₀`;
every old stabilizer `P` of the input becomes the stabilizer `φ P` of the output, with `φ` the
two controlled-NOTs (so `X₁ → X₁ X₀`, `X₂ → X₂ X₀` in the site checks). -/
theorem plaquetteMove_stabilizes {a b o : ι} (ha : a ≠ o) (hb : b ≠ o) {ψ : (ι → F2) → ℂ}
    (hψ : toMatrix (Z o) *ᵥ ψ = ψ) :
    toMatrix (Z a * (Z b * Z o)) *ᵥ (plaquetteMove a b o *ᵥ ψ) = plaquetteMove a b o *ᵥ ψ ∧
      ∀ P : Pauli ι, toMatrix P *ᵥ ψ = ψ →
        toMatrix (PauliAut.cnot b o hb (PauliAut.cnot a o ha P)) *ᵥ (plaquetteMove a b o *ᵥ ψ) =
          plaquetteMove a b o *ᵥ ψ := by
  refine ⟨?_, fun P hP => mulVec_eq_of_conj (plaquetteMove_mul_toMatrix ha hb P) hP⟩
  rw [← plaquetteMove_Z_new ha hb]
  exact mulVec_eq_of_conj (plaquetteMove_mul_toMatrix ha hb _) hψ

/-- **The site move prepares the new code** (DKLP §8.3). If the new qubit is in the `X₀ = 1`
eigenstate, after the move the state satisfies the new site check `X₀ X₂ X₁`; every old
stabilizer `P` becomes `φ P` (so `Z₁ → Z₀ Z₁`, `Z₂ → Z₀ Z₂` in the plaquette checks). -/
theorem siteMove_stabilizes {a b o : ι} (ha : o ≠ a) (hb : o ≠ b) {ψ : (ι → F2) → ℂ}
    (hψ : toMatrix (X o) *ᵥ ψ = ψ) :
    toMatrix (X o * X b * X a) *ᵥ (siteMove a b o *ᵥ ψ) = siteMove a b o *ᵥ ψ ∧
      ∀ P : Pauli ι, toMatrix P *ᵥ ψ = ψ →
        toMatrix (PauliAut.cnot o b hb (PauliAut.cnot o a ha P)) *ᵥ (siteMove a b o *ᵥ ψ) =
          siteMove a b o *ᵥ ψ := by
  refine ⟨?_, fun P hP => mulVec_eq_of_conj (siteMove_mul_toMatrix ha hb P) hP⟩
  rw [← siteMove_X_new ha hb]
  exact mulVec_eq_of_conj (siteMove_mul_toMatrix ha hb _) hψ

end DKLPGadgets
