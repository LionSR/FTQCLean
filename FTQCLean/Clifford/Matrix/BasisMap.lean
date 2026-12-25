/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group

/-!
# Permutation matrices of maps of bit strings

`Clifford.permMat f` maps the basis vector `|s⟩` to `|f s⟩`. For an involution `f` it is unitary
and Hermitian. Controlled-NOT gates, their transversal products and the Toffoli gate are of this
form. `Clifford.permMat_mul_toMatrix` computes the action of such a gate on Pauli matrices: if an
automorphism of the Pauli group maps `x` to `f x` and leaves the phase in normal form unchanged,
then conjugation by `permMat f` implements it.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a map `f` of bit strings: entry `1` at `(f s, s)` and `0` elsewhere. -/
def permMat (f : (ι → F2) → (ι → F2)) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = f s then 1 else 0

theorem permMat_mul_permMat (f g : (ι → F2) → (ι → F2)) :
    permMat f * permMat g = permMat (f ∘ g) := by
  ext s' s
  rw [Matrix.mul_apply, Finset.sum_eq_single (g s)]
  · simp [permMat]
  · intro u _ hu
    simp [permMat, hu]
  · simp

theorem diagonal_mul_permMat (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    Matrix.diagonal d * permMat f = Matrix.of fun s' s => if s' = f s then d s' else 0 := by
  ext s' s
  rw [Matrix.diagonal_mul]
  simp [permMat]

theorem permMat_mul_diagonal (d : (ι → F2) → ℂ) (f : (ι → F2) → (ι → F2)) :
    permMat f * Matrix.diagonal d = Matrix.of fun s' s => if s' = f s then d s else 0 := by
  ext s' s
  rw [Matrix.mul_diagonal]
  simp [permMat]

omit [DecidableEq ι] in
theorem permMat_id : permMat (id : (ι → F2) → (ι → F2)) = 1 := by
  ext s' s
  simp [permMat, Matrix.one_apply]

omit [DecidableEq ι] in
theorem permMat_conjTranspose_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : (permMat f)ᴴ = permMat f := by
  ext s' s
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply, apply_ite star, star_one,
    star_zero, eq_comm (a := s), hf.eq_iff]

theorem permMat_mul_self_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f * permMat f = 1 := by
  rw [permMat_mul_permMat, hf.comp_self, permMat_id]

theorem permMat_mul_diagonal_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) (d : (ι → F2) → ℂ) :
    permMat f * Matrix.diagonal d = Matrix.diagonal (d ∘ f) * permMat f := by
  rw [permMat_mul_diagonal, diagonal_mul_permMat]
  ext s' s
  simp only [Matrix.of_apply, Function.comp_apply]
  by_cases h : s' = f s
  · subst h
    simp [hf s]
  · simp [h]

theorem permMat_mem_unitaryGroup_of_involutive {f : (ι → F2) → (ι → F2)}
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    permMat_conjTranspose_of_involutive hf, permMat_mul_self_of_involutive hf]

theorem mul_permMat_apply (f : (ι → F2) → (ι → F2)) (M : Matrix (ι → F2) (ι → F2) ℂ)
    (t s : ι → F2) : (M * permMat f) t s = M t (f s) := by
  simp [Matrix.mul_apply, permMat]

theorem permMat_mulVec_apply {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (v : (ι → F2) → ℂ) (t : ι → F2) : (permMat f *ᵥ v) t = v (f t) := by
  simp [Matrix.mulVec, dotProduct, permMat, ← hf.eq_iff]

theorem permMat_mul_apply {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (M : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) : (permMat f * M) t s = M (f t) s :=
  permMat_mulVec_apply hf (fun u => M u s) t

/-- Let `φ` be an automorphism of the Pauli group that maps the `x` part by an involution `f` and
leaves the phase in normal form unchanged. Then the permutation matrix of `f` implements `φ`:
applying `φ` to the product of `P` and `X^s` shows that `f` is additive and that
`(φ P).z ⬝ᵥ f s = P.z ⬝ᵥ s`. -/
theorem permMat_mul_toMatrix {f : (ι → F2) → (ι → F2)} (hf : Function.Involutive f)
    (φ : PauliAut ι) (hx : ∀ P, (φ P).x = f P.x) (hphase : ∀ P, (φ P).phase = P.phase)
    (P : Pauli ι) : permMat f * toMatrix P = toMatrix (φ P) * permMat f := by
  ext t s
  have hmul : φ (P * ofX s) = φ P * φ (ofX s) := map_mul φ P (ofX s)
  have hs : (φ (ofX s)).x = f s := hx (ofX s)
  have hadd : f (P.x + s) = f P.x + f s := by
    rw [← hs, ← hx P, ← GenPauli.mul_x, ← hmul, hx]; rfl
  have hdot : (φ P).z ⬝ᵥ f s = P.z ⬝ᵥ s := by
    have h := congrArg GenPauli.phase hmul
    rw [hphase, GenPauli.mul_phase, GenPauli.mul_phase, hphase, hphase, hs, add_right_inj] at h
    exact (F2.toPhase_injective h).symm
  rw [permMat_mul_apply hf, mul_permMat_apply, toMatrix_apply, toMatrix_apply, hphase, hx, hdot,
    add_comm (f s), ← hadd, add_comm s]
  exact if_congr hf.eq_iff rfl rfl

end Clifford
