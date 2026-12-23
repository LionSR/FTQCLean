/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.JointSyndromeReset
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Fourier frames for a split syndrome coordinate

A square character table with distinct columns is normalized to a unitary.
A partial Fourier transform acts on the shift-syndrome coordinate while
leaving the logical and the diagonal-syndrome coordinates unchanged.
-/

namespace FTQCLean.AharonovBenOr.CharacterSyndromeFrame

open JointSyndromeReset
open scoped BigOperators Matrix Kronecker ComplexOrder

variable {T : Type*} [AddCommGroup T]

/-- A square set of distinct unit-modulus characters of the translation coordinate. -/
structure CharacterTable (T : Type*) [AddCommGroup T] where
  value : T → T → ℂ
  value_add : ∀ r s j, value (r + s) j = value r j * value s j
  value_unit : ∀ r j, star (value r j) * value r j = 1
  separates : ∀ {i j}, i ≠ j → ∃ r, value r i ≠ value r j

namespace CharacterTable

variable (C : CharacterTable T)

theorem value_ne_zero (r j : T) : C.value r j ≠ 0 := by
  intro h
  simpa [h] using C.value_unit r j

@[simp] theorem value_zero (j : T) : C.value 0 j = 1 := by
  have hm : 1 * C.value 0 j = C.value 0 j * C.value 0 j := by
    simpa only [one_mul, zero_add] using C.value_add 0 0 j
  exact (mul_right_cancel₀ (C.value_ne_zero 0 j) hm).symm

theorem overlap_add (r s i j : T) :
    star (C.value (r + s) i) * C.value (r + s) j =
      (star (C.value r i) * C.value r j) * (star (C.value s i) * C.value s j) := by
  simp only [C.value_add, star_mul]
  ring

theorem overlap_ne_one {i j r : T} (h : C.value r i ≠ C.value r j) :
    star (C.value r i) * C.value r j ≠ 1 := by
  intro h1
  have he : C.value r i * (star (C.value r i) * C.value r j) = C.value r j := by
    rw [← mul_assoc, mul_comm (C.value r i) (star (C.value r i)), C.value_unit, one_mul]
  rw [h1, mul_one] at he
  exact h he

variable [Fintype T] [DecidableEq T]

/-- Orthogonality uses translation of the finite sum by a distinguishing coordinate. -/
theorem overlap_sum (i j : T) :
    (∑ r : T, star (C.value r i) * C.value r j) =
      if i = j then (Fintype.card T : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    calc
      (∑ r : T, star (C.value r i) * C.value r i) = ∑ _r : T, (1 : ℂ) :=
        Finset.sum_congr rfl (fun r _ => C.value_unit r i)
      _ = _ := by simp
  · obtain ⟨d, hd⟩ := C.separates hij
    let f : T → ℂ := fun r => star (C.value r i) * C.value r j
    have hs : ∑ r : T, f r = f d * ∑ r : T, f r := by
      calc
        ∑ r : T, f r = ∑ r : T, f (d + r) :=
          (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun _ => rfl)).symm
        _ = ∑ r : T, f d * f r := by
          exact Finset.sum_congr rfl (fun r _ => C.overlap_add d r i j)
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [ite_eq_right hij]
    change (∑ r : T, f r) = 0
    by_contra hh
    have he : (1 : ℂ) * (∑ r : T, f r) = f d * (∑ r : T, f r) := by
      simpa only [one_mul] using hs
    exact C.overlap_ne_one hd (mul_right_cancel₀ hh he).symm

/-- Normalize by the inverse square root of the number of coordinates. -/
noncomputable def scale (T : Type*) [Fintype T] : ℂ :=
  ((Real.sqrt (Fintype.card T : ℝ))⁻¹ : ℝ)

theorem scale_norm (T : Type*) [Fintype T] [Nonempty T] :
    star (scale T) * scale T * (Fintype.card T : ℂ) = 1 := by
  have h : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn : Real.sqrt (Fintype.card T : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h)
  unfold scale
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  norm_cast
  field_simp
  exact (Real.sq_sqrt h.le).symm

/-- The columns use the positive character convention. -/
noncomputable def fourier : Matrix T T ℂ :=
  Matrix.of fun r j => scale T * C.value r j

theorem fourier_adjoint_mul : C.fourierᴴ * C.fourier = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, fourier, Matrix.of_apply, star_mul]
  calc
    ∑ r : T, (star (C.value r i) * star (scale T)) * (scale T * C.value r j) =
        ∑ r : T, (star (scale T) * scale T) * (star (C.value r i) * C.value r j) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (star (scale T) * scale T) * (if i = j then (Fintype.card T : ℂ) else 0) := by
      rw [← Finset.mul_sum, C.overlap_sum]
    _ = _ := by
      split
      · exact scale_norm T
      · exact mul_zero _

noncomputable def frame : OrthonormalFrame T where
  matrix := C.fourier
  adjoint_mul := C.fourier_adjoint_mul
  mul_adjoint := mul_eq_one_comm.mp C.fourier_adjoint_mul

omit [DecidableEq T] in
/-- Pullback by positive translation uses the positive phase convention. -/
theorem fourier_add (r d j : T) :
    C.fourier (r + d) j = C.value d j * C.fourier r j := by
  simp only [fourier, Matrix.of_apply, C.value_add]
  ring

omit [DecidableEq T] in
theorem fourier_active_shift (r d j : T) :
    C.fourier (r - d) j = C.value (-d) j * C.fourier r j := by
  simpa only [sub_eq_add_neg] using C.fourier_add r (-d) j

end CharacterTable

section Product

variable {L Z I : Type*} [Finite L] [Finite Z] [Fintype I]
  [DecidableEq L] [DecidableEq Z] [DecidableEq I] [Fintype T]
variable (e : L × (Z × T) ≃ I) (C : CharacterTable T)

private def flat : (L × Z) × T ≃ I :=
  (Equiv.prodAssoc L Z T).trans e

private theorem reindex_mul_eq_one {M : Type*} [Fintype M] [DecidableEq M]
    (q : M ≃ I) (A B : Matrix M M ℂ) (h : A * B = 1) :
    Matrix.reindex q q A * Matrix.reindex q q B = 1 := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ q
  change f A * f B = 1
  rw [← map_mul, h, map_one]

/-- Fourier-transform just the shift coordinate in the physical register. -/
noncomputable def partialFrame : OrthonormalFrame I := by
  classical
  let : Fintype L := Fintype.ofFinite L
  let : Fintype Z := Fintype.ofFinite Z
  let U : Matrix ((L × Z) × T) ((L × Z) × T) ℂ :=
    (1 : Matrix (L × Z) (L × Z) ℂ) ⊗ₖ C.fourier
  exact {
    matrix := Matrix.reindex (flat e) (flat e) U
    adjoint_mul := by
      rw [Matrix.conjTranspose_reindex]
      apply reindex_mul_eq_one
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, C.fourier_adjoint_mul,
        Matrix.one_kronecker_one]
    mul_adjoint := by
      rw [Matrix.conjTranspose_reindex]
      apply reindex_mul_eq_one
      dsimp only [U]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rw [show C.fourier * C.fourierᴴ = 1 from C.frame.mul_adjoint, Matrix.one_kronecker_one]
  }

theorem partialFrame_entry (i j : L) (a b : Z) (r s : T) :
    (partialFrame e C).matrix (e (i, a, r)) (e (j, b, s)) =
      if i = j ∧ a = b then C.fourier r s else 0 := by
  change (Matrix.reindex (flat e) (flat e)
    ((1 : Matrix (L × Z) (L × Z) ℂ) ⊗ₖ C.fourier))
    (flat e ((i, a), r)) (flat e ((j, b), s)) = _
  simp [Matrix.reindex_apply, Matrix.one_apply, Prod.mk.injEq]

/-- A shift-translated physical row retains logical and diagonal-report support. -/
theorem partialFrame_active_shift (i j : L) (a b : Z) (r s d : T) :
    (partialFrame e C).matrix (e (i, a, r - d)) (e (j, b, s)) =
      C.value (-d) s * (partialFrame e C).matrix (e (i, a, r)) (e (j, b, s)) := by
  rw [partialFrame_entry, partialFrame_entry, C.fourier_active_shift]
  split <;> simp

/-- Computational-basis observables of the diagonal report stay diagonal after
the partial Fourier transform, including projectors onto any one report. -/
theorem diagonal_intertwine (f : Z → ℂ) :
    Matrix.diagonal (fun p : I => f (e.symm p).2.1) * (partialFrame e C).matrix =
      (partialFrame e C).matrix * Matrix.diagonal (fun p : I => f (e.symm p).2.1) := by
  ext i j
  obtain ⟨⟨l, a, r⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨m, b, s⟩, rfl⟩ := e.surjective j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, partialFrame_entry]
  simp only [Equiv.symm_apply_apply]
  split
  · rename_i h
    rw [h.2, mul_comm]
  · simp

/-- The resulting frame supplies the all-outcomes two-reset range theorem,
with the same physical basis change on the data and identity on the reference. -/
theorem twoReset_codedRange {R : Type*} [Fintype L] [Fintype Z] [Fintype R] [DecidableEq R]
    (a : Z) (b : T) (ρ : Matrix (I × R) (I × R) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      ((partialFrame e C).onReference R).physicalReset (secondFrame
        (TotalSyndromeReset.withReference e)) b
        (((partialFrame e C).onReference R).physicalReset (firstFrame
          (TotalSyndromeReset.withReference e)) a ρ) =
        ((partialFrame e C).onReference R).fromCoordinates
          (TotalSyndromeReset.encode (TotalSyndromeReset.withReference e) (a, b) σ) :=
  (partialFrame e C).physical_jointReference e a b ρ hp ht

end Product
end FTQCLean.AharonovBenOr.CharacterSyndromeFrame
