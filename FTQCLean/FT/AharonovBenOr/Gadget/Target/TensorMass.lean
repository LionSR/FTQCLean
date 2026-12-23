/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CutCalculus

/-!
# Lifting a cut through register layouts

Both orientations of the tensor product are needed in the four-word
head. The untouched tensor factors may themselves be isometries.
-/

open Matrix Finset
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryMass

open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {J X Y Z : Type} [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

theorem MatrixTP.layout {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    {M : J → Matrix Y X ℂ} (h : MatrixTP M) (e : X' ≃ X) (f : Y' ≃ Y) :
    MatrixTP (fun j => (M j).submatrix f e) :=
  KrausFamily.IsTP.reindex (K := KrausFamily.mk J M) h e f

theorem MatrixTP.right [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Z ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => M j ⊗ₖ U) := by
  change ∑ j, (M j ⊗ₖ U)ᴴ * (M j ⊗ₖ U) = 1
  change ∑ j, (M j)ᴴ * M j = 1 at h
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
  refine Eq.trans ?_ (Matrix.one_kronecker_one (α := ℂ) (m := X) (n := Z))
  conv_rhs => rw [← h]
  ext ⟨x, i⟩ ⟨y, k⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

theorem MatrixTP.left [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Z ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => U ⊗ₖ M j) := by
  change ∑ j, (U ⊗ₖ M j)ᴴ * (U ⊗ₖ M j) = 1
  change ∑ j, (M j)ᴴ * M j = 1 at h
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
  refine Eq.trans ?_ (Matrix.one_kronecker_one (α := ℂ) (m := Z) (n := X))
  conv_rhs => rw [← h]
  ext ⟨i, x⟩ ⟨k, y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

omit [Fintype Z] in
theorem MatrixTP.lift [Finite Z] [DecidableEq Z] {M : J → Matrix Y X ℂ}
    {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    (h : MatrixTP M) (e : X' ≃ X × Z) (f : Y' ≃ Y × Z) :
    MatrixTP (fun j => FactoryProbes.lift (M j) e f) := by
  let _ := Fintype.ofFinite Z
  have ho : (1 : Matrix Z Z ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  exact (h.right ho).layout e f

theorem MatrixTP.update {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (U : I → Matrix X X ℂ)
    (hU : ∀ l, U l ∈ Matrix.unitaryGroup X ℂ) :
    MatrixTP (fun j => Matrix.piKronecker (Function.update U i (M j))) := by
  refine (h.lane i U hU).congr ?_
  intro j
  congr 1
  funext l
  by_cases hl : l = i <;> simp [hl]

theorem MatrixTP.region {I : Type} [Fintype I] [DecidableEq I] (S : Finset I)
    {M : J → Matrix (S → X) (S → X) ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => ManyBody.place (X := fun _ : I => X) S (M j)) :=
  h.lift (ManyBody.cutEquiv (fun _ : I => X) S) (ManyBody.cutEquiv (fun _ : I => X) S)

theorem MatrixTP.ports {I : Type} [Fintype I] [DecidableEq I] (S : Finset I)
    {M : J → Matrix (S → X) (S → X) ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => Matrix.placeOn (X := fun _ : I => X) S (M j)) :=
  h.lift (Register.cut (fun _ : I => X) S) (Register.cut (fun _ : I => X) S)

end

end FTQCLean.AharonovBenOr.FactoryMass
