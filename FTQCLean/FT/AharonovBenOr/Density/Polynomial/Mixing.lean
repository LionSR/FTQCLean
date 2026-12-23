/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Changes

/-!
# Producing an off-diagonal tangent direction

If the traceless tangent is diagonal, two of its entries differ.
Conjugating after a permutation that aligns these entries with
a mixing row cannot leave the matrix diagonal.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def Off (X : Mat) : Prop := ∃ i j, i ≠ j ∧ X i j ≠ 0

variable {X : Matrix N N ℂ}

omit [Fintype N] in
theorem diagonal_of (h : ¬ Off X) : X = diagonal (fun i => X i i) := by
  ext i j
  by_cases he : i = j
  · subst j
    exact (diagonal_apply_eq _ _).symm
  rw [diagonal_apply_ne _ he]
  exact by_contra fun hn => h ⟨i, j, he, hn⟩

omit [DecidableEq N] in
theorem trace_varies [Nonempty N] (ht : X.trace = 0) {a : N} (ha : X a a ≠ 0) :
    ∃ b, X a a ≠ X b b := by
  by_contra! he
  apply ha
  have eq : X.trace = Fintype.card N • X a a := by
    rw [Matrix.trace, show X.diag = fun _ => X a a from funext fun i => (he i).symm,
      Finset.sum_const, Finset.card_univ]
  rw [eq, nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

theorem mixes_entry {F : Un} {Y : Mat} (hx : ¬ Off X) (hy : ¬ Off Y)
    (he : Y * (F : Mat) = (F : Mat) * X) (hij : (F : Mat) i j ≠ 0) :
    Y i i = X j j := by
  conv at he => lhs; lhs; rw [diagonal_of hy]
  conv at he => rhs; rhs; rw [diagonal_of hx]
  have h := congrArg (fun Z : Mat => Z i j) he
  change (diagonal (fun i => Y i i) * (F : Mat)) i j =
    ((F : Mat) * diagonal (fun i => X i i)) i j at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h
  exact mul_left_cancel₀ hij h

theorem offdiag [Nonempty N] (hp : AllPerm K) {F : Un} (hf : F ∈ K) (hm : Mixes F)
    (hx : X ∈ lieAlgebra K) (hn : X ≠ 0) (ht : X.trace = 0) :
    ∃ Y ∈ lieAlgebra K, Off Y := by
  by_cases h : Off X
  · exact ⟨X, hx, h⟩
  obtain ⟨a, ha⟩ : ∃ a, X a a ≠ 0 := by
    by_contra! he
    apply hn
    rw [diagonal_of h, show (fun i => X i i) = (fun _ => 0) from funext he, Matrix.diagonal_zero]
  obtain ⟨b, hb⟩ := trace_varies ht ha
  have hab : a ≠ b := by rintro rfl; exact hb rfl
  obtain ⟨r, i, j, hij, hi, hj⟩ := hm
  obtain ⟨e, ei, ej⟩ := ordered_pair hij hab
  let D := (permutation e.symm : Mat) * X * (permutation e.symm : Mat)ᴴ
  have hd : D ∈ lieAlgebra K := conj_mem_lieAlgebra (K.le_topologicalClosure (hp _)) hx
  by_cases he : Off D
  · exact ⟨D, hd, he⟩
  let Y := (F : Mat) * D * (F : Mat)ᴴ
  refine ⟨Y, conj_mem_lieAlgebra (K.le_topologicalClosure hf) hd, ?_⟩
  by_contra hy
  have hf' : Y * (F : Mat) = (F : Mat) * D := by
    unfold Y
    rw [Matrix.mul_assoc _ (F : Mat)ᴴ,
      conjTranspose_mul_self' F.property, Matrix.mul_one]
  have hh : D i i = D j j := (mixes_entry he hy hf' hi).symm.trans (mixes_entry he hy hf' hj)
  simp only [D, permute_entry, Equiv.symm_symm, ei, ej] at hh
  exact hb hh

end

end FTQCLean.AharonovBenOr.PolynomialDensity
