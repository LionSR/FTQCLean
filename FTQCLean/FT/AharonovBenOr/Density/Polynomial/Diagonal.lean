/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Projection

/-!
# A nonconstant diagonal direction

A conjugated pair has a nonzero chosen diagonal entry and zero
trace. Removing its off-diagonal part leaves at least two distinct
values on the diagonal.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

variable {F : Matrix.unitaryGroup N ℂ}

theorem sandwich_single (T : Mat) (i j : N) (z : ℂ) (a : N) :
    (T * Matrix.single i j z * Tᴴ) a a = T a i * z * star (T a j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply]
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  simp

theorem sandwich_edge (T : Mat) (i j : N) (z : ℂ) (a : N) :
    (T * edge i j z * Tᴴ) a a =
      T a i * z * star (T a j) - star (T a i * z * star (T a j)) := by
  rw [edge, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, sandwich_single, sandwich_single,
    star_mul, star_star, star_mul, mul_assoc (T a j)]

theorem trace_edge (F : Un) (h : i ≠ j) (z : ℂ) :
    ((F : Mat) * edge i j z * (F : Mat)ᴴ).trace = 0 := by
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_self' F.property, Matrix.one_mul,
    edge, Matrix.trace_sub, Matrix.trace_single_eq_of_ne _ _ _ h,
    Matrix.trace_single_eq_of_ne _ _ _ h.symm, sub_zero]

theorem AllEdges.varies (he : AllEdges K) (hf : F ∈ K) (hm : Mixes F) :
    ∃ d : N → ℂ, diagonal d ∈ lieAlgebra K ∧ ∃ a b, d a ≠ d b := by
  obtain ⟨a, i, j, hij, hi, hj⟩ := hm
  let : Nonempty N := ⟨a⟩
  let w := (F : Mat) a i * star ((F : Mat) a j)
  let z := Complex.I / w
  let X := (F : Mat) * edge i j z * (F : Mat)ᴴ
  have hw : w ≠ 0 := mul_ne_zero hi (star_ne_zero.mpr hj)
  have h₁ : (F : Mat) a i * z * star ((F : Mat) a j) = Complex.I := by
    rw [mul_comm _ z, mul_assoc]
    exact div_mul_cancel₀ _ hw
  have h₂ : X a a ≠ 0 := by
    unfold X
    rw [sandwich_edge, h₁]
    intro hc
    have hc' := congrArg Complex.im hc
    norm_num at hc'
  have hx : X ∈ lieAlgebra K := conj_mem_lieAlgebra (K.le_topologicalClosure hf) (he i j hij z)
  exact ⟨X.diag, he.diag hx, a, trace_varies (trace_edge F hij z) h₂⟩

end

end FTQCLean.AharonovBenOr.PolynomialDensity
