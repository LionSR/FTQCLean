/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Coupling

/-!
# Two real directions for every pair of basis states

A nonreal root of unity is sufficient. Its action rotates the
chosen nonzero coefficient off its original real line. The real
linear structure of the tangent space supplies all coefficients.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

variable {z w : ℂ}

theorem real_coordinates (hz : z.im ≠ 0) (hw : w ≠ 0) (v : ℂ) :
    ∃ x y : ℝ, v = x • w + y • (z * w) := by
  let t := v / w
  let y := t.im / z.im
  let x := t.re - y * z.re
  have he : t = (x : ℂ) + (y : ℂ) * z := by
    apply Complex.ext
    · simp [x]
    simp [y, hz]
  refine ⟨x, y, ?_⟩
  calc
    _ = t * w := (div_mul_cancel₀ _ hw).symm
    _ = _ := by rw [he, add_mul, mul_assoc, Complex.real_smul, Complex.real_smul]

omit [Fintype N] in
theorem edge_linear (i j : N) (x y : ℝ) (w v : ℂ) :
    edge i j (x • w + y • v) = x • edge i j w + y • edge i j v := by
  simp only [edge, star_add, star_smul, star_trivial, Matrix.single_add, smul_sub,
    Matrix.smul_single]
  abel

theorem rotate (h : a ≠ b) (hu : ‖z‖ = 1) (w : ℂ) :
    (axis a z hu : Mat) * edge a b w * (axis a z hu : Mat)ᴴ = edge a b (z * w) := by
  ext i j
  rw [axis_entry]
  by_cases h₁ : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [edge, mark, h.symm]
  by_cases h₂ : b = i ∧ a = j
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [edge, mark, h, h.symm, mul_comm]
  simp [edge, h₁, h₂]

theorem move_edge (e : Equiv.Perm N) (a b : N) (w : ℂ) :
    (permutation e : Mat) * edge a b w * (permutation e : Mat)ᴴ = edge (e a) (e b) w := by
  ext i j
  rw [permute_entry]
  simp only [edge, Matrix.sub_apply, Matrix.single_apply, Equiv.eq_symm_apply]

def AllEdges (K : Subgroup Un) : Prop :=
  ∀ i j, i ≠ j → ∀ w : ℂ, edge i j w ∈ lieAlgebra K

theorem generate_edges (hp : AllPerm K) (hr : Root K) {X : Mat}
    (hx : X ∈ lieAlgebra K) (ho : Off X) : AllEdges K := by
  obtain ⟨z, hz, him, hu⟩ := hr
  obtain ⟨a, b, hab, h⟩ := ho
  let w := (z - 1) * (star z - 1) * X a b
  have h₀ : z - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at him)
  have h₁ : star z - 1 ≠ 0 := by simpa using (star_ne_zero.mpr h₀)
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero h₀ h₁) h
  have he : edge a b w ∈ lieAlgebra K := twice_mem hab hz hu hx
  have hu' := conj_mem_lieAlgebra (K.le_topologicalClosure (hu a)) he
  rw [rotate hab] at hu'
  intro i j hij v
  obtain ⟨e, rfl, rfl⟩ := ordered_pair hab hij
  rw [← move_edge]
  apply conj_mem_lieAlgebra (K.le_topologicalClosure (hp e))
  obtain ⟨x, y, rfl⟩ := real_coordinates him hw v
  rw [edge_linear]
  exact (lieAlgebra K).add_mem ((lieAlgebra K).smul_mem _ he) ((lieAlgebra K).smul_mem _ hu')

end

end FTQCLean.AharonovBenOr.PolynomialDensity
