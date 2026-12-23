/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Mixing

/-!
# Isolating an off-diagonal pair

Commuting diagonal changes at two distinct states give finite
differences supported only at the two desired entries.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

def edge (i j : N) (z : ℂ) : Mat :=
  Matrix.single i j z - Matrix.single j i (star z)

def changeAt (i : N) (z : ℂ) (hz : ‖z‖ = 1) (X : Mat) : Mat :=
  (axis i z hz : Mat) * X * (axis i z hz : Mat)ᴴ - X

variable {X : Matrix N N ℂ} {z : ℂ}

theorem change_mem (hz : ‖z‖ = 1) (hi : axis i z hz ∈ K) (hx : X ∈ lieAlgebra K) :
    changeAt i z hz X ∈ lieAlgebra K :=
  (lieAlgebra K).sub_mem (conj_mem_lieAlgebra (K.le_topologicalClosure hi) hx) hx

theorem change_entry (hz : ‖z‖ = 1) {r : N} (h : r ≠ i) (h' : r ≠ j) (X : Mat) :
    changeAt r z hz X i j = 0 := by
  simp [changeAt, axis_entry, mark, h.symm, h'.symm]

omit [Fintype N] [DecidableEq N] in
theorem skew_entry (hx : Xᴴ = -X) (i j : N) : X j i = -star (X i j) := by
  have h := congrArg (fun M : Matrix N N ℂ => M j i) hx
  change star (X i j) = -X j i at h
  rw [h, neg_neg]

omit [Fintype N] in
theorem edge_eq (h : a ≠ b) (hx : Xᴴ = -X)
    (he : ∀ i j, ¬(a = i ∧ b = j) → ¬(b = i ∧ a = j) → X i j = 0) :
    X = edge a b (X a b) := by
  ext i j
  by_cases h₁ : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [edge, h]
  by_cases h₂ : b = i ∧ a = j
  · obtain ⟨rfl, rfl⟩ := h₂
    simp [edge, h, skew_entry hx a b]
  simp [edge, h₁, h₂, he i j h₁ h₂]

theorem twice_supported (hz : ‖z‖ = 1) (h : a ≠ b) (X : Mat)
    (h₁ : ¬(a = i ∧ b = j)) (h₂ : ¬(b = i ∧ a = j)) :
    changeAt a z hz (changeAt b z hz X) i j = 0 := by
  by_cases ha : a ≠ i ∧ a ≠ j
  · exact change_entry hz ha.1 ha.2 _
  have hb : b ≠ i ∧ b ≠ j := by grind
  rw [changeAt, Matrix.sub_apply, axis_entry, change_entry hz hb.1 hb.2,
    mul_zero, zero_mul, sub_self]

theorem twice_mem (h : a ≠ b) (hz : ‖z‖ = 1) (hi : ∀ i, axis i z hz ∈ K)
    (hx : X ∈ lieAlgebra K) :
    edge a b ((z - 1) * (star z - 1) * X a b) ∈ lieAlgebra K := by
  have hm := change_mem hz (hi a) (change_mem hz (hi b) hx)
  let Y := changeAt a z hz (changeAt b z hz X)
  have he : Y = edge a b (Y a b) :=
    edge_eq h (mem_lieAlgebra_iff.mp hm).1 (fun _ _ => twice_supported hz h X)
  have hv : Y a b = (z - 1) * (star z - 1) * X a b := by
    simp [Y, changeAt, axis_entry, mark, h, h.symm]
    ring
  rw [← hv, ← he]
  exact hm

end

end FTQCLean.AharonovBenOr.PolynomialDensity
