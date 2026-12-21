/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BinaryDensityRelative

/-!
# Separating one pair from any other matrix entry

With at least five basis states a spare phase position can
always be chosen outside the four specified indices.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

variable {a b : N}

omit [DecidableEq N] in
theorem fifth_index (hn : 4 < Fintype.card N) (a b i j : N) :
    ∃ v : N, a ≠ v ∧ b ≠ v ∧ i ≠ v ∧ j ≠ v := by
  classical
  by_contra! h
  have he : ({a, b, i, j} : Finset N) = univ := by
    ext v
    specialize h v
    simp only [mem_insert, mem_singleton, mem_univ, iff_true]
    grind
  have h₁ := Finset.card_insert_le a {b, i, j}
  have h₂ := Finset.card_insert_le b {i, j}
  have h₃ := Finset.card_insert_le i {j}
  rw [he, card_univ] at h₁
  rw [card_singleton] at h₃
  omega

theorem RelativePhases.separate (hr : RelativePhases K) (hn : 4 < Fintype.card N)
    (h : a ≠ b) (hi : ¬ (a = i ∧ b = j)) (hj : ¬ (b = i ∧ a = j)) :
    ∃ D ∈ K, ∃ d : N → ℂ, (D : Mat) = diagonal d ∧
      d i = 1 ∧ d j = 1 ∧ d a * star (d b) ≠ 1 := by
  have hi₀ : Complex.I ≠ 1 := by
    intro h₀
    simpa using congrArg Complex.im h₀
  obtain ⟨v, ha, hb, huv, hwv⟩ := fifth_index hn a b i j
  by_cases hm : i ≠ a ∧ j ≠ a
  · obtain ⟨D, hd, d, he, h₁, h₂⟩ := hr a v ha
    refine ⟨D, hd, d, he, h₂ i hm.1 huv, h₂ j hm.2 hwv, ?_⟩
    rw [h₁, h₂ b h.symm hb, star_one, mul_one]
    exact hi₀
  have hm' : i ≠ b ∧ j ≠ b := by grind
  obtain ⟨D, hd, d, he, h₁, h₂⟩ := hr b v hb
  refine ⟨D, hd, d, he, h₂ i hm'.1 huv, h₂ j hm'.2 hwv, ?_⟩
  rw [h₁, h₂ a h ha, one_mul]
  exact fun hc => hi₀ (by simpa using congrArg star hc)

theorem diag_conjugate {D : Un} {d : N → ℂ} (hd : (D : Mat) = diagonal d)
    (X : Mat) (i j : N) :
    ((D : Mat) * X * (D : Mat)ᴴ) i j = (d i * star (d j)) * X i j := by
  rw [hd, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Pi.star_apply]
  ring

end

end FTQCLean.AharonovBenOr.PolynomialDensity
