/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Infinite

/-!
# Permutations and single-state phase changes

The algebraic generators needed in addition to one mixing gate
are finite. A phase change singles out one computational basis
state, which can be a word over many physical registers.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open ReversibleArithmetic LevelReduction

def mark (i : N) (z : ℂ) : N → ℂ := fun x => if x = i then z else 1

def axis (i : N) (z : ℂ) (hz : ‖z‖ = 1) : Un :=
  ⟨diagonal (mark i z), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    rw [Pi.star_apply]
    by_cases h : x = i
    · simp [mark, h, Complex.mul_conj', hz]
    simp [mark, h]⟩

omit [Fintype N] [DecidableEq N] in
theorem ordered_pair (hab : a ≠ b) (hij : i ≠ j) :
    ∃ e : Equiv.Perm N, e a = i ∧ e b = j := by
  classical
  let s := Equiv.swap a i
  have hs : s a = i := Equiv.swap_apply_left _ _
  have hi : i ≠ s b := hs ▸ (s.injective.ne hab)
  exact ⟨s.trans (Equiv.swap (s b) j),
    by rw [Equiv.trans_apply, hs, Equiv.swap_apply_of_ne_of_ne hi hij],
    Equiv.swap_apply_left _ _⟩

theorem permute_entry (e : Equiv.Perm N) (X : Mat) (i j : N) :
    ((permutation e : Mat) * X * (permutation e : Mat)ᴴ) i j = X (e.symm i) (e.symm j) := by
  change (forwardMatrix e * X * (forwardMatrix e)ᴴ) i j = _
  simp [Matrix.mul_apply, forward_entry]

theorem axis_entry (a : N) (z : ℂ) (hz : ‖z‖ = 1) (X : Mat) (i j : N) :
    ((axis a z hz : Mat) * X * (axis a z hz : Mat)ᴴ) i j =
      mark a z i * X i j * star (mark a z j) := by
  change (diagonal (mark a z) * X * (diagonal (mark a z))ᴴ) i j = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]

def AllPerm (K : Subgroup Un) : Prop := ∀ e, permutation e ∈ K

def AllPhases (K : Subgroup Un) : Prop :=
  ∀ g : Un, (∃ c : ℂ, (g : Mat) = c • 1) → g ∈ K

def Root (K : Subgroup Un) : Prop :=
  ∃ z : ℂ, ∃ hz : ‖z‖ = 1, z.im ≠ 0 ∧ ∀ i, axis i z hz ∈ K

def Mixes (F : Un) : Prop :=
  ∃ i j k : N, j ≠ k ∧ (F : Mat) i j ≠ 0 ∧ (F : Mat) i k ≠ 0

end

end FTQCLean.AharonovBenOr.PolynomialDensity
