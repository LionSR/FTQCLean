/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Headline
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerPrecision

/-!
# Unique support of a closed circuit fixes its output density
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Entrance

local instance emptyStart : IsEmpty start.Carrier := ⟨fun i => Empty.elim i⟩

theorem pure_output (u : Net G J start A) (b : Wire A Q)
    (hs : ∀ M ∈ u.path (fun _ => false), ∀ i j, M i j ≠ 0 → i = b) :
    u.ideal.map 1 = density b := by
  let D := u.ideal.map 1
  have he (i j) (h : i ≠ b ∨ j ≠ b) : D i j = 0 := by
    unfold D
    rw [KrausFamily.map_apply, Matrix.sum_apply]
    apply sum_eq_zero
    intro k _
    rw [Matrix.mul_one, Matrix.mul_apply]
    apply sum_eq_zero
    intro l _
    rw [Matrix.conjTranspose_apply]
    rcases h with h | h
    · exact mul_eq_zero_of_left
        (Classical.byContradiction fun hh => h (hs _ (u.ideal_mem k) _ l hh)) _
    exact mul_eq_zero_of_right _ (by
      have hh : u.ideal.op k j l = 0 :=
        Classical.byContradiction fun hz => h (hs _ (u.ideal_mem k) _ l hz)
      rw [hh, star_zero])
  have ht : D b b = 1 := by
    have hh : D.trace = 1 := (KrausFamily.trace_map u.ideal_tp 1).trans (closed_identity _)
    change (∑ i, D i i) = 1 at hh
    rw [sum_eq_single_of_mem b (mem_univ b)
      (fun i _ h => he i i (.inl h))] at hh
    exact hh
  rw [density_formula]
  ext i j
  change D i j = _
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
  by_cases hi : i = b
  · subst i
    by_cases hj : j = b
    · subst j
      simp [ht, loadWord]
    simp [he _ _ (.inr hj), loadWord, hj]
  simp [he _ _ (.inl hi), loadWord, hi]

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
