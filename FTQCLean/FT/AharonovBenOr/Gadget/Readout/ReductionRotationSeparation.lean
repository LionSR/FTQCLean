/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Distances
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedRotationWitness

/-!
# An arbitrarily weak rotation separates the noise models

Each positive radius contains a genuine unitary channel which is
outside every stochastic mixture with a positive identity weight.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}


variable {q a b : ℝ}
open SignedClock

theorem rotation_diamond [Fintype X] [DecidableEq X] (t : Turn) (a : Axis X) :
    Diamond ((t.channel a .actual).map - LinearMap.id) (2 * t.sine) := by
  have he : (t.channel a .actual).map - LinearMap.id =
      (t.sine : ℂ) • ((t.channel a .plus).map - (t.channel a .minus).map) := by
    have hm : (t.channel a .ideal).map = LinearMap.id := by
      apply LinearMap.ext
      intro M
      simp [Turn.channel, KrausFamily.map_single]
    rw [← hm]
    ext M i j
    exact ((t.response a).output M i j).diff
  rw [he]
  have ht := ((Diamond.tp (t.tp a .plus)).sub (Diamond.tp (t.tp a .minus))).scale
    (t.sine : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg t.nonneg, one_add_one_eq_two, mul_comm] at ht
  exact ht

theorem rotations_not_mixtures (hq : 0 < q) :
    ∃ K : KrausFamily Bool Bool, K.IsTP ∧ Diamond (K.map - LinearMap.id) q ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 → ∀ R : KrausFamily Bool Bool,
        ¬∀ ρ, K.map ρ = ((1 - η : ℝ) : ℂ) • ρ + (η : ℂ) • R.map ρ := by
  let t : Turn := ⟨min (q / 2) 1, by positivity, min_le_right _ _⟩
  have hp : 0 < t.sine := lt_min (by positivity) zero_lt_one
  have hh : 2 * t.sine ≤ q := by
    have h : t.sine ≤ q / 2 := min_le_left _ _
    linarith
  exact ⟨t.channel bitAxis .actual, t.tp bitAxis .actual,
    (rotation_diamond _ _).mono hh, fun _ h₀ h₁ => t.not_stochastic hp h₀ h₁⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
