/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ErasureChannel

/-!
# Recovery of any state with the prescribed complementary marginal

Only positivity and agreement outside the exceptional set are used.
There is no channel-generation assumption on the damaged state.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}
open scoped ComplexOrder

variable [Fintype D] [Fintype Y] [DecidableEq D]

theorem CorrectsOn.replace [DecidableEq C] (hc : CorrectsOn e E V K) (d : D) :
    CorrectsOn e E V (K.comp (replacePart e d)) := by
  intro a b i
  change K.Index × D × Unit at i
  obtain ⟨j, c, ⟨⟩⟩ := i
  change ∃ z : ℂ, K.op j * (replacePart e d).op (c, ()) * patch e a b E = z • V
  rw [Matrix.mul_assoc, replace_action]
  by_cases h : c = a
  · subst c
    have he : patch e d a (patch e a b E) = patch e d b E := by
      ext
      simp [patch]
    rw [he]
    exact hc d b j
  have he : patch e d c (patch e a b E) = 0 := by
    ext
    simp [patch, h]
  exact ⟨0, by rw [he, Matrix.mul_zero, zero_smul]⟩

variable [Fintype X] [Fintype Z] [Finite C] [DecidableEq X] [DecidableEq Y]

theorem CorrectsOn.arbitrary [Nonempty X] (hc : CorrectsOn e E V K)
    (hk : K.IsTP) (hg : Eᴴ * E = 1) (hv : Vᴴ * V = 1) (d : D)
    {σ : Matrix Y Y ℂ} {ρ : Matrix X X ℂ} (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : reduceOutside e σ = reduceOutside e (E * ρ * Eᴴ)) :
    K.map σ = V * ρ * Vᴴ := by
  classical
  have he' : (replacePart e d).map σ = (replacePart e d).map (E * ρ * Eᴴ) := by
    ext x y
    rw [replace_map, replace_map, he]
  have ht := hk.comp (replace_tp e d)
  have tE : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have tV : (KrausFamily.single V).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hv]
  have eq : ((K.comp (replacePart e d)).comp (KrausFamily.single E)).map =
      (KrausFamily.single V).map := by
    refine line_agreement (Classical.arbitrary X) (ht.comp tE) tV V (fun i => ?_)
      (fun _ => ⟨1, (one_smul _ _).symm⟩)
    change (K.Index × D × Unit) × Unit at i
    obtain ⟨⟨j, b, ⟨⟩⟩, ⟨⟩⟩ := i
    change ∃ z : ℂ, K.op j * (replacePart e d).op (b, ()) * E = z • V
    rw [Matrix.mul_assoc, replace_action]
    exact hc d b j
  rw [hc.mixed (hc.replace d) hk ht hv hs hp he, KrausFamily.map_comp, he']
  simpa only [KrausFamily.map_comp, KrausFamily.map_single] using LinearMap.congr_fun eq ρ

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
