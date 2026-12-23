/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.CoherentErrors

/-!
# Mixed input states that agree off an exceptional set
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {X Y Z D C I J : Type}
    {e : Y ≃ D × C} {E : Matrix Y X ℂ} {V : Matrix Z X ℂ} {K L : KrausFamily Y Z}
open scoped ComplexOrder

variable [Fintype D]

def reduceOutside (e : Y ≃ D × C) (σ : Matrix Y Y ℂ) (x y : C) :=
  ∑ d, σ (e.symm (d, x)) (e.symm (d, y))

section

variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
variable [DecidableEq D] [Finite C]

theorem CorrectsOn.mixed [Nonempty X] (hc : CorrectsOn e E V K)
    (hl : CorrectsOn e E V L) (hk : K.IsTP) (ht : L.IsTP) (hv : Vᴴ * V = 1)
    {σ : Matrix Y Y ℂ} {ρ : Matrix X X ℂ} (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : reduceOutside e σ = reduceOutside e (E * ρ * Eᴴ)) :
    K.map σ = L.map σ := by
  obtain ⟨P, hP⟩ := state_channel hs
  obtain ⟨N, hN⟩ := state_channel hp
  have h : SameOutside e P ((KrausFamily.single E).comp N) := by
    rintro ⟨⟩ ⟨⟩ x y
    simp only [marginal, hP, KrausFamily.map_comp, hN, KrausFamily.map_single]
    exact congrFun (congrFun he x) y
  rw [← hP, map_on_columns, map_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  have hm : P.op i ∈ errorsAt e E Unit := by
    refine marginal_support e h ?_ i
    intro d b j
    change patch e d b (E * N.op j.2) ∈ _
    rw [patch_mul]
    exact Submodule.subset_span ⟨d, b, N.op j.2, rfl⟩
  exact hc.agree hl hk ht hv hm hm

end

variable [DecidableEq C] [DecidableEq D]

def replacePart (e : Y ≃ D × C) (d : D) : KrausFamily Y Y :=
  (((SupportedChannel.compute (fun _ : D => d)).channel).prod
    (KrausFamily.single (1 : Matrix C C ℂ))).reindex e e

theorem replace_tp [Fintype Y] [DecidableEq Y] [Finite C] (e : Y ≃ D × C) (d : D) :
    (replacePart e d).IsTP := by
  let _ := Fintype.ofFinite C
  have h : (KrausFamily.single (1 : Matrix C C ℂ)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ((SupportedChannel.compute (fun _ : D => d)).tp.prod h).reindex _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
