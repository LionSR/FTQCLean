/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Event

/-!
# Comparing lifted effects on a mixed state from its complementary marginal
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem on_marginal {s : Finset A} {E : Act Q A X} {M N : Act Q A A}
    (h : ∀ d b, M * patch (siteSplit Q s) d b E = N * patch (siteSplit Q s) d b E)
    {σ : Act Q (side A R) (side A R)} {ρ : Act Q (side X R) (side X R)}
    (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : outside s σ = outside s (withReference (KrausFamily.single E) ρ)) :
    extend R M * σ = extend R N * σ := by
  obtain ⟨P, hP⟩ := state_channel hs
  obtain ⟨D, hD⟩ := state_channel hp
  rw [outside_eq, outside_eq, extend_single] at he
  let e := isolate Q R s
  have hx : SameOutside e P ((KrausFamily.single (extend R E)).comp D) := by
    rintro ⟨⟩ ⟨⟩ x y
    simp only [marginal, hP, KrausFamily.map_comp, hD, KrausFamily.map_single]
    exact congrFun (congrFun he x) y
  rw [← hP, map_on_columns, Matrix.mul_sum, Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hy : P.op i ∈ errorsAt e (extend R E) Unit := by
    refine marginal_support e hx ?_ i
    intro d b j
    change patch e d b (extend R E * D.op j.2) ∈ _
    rw [patch_mul]
    exact Submodule.subset_span ⟨d, b, D.op j.2, rfl⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  unfold errorsAt at hy
  apply congrArg (fun X : Matrix (Wire (side A R) Q) Unit ℂ => X * (P.op i)ᴴ)
  refine Submodule.span_induction
    (p := fun T : Matrix (Wire (side A R) Q) Unit ℂ =>
      fun _ => extend R M * T = extend R N * T) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨d, b, T, rfl⟩
    unfold e
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, extend_patch, extend_mul, extend_mul, h]
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
  intro a x _ hx
  rw [Matrix.mul_smul, Matrix.mul_smul, hx]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
