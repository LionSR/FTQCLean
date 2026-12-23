/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Effects

/-!
# Off-diagonal control terms on a common physical fault record
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable {u : Net G J C (grid Q S)} {d' : Hardware G J} {h : J → Bool}
    {p : S → Bool} {b : Wire S Q} {y : Wire A Q}
    {U : Space Q S A} {V : Space Q (grid Q S) (grid (side one Q) S)}

theorem physical_pair (hu : Signal y b p U) (hv : Acts x b p V)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    {M N : Act Q S A} (hm : M ∈ U) (hn : N ∈ U)
    {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    {X Y : Act Q (grid Q S) (grid (side one Q) S)} (hx : X ∈ V) (hy : Y ∈ V) :
    (atWords C y y).comp
      ((pullPair (sandwich M N) L).comp (realign (connect Q S) (.refl _) (sandwich X Y))) ∈
        (selected x b u).full d' h := by
  rw [← LinearMap.comp_assoc, atWords_pair]
  let R := realign (connect Q S) (.refl _) (sandwich X Y)
  change cascade.flip R (∑ c, ∑ d, (star (M c y) * N d y) •
    L.comp (atWords (grid Q S) c d)) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro c _
  rw [map_sum]
  apply Submodule.sum_mem
  intro d _
  rw [map_smul]
  by_cases hc : M c y = 0
  · simp [hc]
  by_cases hd : N d y = 0
  · simp [hd]
  exact Submodule.smul_mem _ _ (transfer hl hp hv hx hy (hu M hm c hc) (hu N hn d hd))

theorem physical_terms (hu : Signal y b p U) (hv : Acts x b p V)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    {M : Pull Q A S} (hm : M ∈ LevelReduction.cross U)
    {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    {N : Pull Q (grid (side one Q) S) (grid Q S)} (hn : N ∈ LevelReduction.cross V) :
    (atWords C y y).comp ((pullPair M L).comp (realign (connect Q S) (.refl _) N)) ∈
      (selected x b u).full d' h := by
  let f : Pull Q A S →ₗ[ℂ] Pull Q (grid (side one Q) S) (grid Q S) →ₗ[ℂ]
      Pull Q C (grid Q S) :=
    LinearMap.mk₂ ℂ
      (fun X Y => (atWords C y y).comp ((weaving.flip L X).comp
        (realign (connect Q S) (.refl _) Y)))
      (by intros; simp [LinearMap.add_comp, LinearMap.comp_add])
      (by intros; simp [LinearMap.smul_comp, LinearMap.comp_smul])
      (by intros; simp [LinearMap.comp_add])
      (by intros; simp [LinearMap.comp_smul])
  refine paired_of_span (f := f) ?_ hm hn
  rintro _ ⟨_, hm, _, hn, rfl⟩ _ ⟨_, hx, _, hy, rfl⟩
  exact physical_pair hu hv hp hm hn hl hx hy

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
