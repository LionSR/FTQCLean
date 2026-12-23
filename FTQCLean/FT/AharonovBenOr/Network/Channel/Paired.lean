/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Weaving

/-!
# Bilinear spans of channel maps

This construction keeps left and right histories separate. Its
coefficients are complex scalars with no probabilistic interpretation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

def paired (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (U : Submodule ℂ X) (V : Submodule ℂ Y) :
    Submodule ℂ Z :=
  Submodule.span ℂ {z | ∃ x ∈ U, ∃ y ∈ V, z = f x y}

theorem paired_mem (f : X →ₗ[ℂ] Y →ₗ[ℂ] Z) {U : Submodule ℂ X} {V : Submodule ℂ Y}
    {x : X} {y : Y} (hx : x ∈ U) (hy : y ∈ V) : f x y ∈ paired f U V :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem paired_le {f : X →ₗ[ℂ] Y →ₗ[ℂ] Z} {U : Submodule ℂ X} {V : Submodule ℂ Y}
    {W : Submodule ℂ Z} (h : ∀ x ∈ U, ∀ y ∈ V, f x y ∈ W) : paired f U V ≤ W :=
  Submodule.span_le.mpr (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)

theorem paired_of_span {f : X →ₗ[ℂ] Y →ₗ[ℂ] Z} {s : Set X} {t : Set Y}
    {W : Submodule ℂ Z} (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ W)
    {x : X} {y : Y} (hx : x ∈ Submodule.span ℂ s) (hy : y ∈ Submodule.span ℂ t) :
    f x y ∈ W := by
  have step (u : X) (hu : u ∈ s) : f u y ∈ W := by
    have he : Submodule.span ℂ t ≤ W.comap (f u) :=
      Submodule.span_le.mpr fun v hv => h u hu v hv
    exact he hy
  have hf : Submodule.span ℂ s ≤ W.comap (f.flip y) :=
    Submodule.span_le.mpr fun u hu => step u hu
  exact hf hx

abbrev cascade : Pull Q A B →ₗ[ℂ] Pull Q B C →ₗ[ℂ] Pull Q A C :=
  LinearMap.llcomp ℂ _ _ _

end

end FTQCLean.AharonovBenOr.LevelReduction
