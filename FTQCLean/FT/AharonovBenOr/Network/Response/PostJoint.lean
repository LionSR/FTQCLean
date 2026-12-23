/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Struck
import FTQCLean.FT.AharonovBenOr.Network.Response.ActiveExpansion

/-!
# Joint post-gate noise belongs to the physical response

The left and right factors in an operator term expand independently.
Their cross terms are essential when one Kraus operator coherently
couples two or more faulty locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {V : PullSpace Q A B} {U : Set (Act Q B B)} {L : Pull Q A B}

theorem sandwich_left (N : Act Q B B) {M : Act Q B B}
    (h : ∀ X ∈ U, L.comp (sandwich X N) ∈ V) (hm : M ∈ Submodule.span ℂ U) :
    L.comp (sandwich M N) ∈ V := by
  refine Submodule.span_induction (p := fun X _ => L.comp (sandwich X N) ∈ V)
    h ?_ ?_ ?_ hm
  · have he : sandwich (0 : Act Q B B) N = 0 := by
      apply LinearMap.ext
      intro X
      simp [sandwich_apply]
    rw [he, LinearMap.comp_zero]
    exact V.zero_mem
  · intro X Y _ _ hx hy
    have he : sandwich (X + Y) N = sandwich X N + sandwich Y N := by
      apply LinearMap.ext
      intro Z
      simp [sandwich_apply, Matrix.add_mul]
    rw [he, LinearMap.comp_add]
    exact V.add_mem hx hy
  intro z X _ hx
  have he : sandwich (z • X) N = star z • sandwich X N := by
    apply LinearMap.ext
    intro Z
    rw [sandwich_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      LinearMap.smul_apply, sandwich_apply]
  rw [he, LinearMap.comp_smul]
  exact V.smul_mem _ hx

theorem sandwich_right (M : Act Q B B) {N : Act Q B B}
    (h : ∀ Y ∈ U, L.comp (sandwich M Y) ∈ V) (hn : N ∈ Submodule.span ℂ U) :
    L.comp (sandwich M N) ∈ V := by
  let F : Act Q B B →ₗ[ℂ] Pull Q B B :=
    { toFun := sandwich M
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro Z
        rw [sandwich_apply, LinearMap.add_apply, sandwich_apply, sandwich_apply, Matrix.mul_add]
      map_smul' := by
        intro z X
        apply LinearMap.ext
        intro Z
        rw [sandwich_apply, RingHom.id_apply, LinearMap.smul_apply, sandwich_apply,
          Matrix.mul_smul] }
  have he : Submodule.span ℂ U ≤ V.comap ((cascade L).comp F) :=
    Submodule.span_le.mpr fun Y hy => h Y hy
  exact he hn

theorem Net.post_joint (h : J → Bool) (u : Net G J A B) (ht : u.ticks = 1)
    (K : Device Q (active (u.struck h)) (active (u.struck h))) :
    u.ideal.adjoint.map.comp (jointLift (u.struck h) K).adjoint.map ∈ u.response h := by
  have he : cross (onMask (u.struck h) Q) ≤ (u.response h).comap (cascade u.ideal.adjoint.map) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    change u.ideal.adjoint.map.comp (sandwich M N) ∈ u.response h
    refine sandwich_left N ?_ hm
    rintro _ ⟨X, hx, rfl⟩
    refine sandwich_right (bank X) ?_ hn
    rintro _ ⟨Y, hy, rfl⟩
    exact u.post_product h ht X Y hx hy
  exact he (joint_cross _ K)

end

end FTQCLean.AharonovBenOr.LevelReduction
