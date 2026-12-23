/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Shadow
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Lift

/-!
# Compression of both histories of a joint replacement

Each term can have different operators on the two sides. Compression
uses the same decoder index on both, as required for a Kraus sum.
This provides the lift for the noisy prefix including basis preparation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Adapter

variable (a : Adapter Q T)

def lowerPull : Pull T A B →ₗ[ℂ] Pull Q A B where
  toFun L := (a.pack A).adjoint.map.comp (L.comp (a.unpack B).adjoint.map)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem lowerPull_apply (L : Pull T A B) (M : Act Q B B) :
    a.lowerPull L M = (a.pack A).adjoint.map (L ((a.unpack B).adjoint.map M)) := rfl

theorem lowerPull_sandwich (L R : Act T B A) :
    let E := Matrix.basisInclusion (a.inclusion A)
    a.lowerPull (sandwich L R) =
      ∑ i : (a.unpack B).Index, sandwich ((a.unpack B).op i * L * E)
        ((a.unpack B).op i * R * E) := by
  intro E
  apply LinearMap.ext
  intro M
  rw [lowerPull_apply, sandwich_apply]
  change ∑ _ : Unit, Eᴴ * (Lᴴ * (∑ i, ((a.unpack B).op i)ᴴ * M *
    (((a.unpack B).op i)ᴴ)ᴴ) * R) * (Eᴴ)ᴴ = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose, Matrix.mul_sum,
    Matrix.sum_mul, LinearMap.sum_apply, sandwich_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem lowerPull_path (u : Net G J A B) (h : J → Bool) :
    cross ((u.guard a).path h) ≤ (cross (u.path h)).comap a.lowerPull := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L, hl, R, hr, rfl⟩
  change a.lowerPull (sandwich L R) ∈ cross (u.path h)
  rw [a.lowerPull_sandwich]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hh (M : Act T B A) (hm : M ∈ (u.guard a).path h) :
      (a.unpack B).op i * M * Matrix.basisInclusion (a.inclusion A) ∈ u.path h := by
    rw [a.inclusion_bank]
    exact (a.fit u h).remove (L := fun b => a.decoder.op (i b))
      (fun _ => ⟨_, rfl⟩) (fun _ => rfl) hm
  exact cross_mem (hh L hl) (hh R hr)

end Adapter

namespace Entrance

variable (a : Adapter Q T) {P : Book G S m} {L : Reader G S m} {D : Companion G}
    [Nonempty S] [Nonempty A] {e : A ↪ J}
    {u : Net G J A B} {v : Net G J A C} {o : B → C} {p : J → Labels m r}

theorem lifted_full (h : Shadow D id o u v) (hp : P.Aligned D)
    {M : Device T (region S r A) (region S r B)}
    (hm : M.adjoint.map ∈ ((compile P L r e u).guard a).full
      ((G.guard a).intact _) (flatten m r p)) :
    Lifted P L r e v o p (a.compress M) := by
  obtain ⟨N, hn, he⟩ :=
    ((compile_shadow h hp e L r).guard a).full (a.embed a.fallback) _ hm
  refine ⟨a.lowerPull N, a.lowerPull_path _ _ (Net.full_le _ _ hn), ?_⟩
  intro X
  rw [a.lowerPull_apply, a.compress_pull, a.unpack_expose, he, expose_id]

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
