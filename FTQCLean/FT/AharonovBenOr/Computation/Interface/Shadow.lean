/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Composition
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Lift

/-!
# Normalization after compressing an arbitrary supported replacement
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {c : Coding Q S} {P : Book G S m} {u : Net G J A B} {D : Companion G}
    {z : J → Labels m r}

theorem supported_shadow (a : Adapter Q T) {o : B → C} {y : Net G J A C}
    (hs : Shadow D id o u y) (hp : P.Aligned D)
    {M : Device T (region S r A) (region S r B)}
    (hm : ((P.compile r u).guard a).Supports
      ((G.guard a).intact _) (flatten m r z) M) :
    ∃ N ∈ LevelReduction.cross ((P.compile r y).path (flatten m r z)),
      ∀ X, N (expose (regionMap S r o) X) = (a.compress M).adjoint.map X := by
  have hh := hs.compile hp r
  rw [regionMap_id] at hh
  obtain ⟨N, hn, he⟩ := (hh.guard a).full (a.embed a.fallback) _ hm.mem
  refine ⟨a.lowerPull N, a.lowerPull_path _ _ (Net.full_le _ _ hn), ?_⟩
  intro X
  rw [a.lowerPull_apply, a.compress_pull, a.unpack_expose, he, expose_id]

theorem supported_exact (a : Adapter Q T) (h : P.LocalRule c.cut k)
    (hp : P.Aligned D) (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (z j))
    {K : Device T (region S r A) (region S r B)}
    (hk : ((P.compile r u).guard a).Supports
      ((G.guard a).intact _) (flatten m r z) K) :
    through (c.load r A) (c.unpack r B) (a.compress K) = u.ideal.map := by
  refine through_exact fun M => ?_
  obtain ⟨_, o, y, hy, hs⟩ := hu
  obtain ⟨N, hn, he⟩ := supported_shadow a hs hp hk
  obtain ⟨z, hz⟩ := coding_pure h hy ha hn
  have ht := a.compress_tp hk.tp
  have h1 := he 1
  rw [expose_one, pull_one _ ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (c.load_tp _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => c.letter
  have hv : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hv, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, unpack_link c r (visible_injection hs),
    he, hm, expose_id] at hv

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
