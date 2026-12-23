/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Coding.Link

/-!
# Sparse compiled circuits preserve every logical observable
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
    {a : J → Labels m r}

theorem coding_pure (h : P.LocalRule c.cut k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j)) {T : Pull Q (region S r A) (region S r B)}
    (ht : T ∈ LevelReduction.cross ((P.compile r u).path (flatten m r a))) :
    ∃ z : ℂ, (c.load r A).adjoint.map.comp (T.comp (c.unpack r B).adjoint.map) =
      z • u.ideal.adjoint.map := by
  refine cross_pure u.ideal u.ideal_tp c.letter u.ideal_mem (u.simple_thin hu)
    (cross_enclose _ _ ?_ ht)
  intro M hm i j
  have he : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact he ▸ h.recursive r u a M hm i j

theorem coding_pull (h : P.LocalRule c.cut k) (hp : P.Aligned D)
    (hu : Completed D u) (ha : ∀ j, Labels.Sparse k (a j))
    {K : Device Q (region S r A) (region S r B)} (ht : K.IsTP)
    (hk : Admitted (P.compile r u) (flatten m r a) K) (M : Act Q B B) :
    (c.load r A).adjoint.map (K.adjoint.map ((c.unpack r B).adjoint.map M)) =
      u.ideal.adjoint.map M := by
  obtain ⟨_, o, y, hy, hs⟩ := hu
  have hh := hs.compile hp r
  rw [regionMap_id] at hh
  obtain ⟨N, hn, he⟩ := hk.extend hh
  obtain ⟨z, hz⟩ := coding_pure h hy ha hn
  have h1 := he 1
  rw [expose_one, pull_one _ ht] at h1
  have hi := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (c.unpack_tp _ _), h1,
    pull_one _ (c.load_tp _ _), LinearMap.smul_apply, pull_one _ y.ideal_tp] at hi
  let x : Wire A Q := fun _ => c.letter
  have hu : z = 1 := by
    have hdiag := congrArg (fun Z : Act Q A A => Z x x) hi
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, unpack_link c r (visible_injection hs),
    he, hm, expose_id] at hv

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
