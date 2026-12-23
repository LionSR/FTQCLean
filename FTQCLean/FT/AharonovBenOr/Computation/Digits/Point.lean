/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Paths
import FTQCLean.FT.AharonovBenOr.Computation.Input.Point

/-!
# A projection for a map normalized at the given input only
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

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty A]
    {u : Net G J A B} {e : A ↪ J} {t : Chain m w r (gates e)}
    {F : Finset (J × Address m r)}

local instance emptyAtPoint : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

theorem Loaded.normalized {u' : Companion G} {o : B → C} {p : J → Bool} {y : Net G J A C}
    (h : Loaded c v P L y e p t) (hr : RecoveryRange c v)
    (hy : y.Simple) (hs : Shadow u' id o u y) (hF : t.project F = ∅) (x : Wire A Q)
    {K : Pull Q (region S r A) (region S r B)} {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ LevelReduction.cross ((Entrance.compile P L r e y).path
      (retain (scope m r p) (flatten m r (marks F)))))
    (he : ∀ X, N (expose (regionMap S r o) X) = K X)
    (ht : K 1 (repetition S r x) (repetition S r x) = 1) (M : Act Q B B) :
    K ((repeatedRead c v r B).adjoint.map M) (repetition S r x) (repetition S r x) =
      u.ideal.adjoint.map M x x := by
  obtain ⟨z, hz⟩ := h.thin hy hF hn x
  have h1 := he 1
  rw [expose_one] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (y.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, ht] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal y.ideal := hs.extension.run _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv
  have hx := congrArg (fun T : Act Q start start => T default default) hv
  simpa only [Point.prepared] using hx

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
