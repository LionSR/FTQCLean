/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.DigitObservation
import FTQCLean.FT.AharonovBenOr.Computation.Input.Visible
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Response

/-!
# Evaluate logical observables on channels normalized only at the given input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

local instance emptyLoadedPoint : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}

theorem Corrects.loaded_point (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (x : Wire A Q)
    {K : Pull Q (region S r A) (region S r B)} {N : Pull Q (region S r A) (region S r C)}
    (hn : N ∈ LevelReduction.cross ((compile P L r e w).path (flatten m r a)))
    (he : ∀ X, N (expose (regionMap S r o) X) = K X)
    (ht : K 1 (repetition S r x) (repetition S r x) = 1) (M : Act Q B B) :
    K ((repeatedRead c v r B).adjoint.map M) (repetition S r x) (repetition S r x) =
      u.ideal.adjoint.map M x x := by
  obtain ⟨z, hz⟩ := hc.loaded_simple hk hp hl hw ha hn x
  have h1 := he 1
  rw [expose_one] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    LinearMap.smul_apply, pull_one _ (w.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one,
      Point.prepared, ht] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal w.ideal := hs.extension.run _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv
  have hx := congrArg (fun T : Act Q start start => T default default) hv
  simpa only [Point.prepared] using hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
