/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Response
import FTQCLean.FT.AharonovBenOr.Network.Basis.Output
import FTQCLean.FT.AharonovBenOr.Computation.Book.RepeatedLink

/-!
# Normalization with a visible subsystem after arbitrary discards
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

local instance emptyLoaderVisible : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

open SupportedChannel

variable [Nonempty Q] [Nonempty S] [Nonempty A] {u : Net G J A B} {a : J → Labels m r}
    {D : Companion G} {o : B → C} {w : Net G J A C}
    {K : Device Q (region S r A) (region S r B)}

omit [Nonempty S] [Nonempty A] in
theorem RecoveryRange.normalize_shadow (hr : RecoveryRange c v)
    (hs : Shadow D id o u w) (ht : K.IsTP)
    {N : Pull Q (region S r A) (region S r C)}
    (he : ∀ M, N (expose (regionMap S r o) M) = K.adjoint.map M)
    (x : Wire A Q) {z : ℂ}
    (hz : (prepare (repetition S r x)).adjoint.map.comp
      (N.comp (repeatedRead c v r C).adjoint.map) =
        z • (w.ideal.comp (prepare x)).adjoint.map) (M : Act Q B B) :
    (prepare (repetition S r x)).adjoint.map
      (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) =
      (prepare x).adjoint.map (u.ideal.adjoint.map M) := by
  have h1 := he 1
  rw [expose_one, pull_one _ ht] at h1
  have h0 := LinearMap.congr_fun hz 1
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pull_one _ (hr.repeatedRead_tp _ _), h1,
    pull_one _ (prepare_tp _), LinearMap.smul_apply,
    pull_one _ (w.ideal_tp.comp (prepare_tp _))] at h0
  have hu : z = 1 := by
    have hdiag := congrArg (fun T : Act Q start start => T default default) h0
    simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] using hdiag.symm
  rw [hu, one_smul] at hz
  have hv := LinearMap.congr_fun hz (expose o M)
  have hm : Link id o u.ideal w.ideal := hs.extension.run _ _
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection hs),
    he, pull_comp, hm, expose_id] at hv

theorem Corrects.loaded_visible (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : radius ≤ q) (hp : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (hw : w.Simple) (hs : Shadow D id o u w)
    (ha : ∀ j, Labels.Sparse k (a j)) (ht : K.IsTP)
    (hh : Lifted P L r e w o a K) (x : Wire A Q) (M : Act Q B B) :
    (prepare (repetition S r x)).adjoint.map
      (K.adjoint.map ((repeatedRead c v r B).adjoint.map M)) =
      (prepare x).adjoint.map (u.ideal.adjoint.map M) := by
  obtain ⟨N, hn, he⟩ := hh
  obtain ⟨z, hz⟩ := hc.loaded_simple hk hp hl hw ha hn x
  exact hr.normalize_shadow hs ht he x hz M

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
