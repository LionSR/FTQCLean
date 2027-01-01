/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.JointSurvival
import FTQCLean.Machine.Transport.Dephasing.PinchLaw

/-!
# A joint dephasing law

The physical channel can have any Kraus representation of the specified
mixture of site pinchings. Its mask distribution need only obey the
joint survival inequalities for an upper visibility profile. The
product dephasing channel is included with its usual phase-kick Kraus
representation. The law is sampled afresh at each chosen command.
-/

open Finset KrausFamily

namespace AtomArray.Transport.PhaseNoise

/-- The inherited `keep` values are upper bounds. In the protocol
model only the channel is applied. The stronger controller can
observe the mask and refine every pinching outcome. -/
structure JointLaw (A : Type) [Fintype A] [DecidableEq A] extends SiteLaw A where
  masks : Conf A → Op A → (A → F2) → ℝ
  masks_nonneg (c o j) : 0 ≤ masks c o j
  masks_total (c o) : ∑ j, masks c o j = 1
  survival (c o) : JointSurvival (masks c o) (keep c o)
  channel : Conf A → Op A → KrausFamily (A → F2) (A → F2)
  resolve_eq_dephasing (c o) :
    ∑ j, (masks c o j : ℂ) • (resolve j).map = (channel c o).map

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Independent dephasing saturates all survival inequalities. -/
noncomputable def SiteLaw.product (κ : SiteLaw A) : JointLaw A where
  toSiteLaw := κ
  masks := κ.masks
  masks_nonneg := κ.masks_nonneg
  masks_total _ _ := sum_phaseLaw _
  survival c o S := (intactMass_product (κ.keep c o) S).le
  channel c o := KrausFamily.pi fun i => dephasingChannel ((1 - κ.keep c o i) / 2)
  resolve_eq_dephasing := κ.resolve_eq_dephasing

noncomputable instance : Coe (SiteLaw A) (JointLaw A) := ⟨SiteLaw.product⟩

/-- A table of conditional record laws for a controller observing
the masks. There is no requirement on the average conditional phase
law. The instrument reduction needs only an auxiliary table. -/
structure JointLaw.Records (κ : JointLaw A) (params : Params) where
  layer : Conf A → Op A → (A → F2) → MaskedLayer A
  emits (c o j) : (layer c o j).gates = (Machine params A).emit c o
  mask_eq (c o j) : (layer c o j).mask = j

/-- Canonical layers used by the auxiliary controller. -/
noncomputable def JointLaw.reference (κ : JointLaw A) (params : Params) :
    κ.Records params where
  layer := (κ.toSiteLaw.independentSplit params).layer
  emits := (κ.toSiteLaw.independentSplit params).emits
  mask_eq := (κ.toSiteLaw.independentSplit params).mask_eq

end AtomArray.Transport.PhaseNoise
