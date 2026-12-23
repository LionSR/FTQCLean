/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Inventory
import FTQCLean.FT.AharonovBenOr.Computation.Code.RangeTest

/-!
# Moving an entire computation code to a menu with different presentations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open Target

variable {h : Definition20 G W S q ℓ}

/-- Every local premise is proved on the new procedures. The larger
spread case transports the combined rectangle as a single procedure. -/
theorem Inventory.translate (hk : Inventory h H) (hu : Letters H W) :
    ∃ t : Definition20 H W S q ℓ, Follows h t := by
  let _ := h.universal.alphabet_size
  obtain ⟨r, hr⟩ := hk.recovery.realize
  obtain ⟨p, hp⟩ := hk.prepare.realize
  obtain ⟨v, hv⟩ := hk.decode.realize
  choose u he using fun g => (hk.procedure g).realize
  let t : Definition20 H W S q ℓ := {
    code := h.code
    positive := h.positive
    universal := h.universal
    uses := hu
    recovery := r
    repairTime := hr.timed h.repairTime
    corrects := hr.corrects h.corrects
    range := hr.range h.range
    prepare := p
    zero := hp.performs h.zero
    prepareSpread := hp.growth h.prepareSpread
    decode := v
    copies := hv.performs h.copies
    readSpread := hv.growth h.readSpread
    procedure := u
    timed := fun g => (he g).timed (h.timed g)
    realizes := fun g => (he g).performs (h.realizes g)
    repairSpread := fun e => hr.growth (h.repairSpread e)
    gateSpread := fun e g => (he g).growth (h.gateSpread e g)
    rectangleSpread := fun e g => hr.rectangle_growth (he g) h.universal.fan_in
      (h.rectangleSpread e g) }
  exact ⟨t, rfl, hr, hp, hv, he⟩

theorem Inventory.native (hk : Inventory h (alphabet W)) :
    ∃ t : Definition20 (alphabet W) W S q ℓ, Follows h t :=
  hk.translate (target_letters W)

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
