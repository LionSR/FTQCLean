/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Growth

/-!
# Single substitutions under the actual parallel correction assembly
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

theorem matched_stripes {u : Net G (Fin m) S S} {v : Net H (Fin n) S S}
    (h : SameSites u.forget v.forget) (k : ℕ) :
    SameSites (Panel.stripes u k (fun _ _ => ())).net
      (Panel.stripes v k (fun _ _ => ())).net := by
  induction k with
  | zero => exact h.ports (Panel.oneRow _) (Panel.oneRow _)
  | succ k ih =>
    exact (ih.par (h.ports (Panel.oneRow _) (Panel.oneRow _))).ports
      (splitGrid (stripe k) one S) (splitGrid (stripe k) one S)

theorem SameSites.blocks {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) (A : Ports) [Nonempty A] :
    SameSites (parallelRecovery u A) (parallelRecovery v A) := by
  have he : SameSites (Script.place u le_rfl).forget (Script.place v le_rfl).forget := by
    rwa [Script.place_forget, Script.place_forget]
  exact (matched_stripes he _).ports (gridMove S (stripeOrder A)) (gridMove S (stripeOrder A))

theorem SameSites.rectangle_growth [Nonempty Q] {u : Script G S S} {v : Script H S S}
    {x : Script G (grid A S) (grid A S)} {y : Script H (grid A S) (grid A S)}
    (h : SameSites u v) (k : SameSites x y) (ha : Nontrivial A)
    {p : grid A S → J} {s : grid A S → O} {E : Act Q (grid A S) X}
    (hs : Spread q ℓ p s E (rectangle u x ha)) :
    Spread q ℓ p s E (rectangle v y ha) := by
  let _ := @Nontrivial.to_nonempty A ha
  exact ((h.blocks A).seq k).growth hs

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
