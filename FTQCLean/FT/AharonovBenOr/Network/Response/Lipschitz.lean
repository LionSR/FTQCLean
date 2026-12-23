/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Distances
import FTQCLean.FT.AharonovBenOr.Network.Response.MixedBound

/-!
# Lipschitz bounds for actual circuit operations

The second input of each estimate may be a different rectangular
channel. Only trace preservation of the endpoints is needed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {a b : ℝ}

theorem Diamond.serial {L L' : Device Q A B} {R R' : Device Q B C}
    (hl : L'.IsTP) (hr : R.IsTP)
    (h : Diamond (L.map - L'.map) a) (g : Diamond (R.map - R'.map) b)
    (hb : 0 ≤ b) :
    Diamond ((R.comp L).map - (R'.comp L').map) (a + b) := by
  have hlm : (R.comp L).map = R.map.comp L.map :=
    LinearMap.ext (KrausFamily.map_comp _ _)
  have hrm : (R'.comp L').map = R'.map.comp L'.map :=
    LinearMap.ext (KrausFamily.map_comp _ _)
  rw [hlm, hrm]
  apply Diamond.triangle (H := R.map.comp L'.map)
  · rw [← LinearMap.comp_sub]
    simpa only [one_mul] using (Diamond.tp hr).comp h zero_le_one
  · rw [← LinearMap.sub_comp]
    simpa only [mul_one] using g.comp (Diamond.tp hl) hb

theorem Diamond.parallel {L L' : Device Q A B} {R R' : Device Q C D}
    (hl : L'.IsTP) (hr : R.IsTP)
    (h : Diamond (L.map - L'.map) a) (g : Diamond (R.map - R'.map) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Diamond ((tensorDevice L R).map - (tensorDevice L' R').map) (a + b) := by
  rw [← forward_product, ← forward_product]
  apply Diamond.triangle (H := pullPair L'.map R.map)
  · have he : pullPair (L.map - L'.map) R.map = pullPair L.map R.map - pullPair L'.map R.map :=
      LinearMap.congr_fun (map_sub weaving _ _) _
    rw [← he]
    simpa only [mul_one] using h.both (Diamond.tp hr) ha zero_le_one
  · have he : pullPair L'.map (R.map - R'.map) =
        pullPair L'.map R.map - pullPair L'.map R'.map := map_sub (weaving _) _ _
    rw [← he]
    simpa only [one_mul] using (Diamond.tp hl).both g zero_le_one hb

theorem Diamond.ports {L H : Device Q A B} (i : C ≃ A) (o : D ≃ B)
    (h : Diamond (L.map - H.map) a) (ha : 0 ≤ a) :
    Diamond ((L.reindex (move Q i) (move Q o)).map -
      (H.reindex (move Q i) (move Q o)).map) a := by
  rw [← forward_route, ← forward_route, ← map_sub]
  exact h.realign_wires o i ha

end

end FTQCLean.AharonovBenOr.LevelReduction
