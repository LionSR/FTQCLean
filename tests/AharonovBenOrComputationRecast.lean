/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Headline
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Equivalence

/-!
# One gate for one gate and no extra conditions on unused symbols
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Recast Target

#check Recast.SameSites.identify
#check Recast.SameSites.spread_iff
#check Recast.SameSites.rectangle_growth
#check Recast.Inventory.native
#check Recast.hardware
#check Definition20.theorem12_13_recast_width
#check Definition20.theorem12_13_recast_programs
#check Definition20.theorem14_recast_executable

/-- An empty representation table for the extra operations of a
laboratory does not affect a procedure containing only its wait. -/
example (x : Q) (W : SetUp Q) :
    Available (alphabet W).clocked
      (Net.gate (G := (Stored.alphabet x).clocked) () none) ∧
    ¬ (alphabet W).clocked.Contains (Stored.alphabet x).clocked := by
  refine ⟨(alphabet W).clocked_idle, fun h => ?_⟩
  obtain ⟨g, i, o, _⟩ := h (some Stored.Op.copy)
  have hi : Fintype.card ((alphabet W).clocked.input g) = 1 :=
    (Fintype.card_congr i).symm.trans Fintype.card_unit
  have ho : Fintype.card ((alphabet W).clocked.output g) = 5 :=
    (Fintype.card_congr o).symm.trans (Fintype.card_fin 5)
  rcases g with _ | (_ | _ | _ | _)
  · exact (show 1 ≠ 5 by decide) (hi.symm.trans ho)
  · exact (show 1 ≠ 5 by decide) (hi.symm.trans ho)
  · exact (show 1 ≠ 5 by decide) (hi.symm.trans ho)
  · exact (show 0 ≠ 1 by decide) ((show Fintype.card start = 0 by decide).symm.trans hi)
  exact (show 0 ≠ 5 by decide) ((show Fintype.card start = 0 by decide).symm.trans ho)

/-- Time and the number of occupied sites are observable even when
the ideal operation alone would permit two waits in series. -/
example (G : Alphabet Q) :
    let a : Script G.clocked one one := Net.gate (G := G.clocked) () none
    (a.thenDo a).ideal.map = a.ideal.map ∧ ¬ SameSites a (a.thenDo a) := by
  intro a
  refine ⟨?_, fun h => (show 1 ≠ 2 by decide) h.ticks⟩
  apply LinearMap.ext
  intro M
  rw [Script.ideal_then, LinearMap.comp_apply]
  change (Alphabet.idle Q).map ((Alphabet.idle Q).map M) = (Alphabet.idle Q).map M
  simp [Alphabet.idle, KrausFamily.map_single]

/-- Every conventionally presented code satisfies the inventory check. -/
example {W : SetUp Q} (h : Definition20 (alphabet W) W S q ℓ) :
    Inventory h (alphabet W) :=
  Inventory.of_contains h (Alphabet.contains_self _)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
