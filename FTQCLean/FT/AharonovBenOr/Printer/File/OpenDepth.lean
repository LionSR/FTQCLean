/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.OpenSchedule
import FTQCLean.FT.AharonovBenOr.Printer.File.Estimate

/-!
# The rounded programming depth is exact for an open net
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {W : Alphabet U}
    (a : Adapter Q (words X T)) (g : Adapter T (words Y U))
    (R : Bank (a.gates G) K w d) (P : Book K S m)
    (Z : Implementation (g.gates K) W t)

open PhysicalClock

theorem internal_depth (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    let c := installation (work w d) d
    rounds c k u.events.length =
      depth 1 (translated a R c u k).events.length (reserve c k u.events.length / 2 / 2) := by
  let c := installation (work w d) d
  have hh := (front_estimate a R c u ht k).size
  rw [a.events] at hh
  exact depth_exact rfl ((Nat.le_mul_of_pos_left _ (show 0 < 7 by decide)).trans
    (reserve_volume hh))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
