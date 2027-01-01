/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Columns

/-!
# Exact probability of the physical traversal

No restriction is imposed on the remainder of the reservation.
Additional pulses in the selected columns are allowed. The
combinatorial identity holds for any real rate, with the usual
probability interpretation on the unit interval.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m b n : ℕ} (p : ℝ)

noncomputable def crossing (b d n : ℕ) := (1 - (1 - p) ^ d) ^ n * p ^ (2 * (b + 2))

theorem exact_chance (size : n + 2 * (b + 2) = m + 1) :
    Odds.chance p (fun S : Finset (Site m) => Cross S b n) = crossing p b (m + 1) n := by
  have e : (fun S : Finset (Site m) => Cross S b n) =
      Odds.Event (pins m b n) (column size) univ := by
    funext S
    apply propext
    rw [Cross, Odds.Event, covers, full_iff size]
  rw [e, Odds.chance_eq _ _ p _ (fixed size) (apart size), card_univ, Fintype.card_fin,
    Fintype.card_fin, pins_card size, crossing]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
