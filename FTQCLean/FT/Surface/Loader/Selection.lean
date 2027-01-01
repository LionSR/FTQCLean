/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Narrow
import FTQCLean.FT.Surface.Rolling.Lookahead.Law
import FTQCLean.FT.Surface.Loader.Fused

/-!
# The physical law is chosen once for each distance and width

The marks use no information about the input, the support or
any measurement. At narrow widths the left and right tips can
be disjoint. If they would overlap, use a single final string.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared

variable {m : ℕ} (b : ℕ) (S : Finset (Row.Site m))

noncomputable def rule (m b : ℕ) :=
  if 2 * (b + 2) ≤ m + 1 then Row.plan m b (Row.stages m b) else Row.lastOnly m

noncomputable def pins (m b : ℕ) := Wiring.tips (square m) (rule m b)

noncomputable def pulse : Basis.Fault m := Wiring.physical (square m) (rule m b) S

def Trigger : Prop :=
  if 2 * (b + 2) ≤ m + 1 then Row.Cross S b (Row.stages m b) else Row.short m ⊆ S

theorem occupied (e : Row.Site m) :
    (pulse b S ((square m).table.place e).1 ((square m).table.place e).2).1 ≠ 0 ↔ e ∈ S :=
  Wiring.exact_support _ _ _ e

theorem required (h : Trigger b S) : pins m b ⊆ S := by
  unfold Trigger at h
  rw [pins,rule]
  split
  · next a =>
      rw [ite_eq_left a] at h
      exact (Row.covers S).mpr h.1
  next a =>
    rw [ite_eq_right a] at h
    exact h

theorem nonempty (m b : ℕ) : (pins m b).Nonempty := by
  rw [← card_pos, pins, rule]
  split
  · next a =>
      change 0 < (Row.pins m b (Row.stages m b)).card
      rw [Row.pins_card (Row.size_of a)]
      omega
  change 0 < (Row.short m).card
  rw [Row.short_card]
  omega

theorem full (h : Trigger b S) : Content (square m) b (pulse b S) (xL m m) := by
  unfold Trigger at h
  rw [pulse,rule]
  split
  · next a =>
      rw [ite_eq_left a] at h
      exact Row.first_content S (Row.size_of a) h
  next a =>
    rw [ite_eq_right a] at h
    exact Row.end_content S b h

theorem empty : Content (square m) b (pulse b (S \ pins m b)) 0 := by
  rw [pulse,pins,rule]
  split
  · next a => exact Row.second_content S (Row.size_of a)
  exact Row.end_plain S b

theorem mask : phaseMask (square m) b (pulse b (S \ pins m b)) =
    phaseMask (square m) b (pulse b S) :=
  congrArg (remainder (square m).z b) (Wiring.same_z (square m) (rule m b) S)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader
