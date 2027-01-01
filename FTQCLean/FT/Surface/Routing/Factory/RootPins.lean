/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.RootWindow

/-!
# Peak number of wires used by all factories

The estimate counts both operands, even for a location which
uses one. It includes idle and waiting strips and preparation
that starts before the raw launch. It is independent of both
register width and the instruction budget.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace RootPlan

open Calendar (Key)

abbrev Pin (K r k : ℕ) := Fin (8 * k) × Template K r × Bool

def leg (n : ℕ) (z : Pin K r k) : Leg K r n k := (cell n z.1 z.2.1, z.2.2)

def place (z : Pin K r k) : Fin (capacity K r) × Template K r × Bool :=
  (bank K r z.1, z.2)

theorem injective {a b : Pin K r k} (e : instant (leg n a) = instant (leg n b))
    (h : place a = place b) : a = b := by
  have l := interval n a.1 a.2.1
  have u := interval n b.1 b.2.1
  change Epoch.time (cell n a.1 a.2.1) = Epoch.time (cell n b.1 b.2.1) at e
  rw [e] at l
  exact Prod.ext (Fin.ext (exclusive l u (Prod.mk.inj h).1)) (Prod.mk.inj h).2

variable (C : Flow K r n k)

open scoped Classical in
noncomputable def active (t : ℕ) : Finset (Pin K r k) :=
  univ.filter fun z => instant (leg n z) = t ∧ C.used (leg n z)

noncomputable def occupied (t : ℕ) := (active C t).image fun z => C.wire (leg n z)

theorem count (t : ℕ) :
    #(occupied C t) ≤ capacity K r * (Fintype.card (Template K r) * 2) := by
  classical
  have h : Set.InjOn (@place K r k) ↑(active C t) := by
    intro a ha b hb e
    exact injective (n := n)
      ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) e
  refine card_image_le.trans ?_
  rw [← card_image_of_injOn h]
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using
    card_le_univ ((active C t).image place)

variable {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)

include hd hr

theorem area : 8 * (Fintype.card (Template K r) : ℝ) ≤ unitVolume T := by
  have h := (Nat.cast_le (α := ℝ)).mpr (budget K r)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  refine h.trans ?_
  simpa only [Nat.cast_zero, Nat.cast_one, zero_add, one_mul] using reservations hd hr 0 1

theorem banks_bound : (capacity K r : ℝ) ≤ 1151 * T := by
  have h := (Nat.cast_le (α := ℝ)).mpr
    ((capacity_bound K r).trans (Nat.add_le_add_left (overlap_bound K r) _))
  have a := Sweep.Latency.Concurrent.ticks_le hd hr
  rw [Timing.ticks] at a
  push_cast at a h hd
  linarith

theorem peak (t : ℕ) : (#(occupied C t) : ℝ) ≤ unitSpace T := by
  have h := area hd hr
  have v : 0 ≤ unitVolume T := le_trans (by positivity) h
  have s := banks_bound hd hr
  have z := (Nat.cast_nonneg _).trans s
  have b := mul_le_mul s h (by positivity) z
  have p := (Nat.cast_le (α := ℝ)).mpr (count C t)
  rw [unitSpace]
  push_cast at p
  linarith only [p, b, mul_nonneg z v]

end RootPlan

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
