/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Economy

/-!
# A common resource budget for all branches

The same physical address space and qubit capacity suffice at
every outcome. The exact count of overlapping raw launches is
separate from the larger reservation for early preparations.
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

open Calendar (Key)

structure Resources (K r n k : ℕ) (T : ℝ) : Prop where
  distance : ((K + 2 : ℕ) : ℝ) ≤ T
  levels : (3 : ℝ) ^ r ≤ T
  space : (Fintype.card (Wire K r (Pad.width n)) : ℝ) ≤ (n + 1) * unitSpace T
  time : (depth K r k : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T
  volume : (Fintype.card (Space K r n k) : ℝ) ≤ (n + 1) * k * unitVolume T
  actual : (Fintype.card (Key K r (Pad.width n) k) : ℝ) ≤ (n + 1) * k * unitVolume T
  sizeRatio : CircuitLayout.sizeOverhead (Key K r (Pad.width n) k) (Fin k) ≤
    (n + 1) * unitVolume T
  columns : (SpaceTime.columns K r (Pad.width n) n : ℝ) ≤ unitSpace T + 1
  dilation : (depth K r 1 : ℝ) ≤ 27617 * T ^ 2 + 192 * T
  simultaneous : ∀ t, #(alive K r k t) ≤ min (8 * k) (overlap K r)
  maximum : ∃ t, #(alive K r k t) = min (8 * k) (overlap K r)
  launches : overlap K r ≤ 1 + 2 * K + 1146 * r
  early : RootPlan.capacity K r ≤ 3 * (K + 2) + overlap K r
  root : 8 * (Fintype.card (RootPlan.Template K r) : ℝ) ≤ unitVolume T

variable {T : ℝ}

theorem resources (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T) (n : ℕ)
    (hk : 0 < k) : Resources K r n k T where
  distance := hd
  levels := hr
  space := wires hd hr n
  time := Timed.depth_bound hd hr k
  volume := reservations hd hr n k
  actual := key_count hd hr n k
  sizeRatio := size_ratio hd hr n hk
  columns := expansion hd hr n
  dilation := by simpa only [Nat.cast_one, mul_one] using Timed.depth_bound hd hr 1
  simultaneous := concurrency K r k
  maximum := attained K r k
  launches := overlap_bound K r
  early := RootPlan.capacity_bound K r
  root := RootPlan.area hd hr

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
