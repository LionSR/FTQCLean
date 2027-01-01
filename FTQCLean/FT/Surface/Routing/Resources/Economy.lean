/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.RootPins

/-!
# Layout overheads relative to synchronous source instructions

Every instruction accounts for the whole register including
work and idles. There are k such instructions in the source
layout. The size ratio therefore includes the width factor,
unlike the ratio per source qubit and instruction.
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

variable {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)

include hd hr

theorem key_count (n k : ℕ) :
    (Fintype.card (Key K r (Pad.width n) k) : ℝ) ≤ (n + 1) * k * unitVolume T :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Calendar.idOf.injective)).trans
    (reservations hd hr n k)

theorem size_ratio (n : ℕ) (hk : 0 < k) :
    CircuitLayout.sizeOverhead (Key K r (Pad.width n) k) (Fin k) ≤
      (n + 1) * unitVolume T := by
  rw [CircuitLayout.sizeOverhead, Fintype.card_fin, div_le_iff₀ (by positivity)]
  exact (key_count hd hr n k).trans_eq (mul_right_comm ..)

variable (C : Flow K r (Pad.width n) k)

theorem qubit_ratio (hk : 0 < k) :
    CircuitLayout.qubitOverhead C.layout (source n k) ≤ unitSpace T := by
  rw [CircuitLayout.qubitOverhead, source_width n hk, div_le_iff₀ (by positivity)]
  rw [Nat.cast_add, Nat.cast_one, mul_comm (unitSpace T)]
  exact (Nat.cast_le.mpr C.space_bound).trans (wires hd hr n)

theorem depth_ratio (hk : 0 < k) :
    CircuitLayout.depthOverhead C.layout (source n k) ≤ 27617 * T ^ 2 + 192 * T := by
  have e := (C.sim n).depthOverhead_le
    (show 0 < (source n k).depth by rwa [source_depth])
  refine e.trans ?_
  simpa only [Nat.cast_one, mul_one] using Timed.depth_bound hd hr 1

theorem depth_ratio_sharp (hk : 0 < k) :
    CircuitLayout.depthOverhead C.layout (source n k) ≤ 27617 * T ^ 2 / k + 192 * T := by
  have h : (0 : ℝ) < k := by positivity
  rw [CircuitLayout.depthOverhead, source_depth, div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne']
  have a := (Nat.cast_le.mpr C.depth_bound).trans (Timed.depth_bound hd hr k)
  exact a.trans_eq (congrArg (27617 * T ^ 2 + ·) (mul_right_comm 192 (k : ℝ) T))

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
