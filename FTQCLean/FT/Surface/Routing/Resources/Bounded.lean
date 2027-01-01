/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Costs

/-!
# Space, depth and simulation on a single branch

The layout uses the same pool of wire labels for every tape. Both
the qubit count across the entire execution and the instantaneous
number of factory operands are bounded. No simultaneous gates
can ask for the same qubit.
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

variable {T : ℝ}

structure Bounded (n : ℕ) (C : Flow K r (Pad.width n) k) (T : ℝ) : Prop where
  sim : Nonempty (CircuitLayout.Sim C.layout (source n k)
    (columns K r (Pad.width n) n) (depth K r 1))
  time : ∀ a, C.layout.time a = Epoch.time a
  qubits : (C.layout.qubitCount : ℝ) ≤ (n + 1) * unitSpace T
  peak : ∀ t, (#(RootPlan.occupied C t) : ℝ) ≤ unitSpace T
  depth : (C.layout.depth : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T
  spaceRatio : CircuitLayout.qubitOverhead C.layout (source n k) ≤ unitSpace T
  timeRatio : CircuitLayout.depthOverhead C.layout (source n k) ≤ 27617 * T ^ 2 / k + 192 * T
  exclusive : ∀ ⦃x y q⦄, C.layout.time x = C.layout.time y →
    q ∈ C.layout.qubits x → q ∈ C.layout.qubits y → x = y

theorem bounded (h : Resources K r n k T) (hk : 0 < k) (C : Flow K r (Pad.width n) k) :
    Bounded n C T where
  sim := ⟨C.sim n⟩
  time _ := rfl
  qubits := (Nat.cast_le.mpr C.space_bound).trans h.space
  peak := RootPlan.peak C h.distance h.levels
  depth := (Nat.cast_le.mpr C.depth_bound).trans h.time
  spaceRatio := qubit_ratio h.distance h.levels C hk
  timeRatio := depth_ratio_sharp h.distance h.levels C hk
  exclusive _ _ _ := C.collision

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
