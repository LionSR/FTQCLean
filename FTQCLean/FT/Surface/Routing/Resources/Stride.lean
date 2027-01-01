/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Start

/-!
# Timing of one complete instruction reservation

A bank is held throughout the interval beginning before the first
possible supply preparation and ending at the last controller step
of its epoch. The stride is eight data steps. It is independent of
both the register size and the instruction count.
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

namespace Epoch

def stride (K : ℕ) := 8 * span (K + 1)
def origin (K : ℕ) (i : Fin k) := i.val * stride K

theorem stride_pos (K : ℕ) : 0 < stride K := Nat.mul_pos (by decide) (nonempty _)

theorem first_origin (K : ℕ) (hk : 0 < k) : origin K (first hk) = 0 := Nat.zero_mul _

theorem step_time (K : ℕ) (j : Fin (8 * k)) :
    origin K (split k j).1 + (split k j).2.val * span (K + 1) =
      j.val * span (K + 1) := by
  conv => rhs; lhs; rw [decompose j]
  unfold origin stride
  ring

theorem boundary_eq (K r : ℕ) (j : Fin (8 * k)) :
    origin K (split k j).1 + boundary K r (split k j).2 = boundary K r j := by
  unfold boundary
  rw [add_left_comm, step_time]

theorem launch_eq (K : ℕ) (j : Fin (8 * k)) :
    origin K (split k j).1 + launch K (split k j).2 = launch K j := by
  simp only [launch, Nat.succ_mul]
  have := step_time K j
  omega

theorem last_step (K r k : ℕ) : depth K r k = start K r + k * stride K := by
  rw [depth, boundary, stride]
  ring

theorem deadline (K r : ℕ) (i : Fin k) :
    origin K i + depth K r 1 ≤ depth K r k := by
  rw [last_step, last_step, origin, one_mul]
  have h := Nat.mul_le_mul_right (stride K) i.isLt
  rw [Nat.succ_mul] at h
  omega

theorem dilation (K r : ℕ) (i : Fin k) :
    origin K i + depth K r 1 ≤ depth K r 1 * (i.val + 1) := by
  have h : stride K ≤ depth K r 1 := by rw [last_step, one_mul]; omega
  rw [origin, Nat.mul_succ, Nat.mul_comm (depth K r 1) i.val]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
