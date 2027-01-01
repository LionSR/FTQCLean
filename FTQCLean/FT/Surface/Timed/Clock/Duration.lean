/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Pair

/-!
# Absolute times and exact delivery

Each raw encoder starts six elementary layers of preparation and
joint gates. The two growth strips use their own distance. All
subsequent operations, including storage, use the target distance.
Every root is launched before its possible use, with no gap between
completion and the end of the consuming instruction.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

variable {K r n k : ℕ}

def startupTime (K : ℕ) := 63 * (K + 2) ^ 2 + 2

def growTime : ℕ → ℕ
  | 0 => 0
  | i + 1 => growTime i + span (i + 1) + span (i + 1)

def roundTime (K : ℕ) := 1146 * span (K + 1)
def duration (K r : ℕ) := 6 + growTime K + r * roundTime K

theorem duration_leaf (K : ℕ) : duration K 0 = 6 + growTime K := by simp [duration]
theorem duration_next (K r : ℕ) :
    duration K (r + 1) = duration K r + roundTime K := by
  simp only [duration, Nat.succ_mul, add_assoc]

theorem grow_mono {i j : ℕ} (h : i ≤ j) : growTime i ≤ growTime j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [growTime]; omega

theorem duration_mono {i j : ℕ} (h : i ≤ j) : duration K i ≤ duration K j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def launch (K : ℕ) (j : ℕ) := startupTime K + (j + 1) * span (K + 1)
def start (K r : ℕ) := startupTime K + duration K r
def boundary (K r j : ℕ) := start K r + j * span (K + 1)
def depth (K r k : ℕ) := boundary K r (8 * k)

theorem contiguous (K r j : ℕ) :
    boundary K r (j + 1) = boundary K r j + span (K + 1) := by
  simp [boundary, Nat.succ_mul, add_assoc]

theorem delivery (K r j : ℕ) : launch K j + duration K r = boundary K r (j + 1) := by
  unfold launch boundary start
  omega

theorem ends (K r : ℕ) (j : Fin (8 * k)) :
    launch K j + duration K r ≤ depth K r k := by
  rw [delivery, depth, boundary, boundary]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) _

theorem nonempty (T : ℕ) : 0 < span T := by unfold span; omega

theorem growth_bound (K : ℕ) : growTime K ≤ 2 * K * span (K + 1) := by
  induction K with
  | zero => simp [growTime]
  | succ i ih =>
    have e : span (i + 1) ≤ span (i + 1 + 1) := by unfold span scan; omega
    rw [growTime, Nat.mul_succ 2, Nat.add_mul]
    have h := ih.trans (Nat.mul_le_mul_left _ e)
    omega

theorem duration_bound (K r : ℕ) : duration K r ≤ Timing.ticks K r * span (K + 1) := by
  have h := growth_bound K
  have p := nonempty (K + 1)
  rw [duration, Timing.ticks, Nat.add_mul, Nat.add_mul, roundTime, ← Nat.mul_assoc r,
    Nat.mul_comm r]
  omega

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
