/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Sim

/-!
# Space and size of the reservation

The volume per qubit and source instruction is a polynomial of
degree nine in the common logarithmic parameter. Keeping enough
overlapping instruction banks adds one degree to the space bound.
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

/-- Per data or work position, per whole-register instruction. -/
def unitVolume (T : ℝ) :=
  32 * (1148 * 124 * 16 * T ^ 4 + 190023 * 8 * T ^ 8) +
    11475 * T ^ 4 * (1148 * T * 16 + 8 * (21775 * T ^ 5))

/-- Per data or work position, including the two ends per occurrence. -/
def unitSpace (T : ℝ) := 308 * T * unitVolume T

variable {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T)

include hd hr

theorem bank_bound : (Epoch.count K r : ℝ) ≤ 154 * T := by
  have a := Sweep.Latency.Concurrent.ticks_le hd hr
  rw [Timing.ticks] at a
  have b := (Nat.cast_le (α := ℝ)).mpr (Epoch.count_bound K r)
  push_cast at a b hd
  linarith [Nat.cast_nonneg (α := ℝ) K]

theorem reservations (n k : ℕ) :
    (Fintype.card (Space K r n k) : ℝ) ≤ (n + 1) * k * unitVolume T := by
  have h : Sweep.steps (Pad.width n) k ≤ 16 * (n + 1) * k := by
    rw [Pad.steps, Sweep.steps, Sweep.width, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht : 0 ≤ T := le_trans (by positivity) hd
  have v := volume hd hr h
  push_cast at v
  refine v.trans ?_
  rw [unitVolume]
  have g : (0 : ℝ) ≤ n * k * T ^ 8 := by positivity
  have l : (0 : ℝ) ≤ n * k * T ^ 9 := by positivity
  linarith only [g, l]

theorem wires (n : ℕ) :
    (Fintype.card (Wire K r (Pad.width n)) : ℝ) ≤ (n + 1) * unitSpace T := by
  have b := bank_bound hd hr
  have v := reservations hd hr n 1
  have z := (Nat.cast_nonneg _).trans b
  have c := mul_le_mul b v (Nat.cast_nonneg _) z
  have eq : Fintype.card (Wire K r (Pad.width n)) =
      Epoch.count K r * Fintype.card (Space K r n 1) * 2 := by
    simp only [Wire, Epoch.Slot, Space, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [eq, unitSpace]
  push_cast at c ⊢
  linarith only [c]

theorem expansion (n : ℕ) : (columns K r (Pad.width n) n : ℝ) ≤ unitSpace T + 1 := by
  let m := Fintype.card (Wire K r (Pad.width n))
  have d := Nat.div_mul_le_self m (n + 1)
  have h : ((m / (n + 1) : ℕ) : ℝ) * (n + 1) ≤ (m : ℝ) := by exact_mod_cast d
  have e : ((m / (n + 1) : ℕ) : ℝ) ≤ unitSpace T := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (n : ℝ) + 1)
    rw [mul_comm (unitSpace T)]
    exact h.trans (wires hd hr n)
  rw [columns, Nat.cast_add, Nat.cast_one]
  exact add_le_add_left e _

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
