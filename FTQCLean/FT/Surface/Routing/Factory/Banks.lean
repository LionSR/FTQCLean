/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Deadlines

/-!
# A finite supply of complete preparation and factory banks

The raw-root overlap alone would miss the lead time for physical
supplies. Here an epoch keeps the entire one-instruction footprint,
including every alternative, until the final step. The bank count
is independent of the number of instructions.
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

open Calendar (Key)

def count (K r : ℕ) := banks (depth K r 1) (stride K)

theorem depth_pos (K r : ℕ) : 0 < depth K r 1 := by
  rw [last_step, one_mul]
  have := stride_pos K
  omega

theorem count_bound (K r : ℕ) : count K r ≤ 9 * (K + 2) + 144 * r + 2 := by
  apply (banks_le (depth_pos K r) (stride_pos K) _).mpr
  have h : K + 2 ≤ span (K + 1) := by unfold span scan; omega
  have a := Nat.mul_le_mul_left (63 * (K + 2)) h
  have b := growth_bound K
  rw [last_step, start, startupTime, duration, roundTime, stride]
  nlinarith [Nat.zero_le (r * span (K + 1))]

/-- The entire interval is reserved, even before a particular
alternative starts and after a short branch has returned. -/
def live (K r : ℕ) (i : Fin k) (t : ℕ) :=
  origin K i ≤ t ∧ t < origin K i + depth K r 1

def bank (K r : ℕ) (i : Fin k) : Fin (count K r) :=
  ⟨i.val % count K r, Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem unique {t : ℕ} {i j : Fin k} (a : live K r i t) (b : live K r j t)
    (h : bank K r i = bank K r j) : i = j := by
  apply Fin.ext
  exact separate (base := 0) (t := t) (depth_pos K r) (stride_pos K)
    (by simpa only [live, origin, zero_add] using a)
    (by simpa only [live, origin, zero_add] using b)
    (congrArg Fin.val h)

abbrev Slot (K r n : ℕ) := Fin (count K r) × Location K r n 1

noncomputable def slot (x : Key K r n k) : Slot K r n := (bank K r (owner x), cell x)

theorem exclusive {t : ℕ} {x y : Key K r n k} (a : live K r (owner x) t)
    (b : live K r (owner y) t) (h : slot x = slot y) : x = y :=
  identified _ _ (unique a b (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem simultaneous {x y : Key K r n k} (e : time x = time y) (h : slot x = slot y) :
    x = y := exclusive (t := time x) (interval _) (e.symm ▸ interval y) h

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
