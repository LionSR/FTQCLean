/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Calendar

/-!
# Complete pair intervals in a factory

Waiting and execution have the same span. The last recovery of a
child ends exactly at the consuming read, with no ideal storage or
arithmetic rounding between the two operations.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

open Relay.Tree (slot branch)
variable {K r n k : ℕ}

noncomputable def positionAt (K : ℕ) (a : Addr) := (atPort a).val * span (K + 1)

theorem in_round (K : ℕ) (a : Addr) : positionAt K a + span (K + 1) ≤ roundTime K := by
  rw [positionAt, ← Nat.succ_mul, roundTime]
  exact Nat.mul_le_mul_right _ (atPort a).isLt

theorem synchronized (K : ℕ) (u : QRM15Point) (i : Fin 4) :
    positionAt K (.inl (Timing.loadPort u, i)) + span (K + 1) =
      Hold.delay u * span (K + 1) := by
  rw [positionAt, active, ← Nat.succ_mul, Nat.succ_eq_add_one, release]

/-- All descendant factories launch together, and all three attempts
at each level start their six-patch rounds at the same time. -/
noncomputable def within (K : ℕ) : (r : ℕ) → Relay.Tree.Ports r → ℕ
  | 0, e => nomatch e
  | r + 1, (_, .inl a) => duration K r + positionAt K a
  | r + 1, (_, .inr (_, t)) => within K r t

theorem placed (K r : ℕ) (c : Retry) (a : Addr) :
    within K (r + 1) (slot r c a) = duration K r + positionAt K a := rfl

theorem child (K r : ℕ) (c : Retry) (u : QRM15Point) (a : Relay.Tree.Ports r) :
    within K (r + 1) (Relay.Tree.branch r c u a) = within K r a := rfl

theorem inside (K : ℕ) (a : Relay.Tree.Ports r) :
    within K r a + span (K + 1) ≤ duration K r := by
  induction r with
  | zero => exact nomatch a
  | succ r ih =>
    rcases a with ⟨c, t|⟨u, e⟩⟩
    · rw [within, add_assoc, duration_next]
      exact Nat.add_le_add_left (in_round K t) _
    exact (ih e).trans (duration_mono (Nat.le_succ _))

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
