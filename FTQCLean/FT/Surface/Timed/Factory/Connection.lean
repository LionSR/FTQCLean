/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Due

/-!
# Exact interfaces between the shared preparation bank and its users

The actual row addresses are used for data, work, each terminal
and each replacement. Both supplies at every strip enter at the
matching Bell entry. The strips are consecutive.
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
open Relay (PortIndex RowIndex Seeds)
variable (hk : 0 < k)

theorem data_due (i : Fin n) :
    due hk (Basis.site (Basis.atData K r hk i)) = start K r := rfl

theorem work_due (K r n : ℕ) :
    due hk (Route.workJob (.inl (Basis.first K r n hk))) = start K r := rfl

theorem row_due (K r n : ℕ) (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) (x : Aim) :
    due hk (.inl (.inl (reserve K r n k (j, i)), x)) =
      register K r j x := by rw [due, owner_row]

theorem bell_due (K r n : ℕ) (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) (p b : Bool) :
    due hk (Job.ancilla (.inl (reserve K r n k (j, i))) p b) =
      boundary K r j + scan (K + 1) := row_due hk K r n j i _

theorem reset_due (K r n : ℕ) (j : Fin (8 * k)) (b : Kind) :
    due hk (Job.extra (.inl (reserve K r n k (j, 0))) (.inr (.inl b))) =
      boundary K r (j.val + 1) := row_due hk K r n j 0 _

theorem attempt_due (K n : ℕ) (j : Fin (8 * k)) (p : Relay.Tree.Ports r) (x : Aim) :
    due hk (K := K) (n := n) (.inl (.inr (j, p), x)) =
      launch K j + factory K r p x := rfl

theorem growth_due (n : ℕ) (j : Fin (8 * k)) (s : Relay.Tree.Seeds r)
    (i : Fin K) (p t : Bool) :
    due hk (n := n) (Job.strip (j, s) i p t) =
      launch K j + growStart i t + scan (i.val + 1) := (Nat.add_assoc ..).symm

theorem growth_chain (i : ℕ) :
    growStart i false + span (i + 1) = growStart i true ∧
    growStart i true + span (i + 1) = 6 + growTime (i + 1) := by
  simp [growStart, growTime, add_assoc]

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
