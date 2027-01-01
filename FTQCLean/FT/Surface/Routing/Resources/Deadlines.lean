/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Clock

/-!
# Timing agreement at every port used on an adaptive path

Data and work are present at the register's first live instant.
Bell and replacement jobs arrive at their consumption layers on
every row. The recursive ports and growth supplies retain their
original absolute launch times.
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

theorem data (hk : 0 < k) (i : Fin n) :
    due (Basis.site (Basis.atData K r hk i)) = start K r := by
  unfold due Basis.site Job.extra
  rw [job_port, port_row, row_data, first_origin, zero_add]
  exact Calendar.data_due Nat.one_pos i

theorem work (K r n : ℕ) (hk : 0 < k) :
    due (Route.workJob (.inl (Basis.first K r n hk))) = start K r := by
  unfold due Route.workJob Job.extra
  rw [job_port, port_row, row_work, first_origin, zero_add]
  exact Calendar.work_due Nat.one_pos K r n

theorem bell (a : PortIndex K r n k) (p b : Bool) :
    due (Job.ancilla a p b) = begins a + scan (K + 1) := by
  unfold due begins Job.ancilla
  rw [job_port, add_assoc]
  exact congrArg (_ + ·) (Calendar.ancilla_time Nat.one_pos _ p b)

theorem reset (a : PortIndex K r n k) (b : Kind) :
    due (Job.extra a (.inr (.inl b))) = begins a + span (K + 1) := by
  unfold due begins Job.extra
  rw [job_port, add_assoc]
  exact congrArg (_ + ·) (Calendar.replace_time Nat.one_pos _ b)

theorem step (K r n : ℕ) (j : Fin (8 * k)) (i : Fin (n / 2 + 2)) :
    begins (.inl (reserve K r n k (j, i))) = boundary K r j := by
  rw [begins, port_row, row_used]
  change origin K (split k j).1 + Calendar.begins Nat.one_pos
    (.inl (reserve K r n 1 ((split k j).2, i))) = _
  rw [Calendar.row_begins, boundary_eq]

theorem branch (K r n : ℕ) (j : Fin (8 * k)) (a : Relay.Tree.Ports r) :
    begins (K := K) (n := n) (.inr (j, a)) = launch K j + Calendar.within K r a := by
  change origin K (split k j).1 + (launch K (split k j).2 + Calendar.within K r a) = _
  rw [← add_assoc, launch_eq]

theorem tree (K r n : ℕ) (j : Fin (8 * k)) (a : Relay.Tree.Ports r) (x : Aim) :
    due (K := K) (n := n) (.inl (.inr (j, a), x)) =
      launch K j + Calendar.factory K r a x := by
  change origin K (split k j).1 + (launch K (split k j).2 + Calendar.factory K r a x) = _
  rw [← add_assoc, launch_eq]

theorem strip (n : ℕ) (j : Fin (8 * k)) (u : Relay.Tree.Seeds r)
    (i : Fin K) (p t : Bool) :
    due (n := n) (Job.strip (j, u) i p t) = launch K j + Calendar.strip i t := by
  change origin K (split k j).1 + (launch K (split k j).2 + Calendar.strip i t) = _
  rw [← add_assoc, launch_eq]

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
