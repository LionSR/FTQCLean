/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Bounded

/-!
# Agreement with native execution on the reused calendar

All consumed appointments retain their physical clock instants.
Unused register capacity can move between epochs. Even that
capacity has complete, on-time jobs charged at the original
distinct locations with the original noise marks.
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

open Calendar (Key idOf Builds Drives supply)

variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (ω : Ω)

structure Appointments : Prop where
  ledger : Function.Injective (idOf (K := K) (r := r) (n := n) (k := k))
  fixed : ∀ e : Key K r n k, time e < depth K r k ∧ fuse L ω (idOf e) = L ω (idOf e)
  job : ∀ j, Drives (supply path L ω j) (Basis.source path (fuse L) x ω j) ∧
    Builds (Calendar.cost j) (Basis.source path (fuse L) x ω j) ∧
    beginAt j + Calendar.cost j = due j ∧ due j ≤ depth K r k
  inputs : ∀ i : Fin n, due (Basis.site (Basis.atData K r hk i)) = start K r
  work : due (Route.workJob (.inl (Basis.first K r n hk))) = start K r
  bell : ∀ (a : PortIndex K r n k) p s,
    due (Job.ancilla a p s) = begins a + scan (K + 1)
  reset : ∀ (a : PortIndex K r n k) b, due (Job.extra a (.inr (.inl b))) =
    begins a + span (K + 1)
  register : ∀ (j : Fin (8 * k)) i, begins (.inl (reserve K r n k (j, i))) = boundary K r j
  branches : ∀ (j : Fin (8 * k)) a,
    begins (K := K) (n := n) (.inr (j, a)) = launch K j + Calendar.within K r a
  factory : ∀ (j : Fin (8 * k)) a z,
    due (K := K) (n := n) (.inl (.inr (j, a), z)) = launch K j + Calendar.factory K r a z
  strips : ∀ (j : Fin (8 * k)) (u : Relay.Tree.Seeds r) (i : Fin K) p t,
    due (n := n) (Job.strip (j, u) i p t) = launch K j + Calendar.strip i t
  root : ∀ (j : Fin (8 * k)) (e : RootPlan.Template K r),
    RootPlan.during K r j (time (RootPlan.cell n j e))

theorem appointments : Appointments path L x hk ω where
  ledger := idOf.injective
  fixed e := ⟨before e, Calendar.independent L ω e⟩
  job j := ⟨(Calendar.supplied path L x hk ω j).1, Calendar.built path (fuse L) x ω j, ready j⟩
  inputs := data hk
  work := work K r n hk
  bell := bell
  reset := reset
  register := step K r n
  branches := branch K r n
  factory := tree K r n
  strips := strip n
  root := RootPlan.interval n

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
