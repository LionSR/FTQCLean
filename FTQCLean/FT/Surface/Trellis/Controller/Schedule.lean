/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Dispatch
import FTQCLean.FT.Surface.Trellis.Controller.Layout

/-!
# Decoder handoff at the scheduled pulse

The job deadlines cover all strips, all branches and every retry.
The clock is the same as the wire-reuse calendar. The state just
before a layer depends only on earlier readouts, and the delivered
stock and weight agree on every tape.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

open Timed (fuse depth start scan span reserve boundary launch)
open Timed.SpaceTime
open Timed.SpaceTime.Epoch

open Timed.Calendar (Key idOf supply)

variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (ω : Ω)
    (A : Machine path L x)

structure Appointments : Prop where
  ledger : Function.Injective (idOf (K := K) (r := r) (n := n) (k := k))
  fixed : ∀ e : Key K r n k, time e < depth K r k ∧ fuse L ω (idOf e) = L ω (idOf e)
  job : ∀ j, Linked (MemoryBank.clock j) (fun ψ => supply path L ψ j)
    (fun ψ => source path (fuse L) x ψ j) (A.net j) ∧
    beginAt j + Timed.Calendar.cost j = due j ∧ due j ≤ depth K r k
  past : ∀ ψ u v t, MemoryBank.Past (A.signals ω u) (A.signals ψ v) t →
    A.store ω u t = A.store ψ v t
  weights : ∀ u, A.mass ω u = (sample path (fuse L) x ω).weight u
  packets : ∀ u, A.emit ω u = (sample path (fuse L) x ω).value u
  inputs : ∀ i : Fin n, due (Basis.site (Basis.atData K r hk i)) = start K r
  work : due (Route.workJob (.inl (Basis.first K r n hk))) = start K r
  bell : ∀ (a : PortIndex K r n k) p s,
    due (Job.ancilla a p s) = begins a + scan (K + 1)
  reset : ∀ (a : PortIndex K r n k) b, due (Job.extra a (.inr (.inl b))) =
    begins a + span (K + 1)
  register : ∀ (j : Fin (8 * k)) i, begins (.inl (reserve K r n k (j, i))) = boundary K r j
  branches : ∀ (j : Fin (8 * k)) a,
    begins (K := K) (n := n) (.inr (j, a)) = launch K j + Timed.Calendar.within K r a
  factory : ∀ (j : Fin (8 * k)) a z,
    due (K := K) (n := n) (.inl (.inr (j, a), z)) = launch K j + Timed.Calendar.factory K r a z
  strips : ∀ (j : Fin (8 * k)) (u : Relay.Tree.Seeds r) (i : Fin K) p t,
    due (n := n) (Job.strip (j, u) i p t) = launch K j + Timed.Calendar.strip i t
  root : ∀ (j : Fin (8 * k)) (e : RootPlan.Template K r),
    RootPlan.during K r j (time (RootPlan.cell n j e))

theorem appointments : Appointments path L x hk ω A where
  ledger := idOf.injective
  fixed e := ⟨before e, Timed.Calendar.independent L ω e⟩
  job j := ⟨A.online.fixed j, Timed.SpaceTime.Epoch.ready j⟩
  past ψ u := A.causal ω u ψ
  weights := A.weights ω
  packets := A.packets ω
  inputs := Timed.SpaceTime.Epoch.data hk
  work := Timed.SpaceTime.Epoch.work K r n hk
  bell := bell
  reset := reset
  register := Timed.SpaceTime.Epoch.step K r n
  branches := Timed.SpaceTime.Epoch.branch K r n
  factory := Timed.SpaceTime.Epoch.tree K r n
  strips := Timed.SpaceTime.Epoch.strip n
  root := RootPlan.interval n

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
