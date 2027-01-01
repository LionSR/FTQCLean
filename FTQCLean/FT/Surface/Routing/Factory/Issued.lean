/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Queues

/-!
# Branch prefix of one physical retry and fallback

The rack may learn about a stored packet only at its deadline.
A completed retry then has a determined output. The final choice
uses the three acceptance flags only after the last measurement.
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

namespace PatchWire

open Calendar (Key)

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Bench

variable {b : ℕ} (P : Plant K r n k t (d + 1)) (c : Retry)
    {F G : Stored P c} {a z : Fin 1146 → Step 6}

theorem prefix_of (e : ∀ u, Parcel.Same b (F.make u) (G.make u))
    (h : ∀ j, cut K (t + duration K d) 1146 j ≤ b → a j = z j) :
    Pipeline.Prefix b (pipeline P c F a) (pipeline P c G z) := by
  refine ⟨rfl, fun _ => rfl, h, ?_⟩
  intro j last
  have p (u : QRM15Point) (g : (event j).2 = some u) :=
    (e u).result ((synchronized K d t g).trans_le last)
  refine Rack.same rfl ?_ ?_
  · change packet P c F j = packet P c G j
    rw [packet, packet]
    split
    · rfl
    next u g => exact (p u g).1
  change label P c F j = label P c G j
  rw [label, label]
  split
  · rfl
  next u g => exact (p u g).2

theorem result_same (e : ∀ u, Parcel.Same b (F.make u) (G.make u))
    (h : ∀ j, cut K (t + duration K d) 1146 j ≤ b → a j = z j) :
    Parcel.Same b (result P c F a) (result P c G z) := by
  have g := prefix_of P c e h
  refine ⟨(Pool.seen F G fun u => (e u).seen).union g.seen, ?_⟩
  intro p
  have v := g.finished (by decide) ((ends K d t).trans_le p)
  exact ⟨congrArg (fun o => o.source target) v, congrArg (fun o => o.label target) v⟩

theorem issue_same (A B : ∀ c, Stored P c) (i j : Retry → Fin 1146 → Step 6)
    (f g : Retry → Bool)
    (e : ∀ c, Parcel.Same b (result P c (A c) (i c)) (result P c (B c) (j c)))
    (h : t + duration K (d + 1) ≤ b → pick f = pick g) :
    Parcel.Same b (issue P A i f).parcel (issue P B j g).parcel := by
  change Parcel.Same b (select P A i (pick f)) (select P B j (pick g))
  constructor
  · rw [unchanged, unchanged]
    exact Pool.seen _ _ (fun c => (e c).seen)
  intro p
  rw [h p]
  cases pick g with
  | none => exact ⟨rfl, rfl⟩
  | some c => exact (e c).result p

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
