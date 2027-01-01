/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Record

/-!
# The factory network on a single private tape

The recursive construction uses the children and candidate
records of the same draw as the timed output law. Every branch
returns one available outlet in its reserved global region.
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

namespace Foundry

open Relay (Packet)

def seed (P : Plant K r n k t 0) : Outlet P where
  parcel := {
    net := Network.blank P.region
    source := .inr (.inr (P.seed ()))
    label := Equiv.refl _
    release := P.leaves ()
    free := ⟨⟨.inr (), rfl⟩, fun _ h => False.elim h⟩ }
  inside := Set.Subset.rfl

variable (P : Plant K r n k t (d + 1))
    (H : Relay.Tree.Ports (d + 1) → Line (K + 1))
    (J : Relay.Tree.Seeds (d + 1) → Leaf K)

def panel (c : Retry) : Panel (K + 1) := H ∘ slot d c

def ports (c : Retry) (u : QRM15Point) := H ∘ Relay.Tree.branch d c u

def leaves (c : Retry) (u : QRM15Point) := J ∘ child d c u

noncomputable def draws (c : Retry) (u : QRM15Point) :=
  Tree.sample d (ports H c u) (leaves J c u)

abbrev Tape := (retry (panel H) (draws H J)).Tape

noncomputable def assemble : (e : ℕ) → (M : Plant K r n k t e) →
    (R : Relay.Tree.Ports e → Line (K + 1)) → (V : Relay.Tree.Seeds e → Leaf K) →
    (Tree.sample e R V).Tape → Outlet M
  | 0, M, _, _, _ => seed M
  | e + 1, M, R, V, v =>
    let A := fun c u => assemble e (M.sub c u) (ports R c u) (leaves V c u)
      (Bench.childTape (panel R) (draws R V) v c u)
    Bench.issue M (fun c => Bench.store M c (A c))
      (Bench.actions (panel R) (draws R V) v) (Bench.accepted (panel R) (draws R V) v)

variable (v : Tape H J)

noncomputable def children (c : Retry) : Bench.Children P c :=
  fun u => assemble d (P.sub c u) (ports H c u) (leaves J c u)
    (Bench.childTape (panel H) (draws H J) v c u)

noncomputable def stores (c : Retry) := Bench.store P c (children P H J v c)

noncomputable def steps := Bench.actions (panel H) (draws H J) v

noncomputable def ok := Bench.accepted (panel H) (draws H J) v

theorem assembly :
    assemble (d + 1) P H J v = Bench.issue P (stores P H J v) (steps H J v) (ok H J v) := rfl

end Foundry

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
