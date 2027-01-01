/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Ports
import FTQCLean.FT.Surface.Timed.Factory.Tree

/-!
# A fresh root for every potential instruction

Every factory index is fixed before the run. Its panel and growth
leaves are independent of the data supply roles. An unused root
is marginalized over its entire distribution including failures.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def root (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) :=
  Tree.sample r (panel path L ω v j) (leaves path L ω v j)

noncomputable def roots (ω : Ω) (v : Stock K r n k) : Draw (Roots K k) :=
  Draw.all (root path L ω v)

variable {path L} {ω : Ω} {v : Stock K r n k}

theorem root_good (ok : ¬ Bad path L ω) (h : Route.Lands path L ω v) (j : Fin (8 * k)) :
    (root path L ω v j).Ensures (Packet.Good (origins path L ω)) :=
  Tree.good _ _ _ (fun a => Route.slot path L ω (.inr (j, a))) (Route.test path L ω ∘ Layout.fix j)
    (fun _ => Route.valid h (not_or.mp ok).1 _) (fun _ => Route.leaf_match h _)
    (fun _ => Relay.Ledger.leaf_frame _ _ ω _) (fun e => (not_or.mp ok).2 ⟨j, e⟩)

theorem all_good (ok : ¬ Bad path L ω) (h : Route.Lands path L ω v) :
    (roots path L ω v).Ensures (fun R => ∀ j, Packet.Good (origins path L ω) (R j)) :=
  Draw.ensures_all (P := fun _ => Packet.Good _) (root_good ok h)

variable (path L ω v) (u : RowIndex K r n k → Square (K + 1))

theorem same_root (j : Fin (8 * k)) :
    root path L ω (Basis.replace v u) j = root path L ω v j := by
  have a : panel path L ω (Basis.replace v u) j = panel path L ω v j := rfl
  have b : leaves path L ω (Basis.replace v u) j = leaves path L ω v j := rfl
  rw [root, root, a, b]

theorem same_roots : roots path L ω (Basis.replace v u) = roots path L ω v :=
  congrArg Draw.all (funext (same_root path L ω v u))

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
