/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Source
import FTQCLean.FT.Surface.Prepared.Attempt.Tree

/-!
# The joint draw for preparations, factories and controller

Preparation records have the product of the conditional Born laws
for a *fixed* physical draw. A shared preparation sample feeds both
the retry forest and the register. Neither the returned packets nor
the preparation sample are selected by a code test.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)

abbrev Location (K r n k : ℕ) := Route.Space K (PortIndex K r n k) (Seeds r k)
/-- A draw: the set of the locations that receive a fault. -/
abbrev Draws (K r n k : ℕ) := Finset (Location K r n k)
abbrev FaultLabels (Ω : Type) (K r n k : ℕ) := Ω → Location K r n k → Stamp
abbrev Stock (K r n k : ℕ) := Inputs K (PortIndex K r n k) (Seeds r k)
abbrev Batch (K r n k : ℕ) := Stock K r n k × Roots K k

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def row (ω : Ω) (v : Stock K r n k) (i : RowIndex K r n k) :=
  Route.port path L ω v (.inl i)

noncomputable def panel (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) (a : Relay.Tree.Ports r) :=
  Route.port path L ω v (.inr (j, a))

noncomputable def leaves (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) :=
  Route.leaf path L ω v ∘ Layout.fix j

noncomputable def root (ω : Ω) (v : Stock K r n k) (j : Fin (8 * k)) :=
  Tree.sample r (panel path L ω v j) (leaves path L ω v j)

noncomputable def roots (ω : Ω) (v : Stock K r n k) : Draw (Roots K k) :=
  Draw.all (root path L ω v)

noncomputable def batch (ω : Ω) : Draw (Batch K r n k) :=
  (Route.sample path L ω).bind fun v => (roots path L ω v).map (v, ·)

def BadSeeds (ω : Ω) := ∃ j : Fin (8 * k), Relay.Tree.Bad r (Route.test path L ω ∘ Layout.fix j)

def Bad (ω : Ω) :=
  Relay.Ledger.BadRows (history path L) (comparison path L) ω ∨ BadSeeds path L ω

def Ready (ω : Ω) (x : Batch K r n k) :=
  Route.Lands path L ω x.1 ∧ ∀ j, Packet.Good (origins path L ω) (x.2 j)

variable {path L} {ω : Ω} {v : Stock K r n k}

theorem valid (ok : ¬ Bad path L ω) (h : Route.Lands path L ω v) (i : RowIndex K r n k) :
    Valid (origins path L ω) (row path L ω v i) (Route.slot path L ω (.inl i)) :=
  Route.valid h (not_or.mp ok).1 _

theorem root_good (ok : ¬ Bad path L ω) (h : Route.Lands path L ω v) (j : Fin (8 * k)) :
    (root path L ω v j).Ensures (Packet.Good (origins path L ω)) :=
  Tree.good _ _ _ (fun a => Route.slot path L ω (.inr (j, a))) (Route.test path L ω ∘ Layout.fix j)
    (fun _ => Route.valid h (not_or.mp ok).1 _) (fun _ => Route.leaf_match h _)
    (fun _ => Relay.Ledger.leaf_frame _ _ ω _) (fun e => (not_or.mp ok).2 ⟨j, e⟩)

theorem all_good (ok : ¬ Bad path L ω) (h : Route.Lands path L ω v) :
    (roots path L ω v).Ensures (fun R => ∀ j, Packet.Good (origins path L ω) (R j)) :=
  Draw.ensures_all (P := fun _ => Packet.Good _) (root_good ok h)

theorem ready (ok : ¬ Bad path L ω) : (batch path L ω).Ensures (Ready path L ω) := by
  refine (Route.lands path L ω).bind fun v h => ?_
  exact (all_good ok h).map fun R hr => ⟨h, hr⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
