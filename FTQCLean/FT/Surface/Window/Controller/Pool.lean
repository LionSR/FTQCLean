/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Jobs
import FTQCLean.FT.Surface.Prepared.Base

/-!
# Simultaneous comparison for the full preparation pool

Only the fresh supply addresses are replaced in this proof. Each
component receives the actual fault set and marks on its own reserved
locations. The comparison keeps the direct circuit verbatim.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Route.Space K A B)) (L : Ω → Route.Space K A B → Stamp)

noncomputable def localTest (j : Job K A B) :=
  (Job.buffered j).test (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j)

noncomputable def pool : Buffer.Test Ω (Route.Space K A B) where
  path ω := (Route.direct path ω).disjSum (univ.sigma fun j => (localTest path L j).path ω)
  mark ω := Sum.elim (Route.directMarks L ω) (fun i => (localTest path L i.1).mark ω i.2)
  fails ω := ∃ j, (localTest path L j).fails ω

theorem same_direct : Route.direct (pool path L).path = Route.direct path := by
  funext ω
  ext x
  rw [Route.direct, Relay.Ledger.mem_restrict]
  exact inl_mem_disjSum

theorem same_labels : Route.directMarks (pool path L).mark = Route.directMarks L := rfl

theorem job_path (j : Job K A B) :
    Lots.sub Job.circuit (Route.fresh (pool path L).path) j = (localTest path L j).path := by
  funext ω
  ext i
  simp only [Lots.sub, Route.fresh, Relay.Ledger.mem_restrict,
    Function.Embedding.sigmaMk_apply, Layout.right, Function.Embedding.coeFn_mk,
    pool, inr_mem_disjSum, mem_sigma, mem_univ, true_and]

theorem job_marks (j : Job K A B) :
    Lots.marks Job.circuit (Route.freshMarks (pool path L).mark) j =
      (localTest path L j).mark := rfl

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
