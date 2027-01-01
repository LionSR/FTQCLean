/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Jobs
import FTQCLean.FT.Surface.Prepared.Combined

/-!
# Simultaneous physical charge for every one-report job

Form the comparison pool only after fixing all physical marks and
before any private measurements. Its direct part is the original
circuit. The full joint charge is paid from the original set on
one draw, even on branches the program will never select.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Route.Space K A B)) (L : Ω → Route.Space K A B → Stamp)

noncomputable def localTest (j : Job K A B) :=
  (Job.onlineSupply j).comparison (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j)

noncomputable def pool : Buffer.Test Ω (Route.Space K A B) where
  path ω := (Route.direct path ω).disjSum (univ.sigma fun j => (localTest path L j).path ω)
  mark ω := Sum.elim (Route.directMarks L ω) (fun i => (localTest path L i.1).mark ω i.2)
  fails _ := False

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

theorem joint_charge {ρ : Route.Space K A B → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical r)
    (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (Route.joint (pool path L).path (pool path L).mark) r := by
  let d := Route.residual (pool path L).path (pool path L).mark
  refine Charges.sum pos ?_ (Charges.parallel (fun j ω => support (d ω j)) (fun _ => pos _) ?_)
  · rw [same_direct]
    exact Charges.direct _ _ (fun _ => pos _) (fun _ => (bound _).trans (physical_le hr hu))
  intro j
  unfold d Route.residual Lots.frames
  rw [job_path, job_marks]
  exact (Job.onlineSupply j).paid (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) (fun _ => pos _) (fun _ => bound _) hr hu

theorem transfer {ρ : Route.Space K A B → ℝ} {r b : ℝ} {E : Ω → Prop}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ Initialization.physical (r / 2))
    (hr : 0 ≤ r) (hu : r ≤ 1)
    (w : Witnessed (Route.mixed (pool path L).path (pool path L).mark)
      (fun _ => r) univ E b) : Witnessed path ρ univ E b :=
  (joint_charge path L pos bound (by positivity) (by linarith)).transfer pos
    ((Route.graph K A B).transfer _ (ρ := fun _ => r / 2) (fun _ => by positivity) hr hu
      (fun _ => by simp)
      (Route.cover _ _) w)

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
