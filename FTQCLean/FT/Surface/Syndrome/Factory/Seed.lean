/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Born

/-!
# Grow a physical distance-two seed into a factory input

Start with the normalized output of the twenty-five-location raw
encoder. Each growth stage runs both rectangular circuits. The same
seed drives every stage and the final code test.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister

variable {K : ℕ}

abbrev GrowthPath (K : ℕ) := (i : Fin K) → GrowthDraw i.val

noncomputable def history (F : GrowthPath K) : Expansion.History K :=
  fun i => GrowthDraw.lines (F i)

noncomputable def grow (K : ℕ) (F : GrowthPath K) :
    Realization (Expansion.grow K (history F)) := by
  induction K with
  | zero => rw [Expansion.grow]; exact Realization.same _
  | succ k ih =>
    rw [Expansion.grow]
    let f := F (Fin.last k)
    have stage : Realization (GrowthDraw.lines f).process :=
      Realization.replace (GrowthDraw.circuit f) (GrowthDraw.represents f)
    exact (ih (fun i => F i.castSucc)).seq stage

noncomputable def seed (s : LeafDraw K) :
    Realization (Expansion.finished (LeafDraw.history s)) := by
  let P := grow K (LeafDraw.increase s)
  exact ⟨P.op, P.phase, P.eqn⟩

noncomputable def testedSeed (s : LeafDraw K) :=
  (seed s).draw (Raw.Idle.run (LeafDraw.raw s)) (Raw.Idle.run_unit _)

theorem tested_eq (s : LeafDraw K) : testedSeed s =
    terminal (Expansion.finished (LeafDraw.history s)) (Raw.Idle.run (LeafDraw.raw s))
      (Raw.Idle.run_unit _) := (seed s).draw_eq _ _

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
