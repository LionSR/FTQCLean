/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Register.Chronology

/-!
# Both check streams supply the actual final pulse

The X and Z words are advanced separately. One control layer uses
their two corrected frames on every raw history, whether or not
the fault draw has a sparse-cluster guarantee.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Patch P X Z) (plus : Bool) (d : ℕ)

structure Streaming : Prop where
  x : G.x.Local (!plus) d
  z : G.z.Local plus d
  storage : Nonempty P → Nonempty (G.Registers plus d ↪ (P → Slots d))
  in_time : ∀ (e : G.Registers plus d ↪ (P → Slots d)) r,
    G.answer plus d e ((G.device plus d e r).run ((Fintype.card P + 1) * 21)) =
      G.decision plus d r
  control : ∀ t : Tape P X Z,
    G.decision plus d t =
      (G.x.finish (!plus) d (G.x.drive (!plus) d (fun i => (t i).1) (Fintype.card P + 2)),
        G.z.finish plus d (G.z.drive plus d (fun i => (t i).2) (Fintype.card P + 2)))

theorem streaming (h : Fintype.card P + 1 ≤ 3 * d ^ 2) : G.Streaming plus d :=
  ⟨G.x.locality _ d h, G.z.locality _ d h, G.pack plus d, G.corrected plus d,
    G.decision_eq plus d⟩

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
