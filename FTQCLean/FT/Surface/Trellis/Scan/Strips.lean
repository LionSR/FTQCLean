/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Terminal
import FTQCLean.FT.Surface.Live.Relay.Extension

/-!
# The streaming growth terminal

The states for the two half-stages are independent. The strip
terminal computes the two last syndromes from that Bell sheet,
performs the last two updates and applies the gauge corrections.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay.Strip

open Logical Bell CodeGrowth
open Frontier (growX growZ)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T : ℕ} (G : Growth P X Z)

abbrev Books (T : ℕ) := Frontier.State (growX G T) × Frontier.State (growZ G T)

noncomputable def read (o : Expansion.Reports X Z T) : Books G T :=
  ((growX G T).ready (Frontier.mask G.oldZ) (fun i => (o i).1),
    (growZ G T).ready (Frontier.mask G.oldX) (fun i => (o i).2))

noncomputable def gauges (s : Books G T) (r : Bell.Mask P) : Bell.Mask P :=
  let w := words G.toCode r
  let x := (growX G T).finish (Frontier.mask G.oldZ) s.1 w.1
  let z := (growZ G T).finish (Frontier.mask G.oldX) s.2 w.2
  (x + G.gZ (w.1 + G.HZ *ᵥ x), z + G.gX (w.2 + G.HX *ᵥ z))

theorem port (o : Expansion.Reports X Z T) :
    decode G (growX G T).decoder (growZ G T).decoder o = gauges G (read G o) := by
  funext r
  rw [decode, Frontier.growX_port, Frontier.growZ_port, Frontier.Port.last,
    Frontier.Port.last]
  rfl

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay.Strip
