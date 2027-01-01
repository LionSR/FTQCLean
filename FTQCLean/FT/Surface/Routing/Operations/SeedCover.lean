/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.NativeCover
import FTQCLean.FT.Surface.Routing.Operations.Growth

/-!
# Occupancy of every raw and growth operation

The bare encoder occupies five wires at each layer. Both legs
of its CNOT share one mark. Subsequent alternating strips use
their actual rectangular check sets and Bell terminals.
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

namespace Wiring

namespace Encoder

theorem live (q : Raw.Wire) (i : Fin 6) : edges.live (pin q i) :=
  Part.live piece apart (i := q) (a := i) (chain.live (d := 5) (by decide) i)

theorem gate (j i : Fin 5) : edges.live (PatchWire.gateAt j i) := by
  rw [← PatchWire.raw_gate]
  exact live (Raw.Idle.wires j i) j.succ

theorem cover (x : Raw.Idle.Address) : edges.live (x, false) := by
  rcases x with (q|j)|⟨j, i⟩
  · exact live q 0
  · exact gate j 0
  fin_cases i
  · exact gate j 2
  · exact gate j 3
  exact gate j 4

end Encoder

namespace Growing

open Seed (firstScan secondScan)

theorem first_live (i : Fin K) (e : Wide i.val) : (base K).live (wide i e, false) :=
  Part.live part (disjoint K) (i := some (i, false)) (a := (e, false))
    (Strip.cover (firstScan i) e)

theorem second_live (i : Fin K) (e : Tall i.val) : (base K).live (tall i e, false) :=
  Part.live part (disjoint K) (i := some (i, true)) (a := (e, false))
    (Strip.cover (secondScan i) e)

theorem cover (x : Seed.Sites K) : (edges K).live (x, false) := by
  refine Matching.live.add ?_ (available K)
  rcases x with (a|⟨i, e|e⟩)|⟨⟨i, q|q⟩, p⟩
  · exact Part.live part (disjoint K) (i := none) (a := (a, false)) (Encoder.cover a)
  · exact first_live i (.inl e)
  · exact second_live i (.inl e)
  · exact first_live i (.inr (q, p))
  exact second_live i (.inr (q, p))

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
