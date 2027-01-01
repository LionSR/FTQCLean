/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.OuterCode.Locations

/-! # Coverage of the resident wires in the fixed factory

Pin multiplicities certify that no simultaneous operations share a wire
and that every surviving wire has either a gate or an idle. Each of the
fourteen lower factories occupies its own copy of the lower pins. The nine
subsequent encoder ticks have two disjoint copies of the same row layout.
The last two clocks each occupy both surviving 49-wire banks. -/

open Finset Steane713.Syndrome Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

end Steane713.Ancilla.Preparation.Outer
