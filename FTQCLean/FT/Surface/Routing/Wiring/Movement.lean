/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Exact

/-!
# Continuous paths of physical qubits

Every used operand lies between a birth and a retirement on one
carrier. Intervening times all have ledger entries. Reusing the
same physical label for a new qubit requires the old qubit to
have retired. A joint location is counted once.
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

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

open PatchWire (Network Cable)

variable (G : Network K r n k)

structure Carried (C : Flow K r n k) : Prop where
  occupied : ∀ x, C.used (x, false)
  arity : ∀ x, 1 ≤ #(C.layout.qubits x) ∧ #(C.layout.qubits x) ≤ 2
  coupled : ∀ x, C.used (x, true) → #(C.layout.qubits x) = 2
  distinct : ∀ ⦃a b⦄, instant a = instant b → C.wire a = C.wire b → a = b
  moves : ∀ ⦃a b⦄, C.link a b → C.wire b = C.wire a
  lifetime : ∀ ⦃a⦄, C.used a →
    ∃ b d, C.born b ∧ C.retires d ∧ C.Chain b a ∧ C.Chain a d ∧
      C.wire b = C.wire a ∧ C.wire a = C.wire d ∧
        ∀ t, instant b ≤ t → t ≤ instant d →
          ∃ u, C.used u ∧ instant u = t ∧ C.wire u = C.wire a
  reuse : ∀ ⦃a b c⦄, C.Chain a b → C.born c → a ≠ c → instant a ≤ instant c →
    C.wire a = C.wire c → instant b < instant c

theorem carried : Carried (flow G) where
  occupied := occupied G
  arity := size G
  coupled := joint G
  distinct _ _ := (flow G).distinct
  moves _ _ := (flow G).handoff
  lifetime _ := (flow G).end_to_end
  reuse _ _ _ := (flow G).retire_before_reuse

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
