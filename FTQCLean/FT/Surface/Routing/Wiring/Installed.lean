/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Movement

/-!
# Native wiring certificate

The register, every attempted distillation, waiting rows, growth,
input prep and reset supplies participate in one matching. The
matching contains exactly the local and cross-device handoffs.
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

structure Installed (C : Flow K r n k) : Prop where
  operands : Carried C
  native : ∀ a b, C.link a b ↔ (base (mode G)).edge a b ∨
    (∃ d, give d = a ∧ take d = b) ∨
    ∃ c ∈ G.board, ∃ q, emit c.src q = a ∧ inlet c.dst c.surgery (c.rename q) = b
  agreed : ∀ c ∈ G.board, mode G c.dst.1 = c.surgery
  supplies : ∀ d, C.link (give d) (take d)
  incoming : ∀ c ∈ G.board, ∀ q,
    C.link (emit c.src q) (inlet c.dst c.surgery (c.rename q))
  product : ∀ x q, C.used (emit x q) ∧ (C.retires (emit x q) ↔ ∀ c ∈ G.board, c.src ≠ x)
  loaded : ∀ s q, C.born (seedPin n s (pins (Growing.initial K) (.inl (.inl q), false)))
  bridge : ∀ i q, C.born (fresh i q) ∧ C.Chain (fresh i q) (endAt i q) ∧
    C.retires (endAt i q)
  bell : ∀ c ∈ G.board, ∀ q,
    let a := c.dst
    let v := c.rename q
    C.Chain (emit c.src q) (pulse a v .readX) ∧ C.retires (pulse a v .readX) ∧
    C.Chain (source a v true) (pulse a v .readZ) ∧ C.retires (pulse a v .readZ) ∧
    C.Chain (source a v false) (emit (.inl a) v) ∧
    (C.retires (emit (.inl a) v) ↔ ∀ u ∈ G.board, u.src ≠ .inl a)
  bellJoint : ∀ i q p, (p = Bell.Pulse.create ∨ p = Bell.Pulse.consume) →
    #(C.layout.qubits (.inl (i, .inr (.inr (q, p))))) = 2
  bareJoint : ∀ i j, #(C.layout.qubits (.inr (.inl (i, .inl (.inl (.inl (.inr j))))))) = 2

theorem installed : Installed G (flow G) where
  operands := carried G
  native := exact_link G
  agreed := agrees G
  supplies := supply_link G
  incoming := contact G
  product x q := ⟨product_used G x q, retirement G x q⟩
  loaded := bare G
  bridge := seam G
  bell := delivered_pair G
  bellJoint := bell_joint G
  bareJoint := bare_joint G

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
