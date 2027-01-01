/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Root

/-!
# The data slots cannot supply any recovery or action

Replacing the input preparation roles does not change the register
program. This separation is needed to use the framed input proof
with the original comparison rows.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

variable (fit : Fits n) (ω : Ω) (v : Stock K r n k)
    (u : RowIndex K r n k → Square (K + 1))

theorem same_protect (j : Fin (8 * k)) (e : Pairs (n + 1) (n / 2))
    (is : List (Fin (n / 2 + 1))) :
    protect e (fun i => bank path L ω (Basis.replace v u) j i.succ) is =
      protect e (fun i => bank path L ω v j i.succ) is := by
  induction is with
  | nil => rw [protect, protect]
  | cons i is ih =>
    rw [protect, protect, ih]
    rfl

theorem same_program (R : Roots K k) :
    program path L fit ω (Basis.replace v u) R = program path L fit ω v R := by
  funext i j a
  unfold program layer guards
  rw [same_protect path L ω v u]
  have f := Basis.same_actual path L ω v u (reserve K r n k (i, 0)) (R i)
  unfold bank
  rw [f]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
