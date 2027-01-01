/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Routed

/-!
# Shared wiring before any controller responds

The initial jobs and growth preparations are chosen without
seeing any fault or private measurement. In particular equality
of the histories before the first launch is unconditional.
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

namespace PatchWire

open Calendar (Key)

theorem Foundry.silent {b t d : ℕ} (h : b ≤ t)
    (H : Foundry.Lines K d) (J : Foundry.Leaves K d) (v : (Tree.sample d H J).Tape)
    (R : Foundry.Lines K d) (L : Foundry.Leaves K d) (w : (Tree.sample d R L).Tape) :
    Foundry.Recorded K t b d H J v R L w := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine And.intro (fun c u => ih _ _ _ _ _ _) ?_
    intro c j e
    have := positive K d
    omega

namespace RunLog

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k)
    (x : A n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω) (v : Tape path L x hk P ω) (ψ : Ω) (w : Tape path L x hk P ψ)

theorem initial_history : History path L x hk P ω v ψ w (startupTime K) := by
  constructor
  · intro j
    exact Foundry.silent (Nat.le_add_right _ _) _ _ _ _ _ _
  intro j h
  have := positive K r
  rw [boundary, start] at h
  omega

theorem common (a : Key K r (Pad.width n) k) (ha : Epoch.time a ≤ startupTime K) :
    (plan path L x hk P ω v).layout.qubits a = (plan path L x hk P ψ w).layout.qubits a :=
  online path L x hk P ω v ψ w (initial_history path L x hk P ω v ψ w) a ha

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
