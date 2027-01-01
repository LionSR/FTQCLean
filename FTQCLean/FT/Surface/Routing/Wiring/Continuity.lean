/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Connections
import FTQCLean.FT.Surface.Routing.Resources.Annotated

/-!
# Earlier controller reports determine present contacts

Combine the recursive factory report with the observed controller
outcomes of the padded register. No earlier Kraus index, fault
label or unused factory packet has to be revealed.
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

namespace RunLog

open Sweep.Latency (selectSite)
open Transcript (Log)

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : A n) (fit : Fits n) (hk : 0 < k) (P : Logical.Circuit n Y k) (ω : Ω)
    (v : (sample path L x fit hk P ω).Tape)
    (ψ : Ω) (w : (sample path L x fit hk P ψ).Tape)

noncomputable def answers :=
  Transcript.responses (P.compile selectSite)
    (program path (fuse L) fit ω (initial path L x fit hk P ω v)
      ((roots path (fuse L) ω (initial path L x fit hk P ω v)).value v.2.1)) v.2.2

theorem same (j : Fin (8 * k))
    (e : (answers path L x fit hk P ω v).take j.val =
      (answers path L x fit hk P ψ w).take j.val) :
    (trace path L x fit hk P ω v).1 j = (trace path L x fit hk P ψ w).1 j := by
  have h := Transcript.online (K + 1) (P.compile selectSite)
    (program path (fuse L) fit ω (initial path L x fit hk P ω v)
      ((roots path (fuse L) ω (initial path L x fit hk P ω v)).value v.2.1))
    (program path (fuse L) fit ψ (initial path L x fit hk P ψ w)
      ((roots path (fuse L) ψ (initial path L x fit hk P ψ w)).value w.2.1)) v.2.2 w.2.2 j e
  exact h.1 j le_rfl

def Prior (b : ℕ) :=
  Chip.Histories path L ω (initial path L x fit hk P ω v) (tapes path L x fit hk P ω v)
    ψ (initial path L x fit hk P ψ w) (tapes path L x fit hk P ψ w) b ∧
  ∀ j : Fin (8 * k), boundary K r j ≤ b →
    (answers path L x fit hk P ω v).take j.val = (answers path L x fit hk P ψ w).take j.val

theorem known {b : ℕ} (e : Prior path L x fit hk P ω v ψ w b) :
    Seen b (net path L x fit hk P ω v).board (net path L x fit hk P ψ w).board :=
  Chip.wired_same fit hk path L ω _ _ ψ _ _ _ _ e.1
    (fun j h => same path L x fit hk P ω v ψ w j (e.2 j h))

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
