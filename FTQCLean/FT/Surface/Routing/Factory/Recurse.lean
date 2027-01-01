/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Reported

/-!
# Causal wiring along the entire recursive factory

Agreement on reports available at a boundary implies agreement
on all wiring decisions made so far. The selected output and its
frame also agree as soon as their promised delivery time arrives.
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

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Foundry

open Relay (Packet)

theorem stable {b : ℕ} (P : Plant K r n k t d)
    (H : Lines K d) (J : Leaves K d) (v : (Tree.sample d H J).Tape)
    (R : Lines K d) (L : Leaves K d) (w : (Tree.sample d R L).Tape)
    (e : Recorded K t b d H J v R L w) :
    Parcel.Same b (assemble d P H J v).parcel (assemble d P R L w).parcel := by
  induction d with
  | zero => exact ⟨Seen.refl _, fun _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    refine Bench.issue_same P (stores P H J v) (stores P R L w)
      (steps H J v) (steps R L w) (ok H J v) (ok R L w) ?_ (winner_same H J v R L w e)
    intro c
    refine Bench.result_same P c ?_ (issued H J v R L w e c)
    intro u
    have a := ih (P.sub c u) (ports H c u) (leaves J c u)
      (Bench.childTape (panel H) (draws H J) v c u) (ports R c u) (leaves L c u)
      (Bench.childTape (panel R) (draws R L) w c u) (e.1 c u)
    exact Standby.kept_same P c u (children P H J v c u).parcel
      (children P R L w c u).parcel a (children P H J v c u).inside (children P R L w c u).inside

end Foundry

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
