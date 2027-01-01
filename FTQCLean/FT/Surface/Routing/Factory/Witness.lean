/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Assembly

/-!
# Membership and selection in the recursive factory network

The tree contains every child network, every holding pair and
every active round. The last port is determined by the same
acceptance flags that produce the output of the joint draw.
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

variable (P : Plant K r n k t (d + 1))
    (H : Relay.Tree.Ports (d + 1) → Line (K + 1))
    (J : Relay.Tree.Seeds (d + 1) → Leaf K) (v : Tape H J)

noncomputable def built := (assemble (d + 1) P H J v).parcel

theorem attempts (c : Retry) :
    (Bench.result P c (stores P H J v c) (steps H J v c)).net.board ⊆
      (built P H J v).net.board := by
  rw [built, assembly]
  exact Bench.retained P _ _ _ c

theorem subtree (c : Retry) (u : QRM15Point) :
    (children P H J v c u).parcel.net.board ⊆ (built P H J v).net.board :=
  (Bench.attached P c (children P H J v c) u).trans
    ((Bench.earlier P c (stores P H J v c) (steps H J v c)).trans (attempts P H J v c))

theorem holding (c : Retry) (u : QRM15Point) (i : Fin (Hold.delay u)) (b : Bool) :
    let A := children P H J v c u
    (Standby.links P c u A.parcel A.inside).contact (i, b) ∈ (built P H J v).net.board :=
  attempts P H J v c (Bench.earlier P c (stores P H J v c) _
    (Bench.covered P c (children P H J v c) u i b))

noncomputable def runner (c : Retry) :=
  Bench.pipeline P c (stores P H J v c) (steps H J v c)

theorem active (c : Retry) (j : Fin 1146) (i : Fin 6) :
    (runner P H J v c).route.contact (j, i) ∈ (built P H J v).net.board :=
  attempts P H J v c (Bench.running P c (stores P H J v c) _ j i)

theorem consumed (c : Retry) (u : QRM15Point) :
    (runner P H J v c).route.fromPatch (Bench.following u, 0) = Standby.kept P c u :=
  Bench.held_source P c (steps H J v c) (children P H J v c)
    (Bench.loaded_all (panel H) (draws H J) v c) u

theorem winner {c : Retry} (h : Bench.pick (ok H J v) = some c) :
    Bench.option (panel H) (draws H J) v c = some ((Tree.sample (d + 1) H J).value v) ∧
    (built P H J v).source = ((runner P H J v c).final (by decide)).source target := by
  refine ⟨Bench.success (panel H) (draws H J) v h, ?_⟩
  rw [built, assembly, Bench.issue]
  simp only [h]
  rfl

theorem rejected (h : Bench.pick (ok H J v) = none) :
    (Tree.sample (d + 1) H J).value v = Prepared.fallback (panel H) ∧
    (built P H J v).source = Bench.fallback P := by
  refine ⟨Bench.failed (panel H) (draws H J) v h, ?_⟩
  rw [built, assembly, Bench.issue]
  simp only [h]
  rfl

end Foundry

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
