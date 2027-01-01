/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Steps

/-!
# Resolving the selector and the observed round on a retry tape

Use the original joint draw. In particular the child tape comes
from the first component of its hold draw. The candidate tape
and the selected physical index are both taken from this history.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Relay (Supplies)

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

namespace Bench

open Relay (Packet)

variable {m : ℕ} (S : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m))
    (v : (retry S C).Tape)

noncomputable def childTape (c : Retry) (u : QRM15Point) : (C c u).Tape :=
  ((v c).1 u).1

noncomputable def supplies (c : Retry) : Supplies m :=
  (Draw.all (Storage.prepare (S c) (C c))).value (v c).1

noncomputable def measured (c : Retry) : (round (S c) (supplies S C v c)).Tape :=
  (v c).2.1

noncomputable def actions (c : Retry) : Fin 1146 → Step 6 :=
  execute (S c) (supplies S C v c) (measured S C v c)

theorem loaded_all (c : Retry) : Loads (actions S C v c) :=
  installs (S c) _ _

noncomputable def option (c : Retry) := (attempt (S c) (C c)).value (v c)

noncomputable def accepted (c : Retry) := (option S C v c).isSome

theorem rejects (c : Retry) :
    accepted S C v c = false ↔ (round (S c) (supplies S C v c)).value (measured S C v c) ≠ 0 := by
  rw [accepted, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  exact candidate_flag (S c) (supplies S C v c) (v c).2

theorem success {c : Retry} (h : pick (accepted S C v) = some c) :
    option S C v c = some ((retry S C).value v) := by
  change option S C v c = some (Prepared.first (Prepared.fallback S) (option S C v))
  rw [selection]
  have a := chosen _ h
  change (option S C v c).isSome = true at a
  change pick (fun i => (option S C v i).isSome) = some c at h
  rw [h]
  cases e : option S C v c <;> simp_all

theorem failed (h : pick (accepted S C v) = none) :
    (retry S C).value v = Prepared.fallback S := by
  change Prepared.first _ (option S C v) = _
  rw [selection]
  change pick (fun i => (option S C v i).isSome) = none at h
  rw [h]

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
