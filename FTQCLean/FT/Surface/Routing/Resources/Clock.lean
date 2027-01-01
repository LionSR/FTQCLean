/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Key
import FTQCLean.FT.Surface.Routing.Resources.Stride

/-!
# The epoch calendar for the complete physical computation

Translate every deadline and occurrence by its epoch origin. The
only timing changes affect spare rows and preparation roles that
the online controller never requests. Even these jobs keep their
full reserved duration and physical fault labels.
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

namespace Epoch

open Calendar (Key)

noncomputable def begins (a : PortIndex K r n k) :=
  origin K (port K r n k a).1 + Calendar.begins Nat.one_pos (port K r n k a).2

noncomputable def beginAt (j : Basis.Slot K r n k) :=
  origin K (job K r n k j).1 + Calendar.beginAt Nat.one_pos (job K r n k j).2

noncomputable def due (j : Basis.Slot K r n k) :=
  origin K (job K r n k j).1 + Calendar.due Nat.one_pos (job K r n k j).2

/-- The pulse at which the controls of slot `j` are read, `21` pulses per cycle of its job. -/
noncomputable def cut (j : Basis.Slot K r n k) :=
  beginAt j + (Fintype.card (Job.Shape j) + 1) * 21

noncomputable def time (x : Key K r n k) :=
  origin K (owner x) + Calendar.instant Nat.one_pos (key K r n k x).2

theorem interval (x : Key K r n k) :
    origin K (owner x) ≤ time x ∧ time x < origin K (owner x) + depth K r 1 :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Calendar.strict Nat.one_pos _) _⟩

theorem before (x : Key K r n k) : time x < depth K r k :=
  (interval x).2.trans_le (deadline _ _ _)

theorem ready (j : Basis.Slot K r n k) :
    beginAt j + Calendar.cost j = due j ∧ due j ≤ depth K r k := by
  rw [beginAt, due, add_assoc, ← same_cost j, Calendar.just_in_time]
  exact ⟨rfl, (Nat.add_le_add_left (Calendar.in_time Nat.one_pos _).2 _).trans (deadline ..)⟩

theorem port_time (a : PortIndex K r n k) (e : Local K) :
    time (.inl (a, e)) = begins a + (Calendar.localTime e).val := by
  rw [time, owner, at_port, begins, add_assoc]
  rfl

theorem seed_time (n : ℕ) (j : Fin (8 * k)) (u : Relay.Tree.Seeds r) (e : Seed.Sites K) :
    time (n := n) (.inr (.inl ((j, u), e))) = launch K j + Calendar.seedTime e := by
  change origin K (split k j).1 + (launch K (split k j).2 + Calendar.seedTime e) = _
  rw [← add_assoc, launch_eq]

theorem job_time (j : Basis.Slot K r n k) (e : (Job.circuit j).Event) :
    time (.inr (.inr ⟨j, e⟩)) = beginAt j + (Calendar.jobTime j e).val := by
  rw [time, owner, at_job, beginAt, add_assoc, ← same_time j e]
  rfl

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
