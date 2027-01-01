/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Emit

/-!
# The first and last actual occurrences of a line

The first round starts at the single-qubit data entry. On the
merged patch the data occupy the existing summand of the enlarged
qubit set. Only the bridge is fresh.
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

open Memory.Extraction (pairRound single Round)

noncomputable def ready : Product K r n k → ℕ
  | .inl (a, _) => Epoch.begins a + span (K + 1)
  | .inr (.inl (a, x)) => Epoch.due (Job.extra a x)
  | .inr (.inr (j, _)) => launch K j + duration K 0

theorem out_time (x : Product K r n k) (q : Q K) : instant (emit x q) + 1 = ready x := by
  rcases x with ⟨a, b⟩|⟨a, x⟩|⟨j, s⟩
  · change Epoch.time (.inl (a, .inr (.inr (side b q, .feedback)))) + 1 = _
    rw [Epoch.port_time, add_assoc]
    rfl
  · exact job_end a (.inr x) q
  change Epoch.time (n := n) (.inr (.inl ((j, s), (leaf K q).1))) + 1 = _
  rw [Epoch.seed_time, add_assoc, leaf_time, ready, duration_leaf]

theorem first_order (T : ℕ) :
    order T ⟨0, nonempty _⟩ = .inl (.inl (0, single)) := by
  change (timeline T)[0]'(by rw [timeline_length]; exact nonempty _) = _
  simp [timeline, Memory.Extraction.clock, List.finRange_succ,
    Memory.Extraction.beats]

variable {P X Z : Type} [Fintype P] [Fintype X] [Fintype Z]
    [DecidableEq P] [DecidableEq X] [DecidableEq Z]

def enter (R : Round P Z X) (T : ℕ) (q : P) : R.Events T :=
  .inl ⟨(0, single), q⟩

theorem entry_time (R : Round P Z X) (T : ℕ) (q : P) :
    (Offset.atScan R T (enter R T q)).val = 0 := by
  change ((order T).symm (.inl (.inl (0, single)))).val = 0
  rw [← first_order, Equiv.symm_apply_apply]

def newInput : Bool → Patches (K + 1) → Local K
  | false, q => .inl (enter (pairRound (K + 1)) (K + 1) q)
  | true, q => .inr (.inl (enter (Merged.checks (K + 1)) (K + 1) (.inl q)))

theorem new_time (b : Bool) (q : Patches (K + 1)) :
    (Calendar.localTime (newInput b q)).val = 0 := by
  cases b <;> rw [newInput, Calendar.localTime] <;> erw [Fin.val_castLE, entry_time]

theorem new_unique {b c : Bool} {q v : Patches (K + 1)}
    (h : newInput b q = newInput c v) : b = c ∧ q = v := by
  cases b <;> cases c
  · exact ⟨rfl, eq_of_heq (Sigma.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2⟩
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  have g := Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h))
  exact ⟨rfl, Sum.inl.inj (eq_of_heq (Sigma.mk.inj g).2)⟩

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
