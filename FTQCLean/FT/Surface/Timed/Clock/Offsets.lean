/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Window

/-!
# Positions of scan events and feedback on the native clock

All coordinates are zero-based. Pulse offsets are shared by
memory, growth, surgery and the detector even though the scan
shapes differ.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Memory.Extraction (Moment Round clock_length)
open Bell (Pulse)
open Bell.Native (Stage)

namespace Offset

variable {T K : ℕ} {P Z X Q : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X]

theorem inside (x : Moment T) : ((order T).symm (.inl x)).val < scan T := by
  let i := (order T).symm (.inl x)
  have h : (timeline T)[i.val]'(by rw [timeline_length]; exact i.isLt) = .inl x :=
    (order T).apply_symm_apply _
  by_contra! he
  have ht : ((Memory.Extraction.clock T).map
      (Sum.inl : Moment T → When T)).length ≤ i.val := by
    rw [List.length_map, clock_length]
    exact he
  unfold timeline at h
  rw [List.getElem_append_right ht, List.getElem_map] at h
  exact Sum.inr_ne_inl h

noncomputable def atMoment (x : Moment T) : Fin (scan T) :=
  ⟨((order T).symm (.inl x)).val, inside x⟩

def offset : Bell.Native.Stage → Fin 5
  | .load => 0
  | .create => 1
  | .consume => 2
  | .read => 3
  | .feedback => 4

def atPulse (T : ℕ) (p : Pulse) : Fin (span T) :=
  ⟨scan T + (offset (stage p)).val, Nat.add_lt_add_left (offset _).isLt _⟩

theorem pulse_order (T : ℕ) (p : Pulse) :
    order T (atPulse T p) = .inr (stage p) := by
  let i := atPulse T p
  have ht : ((Memory.Extraction.clock T).map
      (Sum.inl : Moment T → When T)).length = scan T := by
    rw [List.length_map, clock_length]
    rfl
  have he : ((Memory.Extraction.clock T).map
      (Sum.inl : Moment T → When T)).length ≤ i.val := ht.trans_le (Nat.le_add_right _ _)
  change (timeline T)[i.val]'(by rw [timeline_length]; exact i.isLt) = _
  unfold timeline
  rw [List.getElem_append_right he, List.getElem_map]
  have hn : i.val - ((Memory.Extraction.clock T).map
      (Sum.inl : Moment T → When T)).length = (offset (stage p)).val := by
    rw [ht]
    exact Nat.add_sub_cancel_left _ _
  simp only [hn]
  cases p <;> rfl

variable (R : Round P Z X)

noncomputable def moment (e : R.Events T) : Moment T :=
  match R.ledgerEquiv T e with
  | .inl ⟨a, _⟩ => .inl a
  | .inr _ => .inr ()

noncomputable def atScan (T : ℕ) (e : R.Events T) := atMoment (moment R e)

noncomputable def index (T : ℕ) : Occurrence R Q T → Fin (span T)
  | .inl e => (atScan R T e).castLE (Nat.le_add_right _ _)
  | .inr (_, p) => atPulse T p

end Offset

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
