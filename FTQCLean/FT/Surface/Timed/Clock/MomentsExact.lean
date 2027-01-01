/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Offsets

/-!
# Native site offsets agree with the chronological bijection

An occurrence is indexed by the exact position of its layer. The
last scan data slot is followed by the five Bell stages in order.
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

variable (R : Round P Z X)

theorem stage_of (e : Occurrence R Q T) :
    order T (index R T e) = (byTime R Q T e).1 := by
  rcases e with e|⟨q, p⟩
  · have he : order T (index R T (Sum.inl e : Occurrence R Q T)) = .inl (moment R e) :=
      (order T).apply_symm_apply _
    rw [he]
    simp only [moment, byTime, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    cases R.ledgerEquiv T e <;> rfl
  exact pulse_order T p

theorem exact_index (e : Occurrence R Q T) :
    index R T e = (window R Q T e).1 := by
  apply (order T).injective
  rw [stage_of]
  exact ((order T).apply_symm_apply _).symm

theorem load (p : Pulse) (h : stage p = .load) :
    (atPulse T p).val = scan T := by
  simp [atPulse, h, offset]

theorem feedback (T : ℕ) : (atPulse T .feedback).val + 1 = span T := rfl

theorem last_scan (q : P) :
    (atScan R T (.inr q)).val + 1 = scan T := by
  have h : moment R (T := T) (.inr q) = .inr () := rfl
  have c : order T ⟨(T + 1) * 21, by unfold span scan; omega⟩ = .inl (.inr ()) := by
    let i : Fin (span T) := ⟨(T + 1) * 21, by unfold span scan; omega⟩
    change (timeline T)[i.val]'(by rw [timeline_length]; exact i.isLt) = _
    unfold timeline Memory.Extraction.clock
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    have hn := Memory.Extraction.beats_perm.length_eq
    have hc : Memory.Extraction.beats.length = 21 := by
      simpa only [Finset.length_toList, Finset.card_univ, Memory.Extraction.beat_count] using hn
    rw [List.getElem_append_right]
    · simp [i, List.length_product, hc]
    simp [i, List.length_product, hc]
  rw [atScan, h]
  change ((order T).symm (.inl (.inr ()))).val + 1 = scan T
  rw [← c, Equiv.symm_apply_apply]
  rfl

end Offset

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
