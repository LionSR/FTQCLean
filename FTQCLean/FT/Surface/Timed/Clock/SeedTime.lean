/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.LocalTime

/-!
# Native positions for every raw and growth site

Five simultaneous preparation sites and five layers containing one
joint gate and three idle sites precede the paired strips. Both
strips include their own detector history and output pulses.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Seeds PortIndex)
open Memory.Extraction (pairRound)

namespace Calendar

open Offset (atPulse atScan)
variable {K r n k m : ℕ} {A B : Type}

open Seed (firstScan secondScan)
open Relay.Ledger.Growth (First Second)

def rawTime : Raw.Idle.Address → Fin 6
  | .inl (.inl _) => 0
  | .inl (.inr i) => i.succ
  | .inr (i, _) => i.succ

def leftLeg (i : Fin K) :
    Occurrence (firstScan i.val) (First i.val) (i.val + 1) → Seed.Sites K
  | .inl e => .inl (.inr ⟨i, .inl e⟩)
  | .inr (q, p) => .inr (⟨i, .inl q⟩, p)

def rightLeg (i : Fin K) :
    Occurrence (secondScan i.val) (Second i.val) (i.val + 1) → Seed.Sites K
  | .inl e => .inl (.inr ⟨i, .inr e⟩)
  | .inr (q, p) => .inr (⟨i, .inr q⟩, p)

noncomputable def seedTime : Seed.Sites K → ℕ
  | .inl (.inl e) => rawTime e
  | .inl (.inr ⟨i, .inl e⟩) =>
    growStart i false + (atScan (firstScan i) (i.val + 1) e).val
  | .inl (.inr ⟨i, .inr e⟩) =>
    growStart i true + (atScan (secondScan i) (i.val + 1) e).val
  | .inr (⟨i, .inl _⟩, p) => growStart i false + (atPulse (i.val + 1) p).val
  | .inr (⟨i, .inr _⟩, p) => growStart i true + (atPulse (i.val + 1) p).val

theorem left_time (i : Fin K) (e : Occurrence (firstScan i.val) (First i.val) (i.val + 1)) :
    seedTime (leftLeg i e) = growStart i false + (window _ _ _ e).1.val := by
  rw [← Offset.exact_index]
  rcases e with _|⟨_, _⟩ <;> rfl

theorem right_time (i : Fin K) (e : Occurrence (secondScan i.val) (Second i.val) (i.val + 1)) :
    seedTime (rightLeg i e) = growStart i true + (window _ _ _ e).1.val := by
  rw [← Offset.exact_index]
  rcases e with _|⟨_, _⟩ <;> rfl

theorem full_strip (i : Fin K) (t : Bool) :
    growStart i t + span (i.val + 1) ≤ duration K r := by
  have a := grow_mono (show i.val + 1 ≤ K from i.isLt)
  obtain ⟨h, h'⟩ := growth_chain i.val
  unfold duration
  cases t <;> omega

theorem in_seed (e : Seed.Sites K) : seedTime e < duration K r := by
  rcases e with (x|⟨i, a|b⟩)|⟨⟨i, q|z⟩, p⟩
  · exact (rawTime x).isLt.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · have ht := (atScan (firstScan i) (i.val + 1) a).isLt
    have u : scan (i.val + 1) ≤ span (i.val + 1) := Nat.le_add_right _ _
    exact (Nat.add_lt_add_left (ht.trans_le u) _).trans_le (full_strip i false)
  · have ht := (atScan (secondScan i) (i.val + 1) b).isLt
    have u : scan (i.val + 1) ≤ span (i.val + 1) := Nat.le_add_right _ _
    exact (Nat.add_lt_add_left (ht.trans_le u) _).trans_le (full_strip i true)
  · exact (Nat.add_lt_add_left (atPulse _ p).isLt _).trans_le (full_strip i false)
  exact (Nat.add_lt_add_left (atPulse _ p).isLt _).trans_le (full_strip i true)

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
