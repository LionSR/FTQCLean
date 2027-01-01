/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.MomentsExact
import FTQCLean.FT.Surface.Timed.Clock.Allocation

/-!
# Offsets of every preparation and pair site

Memory and surgery share the terminal timetable. Folded Y inputs
have an additional simultaneous layer of diagonal gates. All other
stabilizer and data jobs finish at the last scan data correction.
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

noncomputable def localTime : Local K → Fin (span (K + 1))
  | .inl e => (atScan (pairRound (K + 1)) (K + 1) e).castLE (Nat.le_add_right _ _)
  | .inr (.inl e) => (atScan (Merged.checks (K + 1)) (K + 1) e).castLE (Nat.le_add_right _ _)
  | .inr (.inr (_, p)) => atPulse (K + 1) p

def memorySite : Occurrence (pairRound (K + 1)) (Patches (K + 1)) (K + 1) ↪ Local K :=
  (.refl _ : Recovery K ↪ Recovery K).sumMap (Layout.right _ _)

def mergeSite : Occurrence (Merged.checks (K + 1)) (Patches (K + 1)) (K + 1) ↪ Local K :=
  Layout.right _ _

theorem memory_time (e : Occurrence (pairRound (K + 1)) (Patches (K + 1)) (K + 1)) :
    localTime (memorySite e) = (window _ _ _ e).1 := by
  rw [← Offset.exact_index]
  rcases e with _|⟨_, _⟩ <;> rfl

theorem merge_time (e : Occurrence (Merged.checks (K + 1)) (Patches (K + 1)) (K + 1)) :
    localTime (mergeSite e) = (window _ _ _ e).1 := by
  rw [← Offset.exact_index]
  rcases e with _|⟨_, _⟩ <;> rfl

noncomputable def patchTime {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X]
    [DecidableEq X] [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z)
    (e : G.Location) : Fin (scan (Fintype.card P)) := atScan G.R (Fintype.card P) e

noncomputable def kindTime (m : ℕ) (x : Kind) : (x.prepare m).Event →
    Fin (scan (Fintype.card (SurfaceQubit m)) + extraBeat x) := by
  cases x with
  | basis b =>
    let t := scan (Fintype.card (SurfaceQubit m))
    have h : t = t + extraBeat (.basis b) := by rw [extraBeat, add_zero]
    exact fun e => (patchTime (square m) e).cast h
  | y =>
    rw [extraBeat]
    exact Sum.elim (fun e => (patchTime (square m) e).castSucc) (fun _ => Fin.last _)

noncomputable def jobTime (j : Job K A B) : (Job.circuit j).Event → Fin (cost j) := by
  rcases j with ⟨a, x⟩|⟨b, i, p, _|_⟩
  · exact kindTime (K + 1) (purpose x)
  · rw [cost, extra, add_zero]
    exact patchTime (Job.wide i)
  rw [cost, extra, add_zero]
  exact patchTime (Job.tall i)

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
