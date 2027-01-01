/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Round
import FTQCLean.FT.Surface.Timed.Pairs.Pair
import FTQCLean.FT.Surface.Timed.Factory.Strip
import FTQCLean.FT.Surface.Timed.Pairs.Orient

/-!
# Native gate identities with streaming controls

The functions supplied to the two Bell terminals can be computed
before the sheet is available. The bridge is a separate destructive
word. Its Pauli precedes the terminal. The logical sign is available
from the joint checks alone, before the bridge and the sheet.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Memory.Extraction (pairRound GrowthDraw)
open Bell (MemTape MergeTape)
open Timed (pulses lastMark rounds Assigned)
open Noise (bridgeRead)
open DecoderPort

variable {K n m : ℕ}

structure Recovery (s : Line (K + 1)) (l : Timed.Local K → Stamp) : Prop where
  wired : Assigned s l
  hold : ∀ t : MemTape (K + 1) (K + 1),
    s.hold t =
      s.station.native (applyHold ((holdCycle (K + 1) (K + 1)).finish t.1)) (pulses l) t.2 *
        (pa (lastMark s.memory) * rounds (pairRound (K + 1)) s.memory t.1)
  join : ∀ t : MergeTape (K + 1) (K + 1),
    s.join t =
      (s.station.native (applyJoint ((jointCycle (K + 1) (K + 1)).finish t.1.1)) (pulses l) t.2 *
        Pauli.toMatrix (Split.frame t.1.2)) *
          ((bridgeRead t.1.2 * Merged.idle s.merge) *
            runPrefix (attach (K + 1)) (Merged.native s.merge) t.1.1 (Fin.last (K + 1)))

theorem recovery {s : Line (K + 1)} {l : Timed.Local K → Stamp} (a : Assigned s l) :
    Recovery s l :=
  ⟨a, fun t => by rw [a.hold, hold_feedback], fun t => by rw [a.join, joint_feedback]⟩

theorem report (g : Pair n) (t : MergeTape m m) :
    Timed.report (.merge g) t = Frontier.parity ((jointCycle m m).finish t.1.1).2.2 :=
  sign_feedback t

theorem leading (t : MemTape m m) :
    Timed.correction t = applyHold ((holdCycle m m).finish t.1) t.2 + t.2 := by
  rw [Timed.correction, hold_feedback]

theorem trailing (t : MergeTape m m) :
    Timed.lastMerge t = applyJoint ((jointCycle m m).finish t.1.1) t.2 + t.2 := by
  rw [Timed.lastMerge, joint_feedback]

open SurfaceGrowth CodeGrowth
open Expansion.Lines (addZeros addPluses)
open Timed.Seed (firstScan secondScan)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T : ℕ}

noncomputable def expand (G : CodeGrowth.Growth P X Z) (F : Memory.Extraction.Round P Z X)
    (f : Memory.Extraction.Ledger P Z X T) (s : Station P) (l : P → Bell.Pulse → Stamp)
    (r : Relay.Strip.Tape P X Z T) :=
  s.native (Relay.Strip.gauges G ((Relay.Strip.cycle G T).finish r.1)) l r.2 *
    (pa (lastMark f) * rounds F f r.1)

theorem growth {l : Relay.Ledger.SeedSpace K → Stamp} {i : Fin K} {s : Stage i.val}
    (h : Timed.Seed.Connected l i s) (r : Relay.Stage.Tape i.val) :
    s.op r =
      (expand (G₂ (Nat.le_succ (i.val + 1))) (secondScan i.val) (GrowthDraw.b s.scans)
        s.right (fun q t => l (Timed.Seed.second i q t)) r.2 *
          Expansion.fresh (addPluses i.val) true) *
      (expand (G₁ (Nat.le_succ (i.val + 1))) (firstScan i.val) (GrowthDraw.a s.scans)
        s.left (fun q t => l (Timed.Seed.first i q t)) r.1 *
          Expansion.fresh (addZeros i.val) false) := by
  rw [h.expansion]
  simp only [Timed.extension, Frontier.rightX, Frontier.rightZ, Frontier.leftX, Frontier.leftZ,
    Relay.Strip.feedback, expand]

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
