/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.PrepNative
import FTQCLean.FT.Surface.Timed.Clock.SeedSites

/-!
# Native expansion from the two wired strips

The strip decoder uses the actual two readouts and scan history.
Its output is the last feedback on the new patch. The next strip
adds product qubits at the first layer of its own scan.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open CodeGrowth SurfaceGrowth
open Memory.Extraction (Round Ledger GrowthDraw)
open Expansion.Lines (addZeros addPluses)
open Bell (Pulse)

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T K : ℕ}

noncomputable def extension (G : Growth P X Z) (F : Round P Z X) (f : Ledger P Z X T)
    (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))
    (s : Station P) (l : P → Pulse → Stamp) (r : Relay.Strip.Tape P X Z T) :=
  s.native (Relay.Strip.decode G dx dz r.1) l r.2 * (pa (lastMark f) * rounds F f r.1)

theorem strip (G : Growth P X Z) (F : Round P Z X) (f : Ledger P Z X T)
    (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))
    (s : Station P) (l : P → Pulse → Stamp) (r : Relay.Strip.Tape P X Z T)
    (h : s.base = Bell.packet l) :
    Strip.circuit G F f dx dz s r = extension G F f dx dz s l r := by
  rw [extension, Station.native_eq _ _ _ _ h, rounds_eq]
  rfl

namespace Seed

variable {l : Relay.Ledger.SeedSpace K → Stamp} {i : Fin K} {s : Stage i.val}

theorem Connected.expansion (h : Connected l i s) (r : Relay.Stage.Tape i.val) :
    s.op r =
      (extension (G₂ (Nat.le_succ (i.val + 1))) (secondScan i.val) (GrowthDraw.b s.scans)
        (Frontier.rightX i.val).decoder (Frontier.rightZ i.val).decoder s.right
        (fun q t => l (second i q t)) r.2 * Expansion.fresh (addPluses i.val) true) *
      (extension (G₁ (Nat.le_succ (i.val + 1))) (firstScan i.val) (GrowthDraw.a s.scans)
        (Frontier.leftX i.val).decoder (Frontier.leftZ i.val).decoder s.left
        (fun q t => l (first i q t)) r.1 * Expansion.fresh (addZeros i.val) false) := by
  rw [Stage.op, Stage.second, Stage.first,
    strip _ _ _ _ _ _ _ _ h.right, strip _ _ _ _ _ _ _ _ h.left]

end Seed

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
