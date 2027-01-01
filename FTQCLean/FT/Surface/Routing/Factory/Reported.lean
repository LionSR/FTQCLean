/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Issued

/-!
# Which factory responses have been reported by a layer

Each instruction publishes its controller bit at its end.
A load or idle uses a deterministic dummy. Histories include
all descendants and all retries, regardless of later selection.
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

abbrev Lines (K d : ℕ) := Relay.Tree.Ports d → Line (K + 1)
abbrev Leaves (K d : ℕ) := Relay.Tree.Seeds d → Leaf K

variable (H : Lines K (d + 1)) (J : Leaves K (d + 1)) (v : Tape H J)

noncomputable def reported := Bench.signals (panel H) (draws H J) v

theorem length (c : Retry) : (reported H J v c).length = 1146 :=
  ((Bench.Program.program (K + 1)).aligned (Clock.ports (panel H c))
    (Bench.supplies (panel H) (draws H J) v c)
    (Bench.measured (panel H) (draws H J) v c)).2.trans Timing.length

def Recorded (K t b : ℕ) : (d : ℕ) →
    (F : Lines K d) → (I : Leaves K d) → (Tree.sample d F I).Tape →
    (R : Lines K d) → (L : Leaves K d) → (Tree.sample d R L).Tape → Prop
  | 0, _, _, _, _, _, _ => True
  | d + 1, F, I, u, R, L, w =>
    (∀ c i, Recorded K t b d
      (ports F c i) (leaves I c i) (Bench.childTape (panel F) (draws F I) u c i)
      (ports R c i) (leaves L c i) (Bench.childTape (panel R) (draws R L) w c i)) ∧
    ∀ c j, t + duration K d + j * span (K + 1) ≤ b →
      (reported F I u c).take j = (reported R L w c).take j

variable (R : Lines K (d + 1)) (L : Leaves K (d + 1)) (w : Tape R L) {b : ℕ}

theorem completed (e : Recorded K t b (d + 1) H J v R L w)
    (h : t + duration K (d + 1) ≤ b) : reported H J v = reported R L w := by
  funext c
  have g := e.2 c 1146 ((Bench.ends K d t).trans_le h)
  rwa [List.take_of_length_le (length H J v c).le, List.take_of_length_le (length R L w c).le]
    at g

theorem issued (e : Recorded K t b (d + 1) H J v R L w)
    (c : Retry) (j : Fin 1146) (h : cut K (t + duration K d) 1146 j ≤ b) :
    steps H J v c j = steps R L w c j := by
  exact Bench.decisions (panel H) (draws H J) v (panel R) (draws R L) w c j (e.2 c j h)

theorem winner_same (e : Recorded K t b (d + 1) H J v R L w)
    (h : t + duration K (d + 1) ≤ b) : Bench.pick (ok H J v) = Bench.pick (ok R L w) :=
  Bench.winner (panel H) (draws H J) v (panel R) (draws R L) w (completed H J v R L w e h)

end Foundry

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
