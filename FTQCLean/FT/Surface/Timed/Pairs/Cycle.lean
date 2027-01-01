/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Layer

/-!
# Synchronous six-patch instructions

A two-patch action runs beside two memory pairs. A read recovers
all three pairs and replaces its measured output. This gives a
support comparison with the old staggered cycle for every nonzero
private branch, without equating the two private record laws.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (EndDraw Frame Live MemTape)
open Relay (Packet Follows)
variable {m n w : ℕ}
variable {R : Type} {D : R → EndDraw m}

variable {k : ℕ}

noncomputable def act (s : Ports m) (a : Act 6) : Run 6 m F2 :=
  (guards (w := 2) rfl s a).thenDo (command (s 0) a)

noncomputable def execute : {k : ℕ} → Gadget 6 k → Cycles m k → Run 6 m Unit
  | k, .halt, s => padding 6 k s
  | _, .step a next, s => (act (s 0) a).bind fun b => execute (next b) (fun i => s i.succ)

noncomputable def consume (s : Cycles m 8) (i : Fin 5) (p : Packet m) : Run 6 m Unit :=
  (guards (w := 2) rfl (s 0) (.read 0 .t)).thenDo <| (load (s 0 0) p 5).thenDo <|
    (act (s 1) (.merge (zz i))).bind fun b =>
      execute (afterZZ i b) (fun j => s j.succ.succ)

variable {s : Ports m} {t : Relay.Ports m}

theorem guards_follow (ok : MatchPorts D s t) (a : Act 6) :
    Follows D (guards (w := 2) rfl s a) ((Relay.devices t).sweep 6) :=
  (guards_quiet (w := 2) rfl s t ok a).follows fun _ h =>
    Cycle.sweep_lands (D := Relay.devices t) (fun i => (ok i).row.clear) h

theorem act_follows (ok : MatchPorts D s t) (a : Act 6) :
    Follows D (act s a) ((Relay.devices t).act a) :=
  (guards_follow ok a).seq (command_follows (ok 0) a)

theorem execute_follows (G : Gadget 6 k) (s : Cycles m k) (t : Relay.Cycles m k)
    (ok : ∀ i, MatchPorts D (s i) (t i)) :
    Follows D (execute G s) (Cycle.execute G fun i => Relay.devices (t i)) := by
  induction G with
  | halt => rw [execute, Cycle.execute]; exact padding_follows _ _ _ _ ok
  | step a next ih =>
    rw [execute, Cycle.execute]
    refine Follows.bind (act_follows (ok 0) a) ?_
    exact fun b => ih b (fun i => s i.succ) (fun i => t i.succ) fun i => ok i.succ

theorem consume_follows (s : Cycles m 8) (t : Relay.Cycles m 8)
    (ok : ∀ i, MatchPorts D (s i) (t i)) (i : Fin 5)
    {p : Packet m} {q : Patch m} (hp : p.Carries D q) :
    Follows D (consume s i p) (Factory.consume (fun j => Relay.devices (t j)) i q) := by
  unfold consume Factory.consume
  refine (guards_follow (ok 0) (.read 0 .t)).seq ((load_follows (ok 0 0) hp _).seq ?_)
  refine Follows.bind (act_follows (ok 1) _) ?_
  exact fun b => execute_follows (afterZZ i b) (fun j => s j.succ.succ)
    (fun j => t j.succ.succ) fun j => ok j.succ.succ

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
