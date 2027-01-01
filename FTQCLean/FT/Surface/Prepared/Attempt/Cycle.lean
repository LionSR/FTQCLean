/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Command

/-!
# Factory cycles on prepared ports

Each cycle retains the three memory locations and one active
instruction from the protected schedule. Consuming a child loads
it before the ZZ merge. No feed-forward path skips its padding.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Bell (EndDraw MemTape)
open Scanned (SameProcess)
open Relay (Follows Packet)
open Memory.Extraction (DeviceDraw)

variable {m n k : ℕ} {R : Type} {D : R → EndDraw m}

abbrev Ports (m : ℕ) := Fin 4 → Line m
abbrev Cycles (m k : ℕ) := Fin k → Ports m

def MatchPorts (D : R → EndDraw m) (s : Ports m) (t : Relay.Ports m) :=
  ∀ i, Valid D (s i) (t i)

noncomputable def pair (s : Ports m) (n : ℕ) (i : Fin 3) : Run n m Unit :=
  if h : 2 * i.val + 1 < n then
    ⟨MemTape m m, fun _ => (), (s i.succ).recover (Cycle.left n i h) (Cycle.right n i h),
      (s i.succ).recover_tp (Cycle.distinct n i h)⟩
  else Process.ret _ ()

noncomputable def sweep (s : Ports m) (n : ℕ) : Run n m Unit :=
  (pair s n 0).thenDo ((pair s n 1).thenDo (pair s n 2))

noncomputable def act (s : Ports m) (a : Act n) : Run n m F2 :=
  (sweep s n).thenDo (command (s 0) a)

noncomputable def padding (n : ℕ) : (k : ℕ) → Cycles m k → Run n m Unit
  | 0, _ => Process.ret _ ()
  | k + 1, s => (sweep (s 0) n).thenDo (padding n k fun i => s i.succ)

noncomputable def execute : {k : ℕ} → Gadget n k → Cycles m k → Run n m Unit
  | k, .halt, s => padding n k s
  | _, .step a next, s => (act (s 0) a).bind fun b => execute (next b) (fun i => s i.succ)

noncomputable def consume (s : Cycles m 8) (i : Fin n) (p : Packet m) : Run (n + 1) m Unit :=
  (sweep (s 0) (n + 1)).thenDo <| (load (s 0 0) p n).thenDo <|
    (act (s 1) (.merge (zz i))).bind fun b =>
      execute (afterZZ i b) (fun j => s j.succ.succ)

variable {s : Ports m} {t : Relay.Ports m}

theorem pair_same (ok : MatchPorts D s t) (n : ℕ) (i : Fin 3) :
    SameProcess (pair s n i) (Relay.pair t n i) := by
  rw [pair, Relay.pair]
  split_ifs with h
  · exact ⟨.refl (MemTape m m), fun r => ⟨rfl, (ok i.succ).recover
      (Cycle.left n i h) (Cycle.right n i h) r⟩⟩
  exact SameProcess.refl _

theorem sweep_follows (ok : MatchPorts D s t) (n : ℕ) :
    Follows D (sweep s n) ((Relay.devices t).sweep n) :=
  follows_of_same ((pair_same ok n 0).seq ((pair_same ok n 1).seq (pair_same ok n 2)))
    (Relay.sweep_follows (fun i => (ok i).row) _)

theorem act_follows (ok : MatchPorts D s t) (a : Act n) :
    Follows D (act s a) ((Relay.devices t).act a) :=
  (sweep_follows ok n).seq (command_follows (ok 0) a)

theorem padding_follows (n : ℕ) (k : ℕ) (s : Cycles m k) (t : Relay.Cycles m k)
    (ok : ∀ i, MatchPorts D (s i) (t i)) :
    Follows D (padding n k s) (Cycle.padding n k fun i => Relay.devices (t i)) := by
  induction k with
  | zero => rw [padding, Cycle.padding]; exact Follows.same _
  | succ k ih =>
    rw [padding, Cycle.padding]
    exact (sweep_follows (ok 0) n).seq (ih (fun i => s i.succ) (fun i => t i.succ)
      (fun i => ok i.succ))

theorem execute_follows (G : Gadget n k) (s : Cycles m k) (t : Relay.Cycles m k)
    (ok : ∀ i, MatchPorts D (s i) (t i)) :
    Follows D (execute G s) (Cycle.execute G fun i => Relay.devices (t i)) := by
  induction G with
  | halt => rw [execute, Cycle.execute]; exact padding_follows _ _ _ _ ok
  | step a next ih =>
    rw [execute, Cycle.execute]
    refine Follows.bind (act_follows (ok 0) a) ?_
    exact fun b => ih b (fun i => s i.succ) (fun i => t i.succ) fun i => ok i.succ

theorem consume_follows (s : Cycles m 8) (t : Relay.Cycles m 8)
    (ok : ∀ i, MatchPorts D (s i) (t i)) (i : Fin n)
    {p : Packet m} {q : Patch m} (hp : p.Carries D q) :
    Follows D (consume s i p) (Factory.consume (fun j => Relay.devices (t j)) i q) := by
  unfold consume Factory.consume
  refine (sweep_follows (ok 0) _).seq ((load_follows (ok 0 0) hp _).seq ?_)
  refine Follows.bind (act_follows (ok 1) _) ?_
  exact fun b => execute_follows (afterZZ i b) (fun j => s j.succ.succ)
    (fun j => t j.succ.succ) fun j => ok j.succ.succ

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
