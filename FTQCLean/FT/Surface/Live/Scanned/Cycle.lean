/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Operation

/-!
# Native factory cycles and the adaptive injection

Each active port is accompanied by the existing three memory
processes. Both the parity instrument and the correction conditional
on its bit run on the actual physical records.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet)
open Bell (MergeTape MemTape)

variable {n m k : ℕ}

abbrev Ports (m : ℕ) := Fin 4 → Line m
abbrev Cycles (m k : ℕ) := Fin k → Ports m

def MatchPorts (s : Ports m) (t : Relay.Ports m) := ∀ i, Matches (s i) (t i)

noncomputable def pair (s : Ports m) (n : ℕ) (i : Fin 3) : Run n m Unit :=
  if h : 2 * i.val + 1 < n then
    let f := (s i.succ).memory
    let d := (s i.succ).last
    ⟨MemTape m m, fun _ => (), Bell.recover (Cycle.left n i h) (Cycle.right n i h) f d,
      Bell.recover_tp (Cycle.distinct n i h) f d⟩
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

theorem pair_same (ok : MatchPorts s t) (n : ℕ) (i : Fin 3) :
    SameProcess (pair s n i) (Relay.pair t n i) := by
  rw [pair, Relay.pair]
  split_ifs
  · simp only [(ok i.succ).memory, (ok i.succ).last]
    exact SameProcess.refl _
  · exact SameProcess.refl _

theorem sweep_same (ok : MatchPorts s t) (n : ℕ) :
    SameProcess (sweep s n) (Relay.sweep t n) :=
  (pair_same ok n 0).seq ((pair_same ok n 1).seq (pair_same ok n 2))

theorem act_same (ok : MatchPorts s t) (a : Act n) :
    SameProcess (act s a) (Relay.act t a) :=
  (sweep_same ok n).seq (command_same (ok 0) a)

theorem padding_same (n : ℕ) (k : ℕ) {s : Cycles m k} {t : Relay.Cycles m k}
    (ok : ∀ i, MatchPorts (s i) (t i)) :
    SameProcess (padding n k s) (Relay.padding n k t) := by
  induction k with
  | zero => rw [padding, Relay.padding]; exact SameProcess.refl _
  | succ k ih =>
    rw [padding, Relay.padding]
    exact (sweep_same (ok 0) n).seq (ih (fun i => ok i.succ))

theorem execute_same (G : Gadget n k) {s : Cycles m k} {t : Relay.Cycles m k}
    (ok : ∀ i, MatchPorts (s i) (t i)) :
    SameProcess (execute G s) (Relay.execute G t) := by
  induction G with
  | halt => rw [execute, Relay.execute]; exact padding_same _ _ ok
  | step a next ih =>
    rw [execute, Relay.execute]
    refine SameProcess.bind (act_same (ok 0) a) ?_
    exact fun b => ih b (fun i => ok i.succ)

theorem consume_same {s : Cycles m 8} {t : Relay.Cycles m 8}
    (ok : ∀ i, MatchPorts (s i) (t i)) (i : Fin n)
    {p q : Packet m} (hp : SamePacket p q) :
    SameProcess (consume s i p) (Relay.consume t i q) := by
  unfold consume Relay.consume
  refine (sweep_same (ok 0) _).seq ((load_same (ok 0 0) hp _).seq ?_)
  refine SameProcess.bind (act_same (ok 1) _) ?_
  exact fun b => execute_same (afterZZ i b) fun j => ok j.succ.succ

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
