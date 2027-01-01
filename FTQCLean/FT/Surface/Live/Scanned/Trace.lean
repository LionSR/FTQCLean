/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Output

/-!
# The native packet circuit follows the fixed injection calendar

The trace is about the actual native processes on every draw.
The same list of addresses works for each feed-forward outcome.
In particular no operation can inspect a child before its assigned
load tick.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Supplies)

namespace Clock

variable {m k : ℕ} {A B : Type}

abbrev Active (m : ℕ) := ActiveAddr → Ports m

/-- One implementation for the entire family of possible supplies.
Only a load can inspect a child. In particular, the next instruction
cannot depend on a child that has not yet reached its load tick.
A bind has the same continuation trace for every observed value. -/
inductive Trace (D : Active m) :
    {A : Type} → List Timing.Slot → (Supplies m → Run 6 m A) → Prop
  | ret {A : Type} (a : A) : Trace D [] (fun _ => Process.ret _ a)
  | pad (i : ActiveAddr) : Trace D [(i, none)] (fun _ => sweep (D i) 6)
  | act (i : ActiveAddr) (a : Act 6) (free : Device.Clifford a) :
      Trace D [(i, none)] (fun _ => act (D i) a)
  | load {A : Type} {l : List Timing.Slot} {K : Supplies m → Run 6 m A} (i : ActiveAddr)
      (u : QRM15Point)
      (h : Trace D l K) :
      Trace D ((i, some u) :: l)
        (fun p => (sweep (D i) 6).thenDo ((load (D i 0) (p u) 5).thenDo (K p)))
  | bind {A B : Type} {l r : List Timing.Slot} {K : Supplies m → Run 6 m A}
      {L : A → Supplies m → Run 6 m B}
      (h : Trace D l K) (g : ∀ a, Trace D r (L a)) :
      Trace D (l ++ r) (fun p => (K p).bind fun a => L a p)

variable {D : Active m} {l r : List Timing.Slot}

theorem Trace.seq {K : Supplies m → Run 6 m A} {L : Supplies m → Run 6 m B}
    (h : Trace D l K) (g : Trace D r L) :
    Trace D (l ++ r) (fun p => (K p).thenDo (L p)) := .bind (L := fun _ => L) h (fun _ => g)

variable (D : Active m)

theorem padding_trace (b : Fin k → ActiveAddr) :
    Trace D (Timing.slots b) (fun _ => padding 6 k (fun j => D (b j))) := by
  induction k with
  | zero =>
    simp only [Timing.slots, List.finRange_zero, List.map_nil, padding]
    exact .ret _
  | succ k ih =>
    rw [padding, Timing.slots_succ]
    exact (Trace.pad (D := D) (b 0)).seq (ih fun j => b j.succ)

theorem execute_trace (b : Fin k → ActiveAddr) (G : Gadget 6 k) (free : Device.Free G) :
    Trace D (Timing.slots b) (fun _ => execute G (fun j => D (b j))) := by
  induction G with
  | halt => rw [execute]; exact padding_trace D b
  | step a next ih =>
    rw [Device.Free] at free
    rw [execute, Timing.slots_succ]
    exact .bind (.act (b 0) a free.1) (fun t => ih t (fun j => b j.succ) (free.2 t))

theorem toggles_trace (b : ToggleAddr → ActiveAddr) (u : QRM15Point) (is : List (Fin 4)) :
    Trace D (is.flatMap fun i => Timing.slots fun j : Fin 8 => b (i, j))
      (fun _ => toggles (fun a => D (b a)) u is) := by
  induction is with
  | nil => rw [toggles, List.flatMap_nil]; exact .ret _
  | cons i is ih =>
    rw [toggles, List.flatMap_cons]
    refine Trace.seq ?_ ih
    rw [toggle]
    split_ifs
    · exact padding_trace D _
    · refine execute_trace D (fun j => b (i, j))
        (Logical.Gate.cnot i.succ 0 (Fin.succ_ne_zero i)).gadget ?_
      simp [Logical.Gate.gadget, Gadget.cnot, Device.Free, Device.Clifford]

theorem compute_trace (b : MoveAddr → ActiveAddr) (u : QRM15Point) :
    Trace D (Timing.moves b) (fun _ => compute (fun j => D (b j)) u) := by
  exact (Trace.act (D := D) (b (.inl ()))
    (.gate .x 1 0 (Fin.succ_ne_zero (0 : Fin 5))) trivial).seq
      (toggles_trace D (fun a => b (.inr a)) u _)

theorem consume_trace (b : Fin 8 → ActiveAddr) (u : QRM15Point) :
    Trace D (Timing.injection b u) (fun p => consume (fun j => D (b j)) 0 (p u)) := by
  simp only [Timing.injection, Timing.slots_succ, consume]
  refine Trace.load (b 0) u ?_
  have h := Trace.act (D := D) (b 1) (.merge (zz (0 : Fin 5))) trivial
  exact h.bind (L := fun t _ => execute (afterZZ (0 : Fin 5) t)
      (fun j => D (b j.succ.succ))) fun t =>
    execute_trace D (fun j => b j.succ.succ) _ (afterZZ_free _ t)

theorem column_trace (u : QRM15Point) :
    Trace D (Timing.column u) (fun p => segment (fun j => D (.inl (u, j))) u (p u)) :=
  (compute_trace D (fun j => .inl (u, .inl j)) u).seq
    ((consume_trace D (fun j => .inl (u, .inr (.inl j))) u).seq
      (compute_trace D (fun j => .inl (u, .inr (.inr j))) u))

theorem accumulate_trace (us : List QRM15Point) :
    Trace D (us.reverse.flatMap Timing.column)
      (fun p => accumulate (fun j => D (.inl j)) p us) := by
  induction us with
  | nil => simp only [accumulate, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons u us ih =>
    simp only [accumulate, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact ih.seq (column_trace D u)

theorem probe_trace (i : Fin 4) :
    Trace D (Timing.check i) (fun _ => probe (fun j => D (.inr j)) i) := by
  rw [Timing.check, probe]
  refine Trace.seq (execute_trace D (fun j => .inr (i, .inl j))
    (Logical.Gate.had i.succ).gadget ?_) ?_
  · simp [Logical.Gate.gadget, Device.Free, Device.Clifford]
  · exact .act _ (.read i.succ.succ .zero) (by simp [Device.Clifford])

theorem probes_trace (is : List (Fin 4)) :
    Trace D (is.reverse.flatMap Timing.check) (fun _ => probes (fun j => D (.inr j)) is) := by
  induction is with
  | nil => rw [probes, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons i is ih =>
    rw [probes, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    exact .bind ih fun y => .bind (probe_trace D i) fun b => .ret _

def ports (F : Panel m) : Active m := fun j i => F (.inl (j, i))

theorem round_trace (F : Panel m) :
    Trace (ports F) Timing.schedule (round F) :=
  (accumulate_trace (ports F) _).seq (probes_trace (ports F) _)

end Clock

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
