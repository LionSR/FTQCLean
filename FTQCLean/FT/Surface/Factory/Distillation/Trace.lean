/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Probe

/-!
# A fixed trace for a six-patch distillation circuit

Each tick consists of a noisy sweep and at most one active operation.
A tagged tick consumes the indicated child after the sweep. All
other active operations use Clifford hardware. The same trace works
for every branch, including steps taken only for padding.

A tick is a register instruction in this model. Its implementation
can itself require many physical layers.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Timing

variable {m k : ℕ} {A B : Type}

abbrev Slot := ActiveAddr × Option QRM15Point
abbrev Ports (m : ℕ) := ActiveAddr → Cycle m

/-- One implementation for the entire family of possible supplies.
Only a load can inspect a child. In particular, the next instruction
cannot depend on a child that has not yet reached its load tick.
A bind has the same continuation trace for every observed value. -/
inductive Trace (D : Ports m) :
    {A : Type} → List Slot → (Children m → Run 6 m A) → Prop
  | ret {A : Type} (a : A) : Trace D [] (fun _ => Process.ret _ a)
  | pad (i : ActiveAddr) : Trace D [(i, none)] (fun _ => (D i).sweep 6)
  | act (i : ActiveAddr) (a : Act 6) (free : Device.Clifford a) :
      Trace D [(i, none)] (fun _ => (D i).act a)
  | load {A : Type} {l : List Slot} {K : Children m → Run 6 m A} (i : ActiveAddr) (u : QRM15Point)
      (h : Trace D l K) :
      Trace D ((i, some u) :: l)
        (fun p => ((D i).sweep 6).thenDo ((loadChild (D i 0) (p u) 5).thenDo (K p)))
  | bind {A B : Type} {l r : List Slot} {K : Children m → Run 6 m A}
      {L : A → Children m → Run 6 m B}
      (h : Trace D l K) (g : ∀ a, Trace D r (L a)) :
      Trace D (l ++ r) (fun p => (K p).bind fun a => L a p)

variable {D : Ports m} {l r : List Slot}

theorem Trace.seq {K : Children m → Run 6 m A} {L : Children m → Run 6 m B}
    (h : Trace D l K) (g : Trace D r L) :
    Trace D (l ++ r) (fun p => (K p).thenDo (L p)) := .bind (L := fun _ => L) h (fun _ => g)

def slots (b : Fin k → ActiveAddr) : List Slot :=
  (List.finRange k).map (fun j => (b j, none))

theorem slots_succ (b : Fin (k + 1) → ActiveAddr) :
    slots b = (b 0, none) :: slots (fun j : Fin k => b j.succ) := by
  simp [slots, List.finRange_succ, Function.comp_def]

variable (D : Ports m)

theorem padding_trace (b : Fin k → ActiveAddr) :
    Trace D (slots b) (fun _ => Cycle.padding 6 k (fun j => D (b j))) := by
  induction k with
  | zero =>
    simp only [slots, List.finRange_zero, List.map_nil, Cycle.padding]
    exact .ret _
  | succ k ih =>
    rw [Cycle.padding, slots_succ]
    exact (Trace.pad (D := D) (b 0)).seq (ih fun j => b j.succ)

theorem execute_trace (b : Fin k → ActiveAddr) (G : Gadget 6 k) (free : Device.Free G) :
    Trace D (slots b) (fun _ => Cycle.execute G (fun j => D (b j))) := by
  induction G with
  | halt => rw [Cycle.execute]; exact padding_trace D b
  | step a next ih =>
    rw [Device.Free] at free
    rw [Cycle.execute, slots_succ]
    exact .bind (.act (b 0) a free.1) (fun t => ih t (fun j => b j.succ) (free.2 t))

noncomputable def moves (b : MoveAddr → ActiveAddr) : List Slot :=
  (b (.inl ()), none) :: (univ : Finset (Fin 4)).toList.flatMap
    (fun i => slots fun j : Fin 8 => b (.inr (i, j)))

theorem toggles_trace (b : ToggleAddr → ActiveAddr) (u : QRM15Point) (is : List (Fin 4)) :
    Trace D (is.flatMap fun i => slots fun j : Fin 8 => b (i, j))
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
    Trace D (moves b) (fun _ => compute (fun j => D (b j)) u) := by
  exact (Trace.act (D := D) (b (.inl ()))
    (.gate .x 1 0 (Fin.succ_ne_zero (0 : Fin 5))) trivial).seq
      (toggles_trace D (fun a => b (.inr a)) u _)

def injection (b : Fin 8 → ActiveAddr) (u : QRM15Point) : List Slot :=
  (b 0, some u) :: slots (fun j : Fin 7 => b j.succ)

theorem consume_trace (b : Fin 8 → ActiveAddr) (u : QRM15Point) :
    Trace D (injection b u) (fun p => consume (fun j => D (b j)) 0 (p u)) := by
  simp only [injection, slots_succ, consume]
  refine Trace.load (b 0) u ?_
  have h := Trace.act (D := D) (b 1) (.merge (zz (0 : Fin 5))) trivial
  exact h.bind (L := fun t _ => Cycle.execute (afterZZ (0 : Fin 5) t)
      (fun j => D (b j.succ.succ))) fun t =>
    execute_trace D (fun j => b j.succ.succ) _ (afterZZ_free _ t)

noncomputable def column (u : QRM15Point) : List Slot :=
  moves (fun j => .inl (u, .inl j)) ++
    (injection (fun j => .inl (u, .inr (.inl j))) u ++
      moves (fun j => .inl (u, .inr (.inr j))))

theorem column_trace (u : QRM15Point) :
    Trace D (column u) (fun p => segment (fun j => D (.inl (u, j))) u (p u)) :=
  (compute_trace D (fun j => .inl (u, .inl j)) u).seq
    ((consume_trace D (fun j => .inl (u, .inr (.inl j))) u).seq
      (compute_trace D (fun j => .inl (u, .inr (.inr j))) u))

theorem accumulate_trace (us : List QRM15Point) :
    Trace D (us.reverse.flatMap column) (fun p => accumulate (fun j => D (.inl j)) p us) := by
  induction us with
  | nil => simp only [accumulate, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons u us ih =>
    simp only [accumulate, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact ih.seq (column_trace D u)

def check (i : Fin 4) : List Slot :=
  slots (fun j : Fin 8 => .inr (i, .inl j)) ++ [(.inr (i, .inr ()), none)]

theorem probe_trace (i : Fin 4) :
    Trace D (check i) (fun _ => probe (fun j => D (.inr j)) i) := by
  rw [check, probe]
  refine Trace.seq (execute_trace D (fun j => .inr (i, .inl j))
    (Logical.Gate.had i.succ).gadget ?_) ?_
  · simp [Logical.Gate.gadget, Device.Free, Device.Clifford]
  · exact .act _ (.read i.succ.succ .zero) (by simp [Device.Clifford])

theorem probes_trace (is : List (Fin 4)) :
    Trace D (is.reverse.flatMap check) (fun _ => probes (fun j => D (.inr j)) is) := by
  induction is with
  | nil => rw [probes, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons i is ih =>
    rw [probes, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    exact .bind ih fun y => .bind (probe_trace D i) fun b => .ret _

noncomputable def schedule : List Slot :=
  (univ : Finset QRM15Point).toList.reverse.flatMap column ++
    (univ : Finset (Fin 4)).toList.reverse.flatMap check

def ports (F : Addr → Device m) : Ports m := fun j i => F (.inl (j, i))

theorem round_trace (F : Addr → Device m) :
    Trace (ports F) schedule (round F) :=
  (accumulate_trace (ports F) _).seq (probes_trace (ports F) _)

end Timing

end LatticeSurgery.Seam.Parallel.Register.Factory
