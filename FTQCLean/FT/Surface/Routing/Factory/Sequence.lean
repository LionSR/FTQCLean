/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Program

/-!
# The complete synchronized 15-to-1 controller

The same program serves every panel and all supplied packets.
The four check measurements are included, as are their outcomes,
even on executions which lead to rejection.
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

namespace Bench

namespace Program

variable {m : ℕ}

noncomputable def column (u : QRM15Point) :
    Script m (Timing.column u)
      (fun D p => segment (fun j => D (.inl (u, j))) u (p u)) :=
  (move (m := m) (fun j => .inl (u, .inl j)) u).seq
    ((injection (fun j => .inl (u, .inr (.inl j))) u).seq
      (move (fun j => .inl (u, .inr (.inr j))) u))

noncomputable def columns (us : List QRM15Point) :
    Script m (us.reverse.flatMap Timing.column)
      (fun D p => accumulate (fun j => D (.inl j)) p us) := by
  induction us with
  | nil => simp only [accumulate, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons u us ih =>
    simp only [accumulate, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact ih.seq (column u)

noncomputable def check (i : Fin 4) :
    Script m (Timing.check i) (fun D _ => probe (fun j => D (.inr j)) i) := by
  simp only [Timing.check, probe]
  refine Script.seq (gadget (fun j => .inr (i, .inl j))
    (Logical.Gate.had i.succ).gadget ?_) ?_
  · simp [Logical.Gate.gadget, Device.Free, Device.Clifford]
  · exact .act _ (.read i.succ.succ .zero) (by simp [Device.Clifford])

noncomputable def checks (is : List (Fin 4)) :
    Script m (is.reverse.flatMap Timing.check)
      (fun D _ => probes (fun j => D (.inr j)) is) := by
  induction is with
  | nil => simp only [probes, List.reverse_nil, List.flatMap_nil]; exact .ret _
  | cons i is ih =>
    simp only [probes, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil]
    exact .bind ih fun y => .bind (check i) fun b => .ret _

noncomputable def program (m : ℕ) :
    Script m Timing.schedule (fun D p =>
      (accumulate (fun j => D (.inl j)) p univ.toList).thenDo
        (probes (fun j => D (.inr j)) univ.toList)) :=
  (columns _).seq (checks _)

end Program

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
