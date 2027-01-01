/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Selector

/-!
# Following the executed factory branch

A trace fixes the address sequence and the time of each load.
A visit also follows the measured values on the actual private
tape, so it determines the instructions along that execution.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Relay (Supplies)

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

variable {m : ℕ} {A B : Type} {D : Clock.Active m} {p : Supplies m}
    {l r : List Timing.Slot}


noncomputable def inject (s : Ports m) (q : Relay.Packet m) (R : Run 6 m A) :=
  (guards (w := 2) rfl s (.read 0 .t)).thenDo ((load (s 0) q 5).thenDo R)

inductive Visits (D : Clock.Active m) (p : Supplies m) :
    {A : Type} → List Timing.Slot → (M : Run 6 m A) → M.Tape → List (Step 6) → Prop
  | ret {A : Type} (a : A) (t) :
      Visits D p [] (Process.ret _ a) t []
  | pad (i : ActiveAddr) (t) :
      Visits D p [(i, none)] (sweep (D i) 6) t [none]
  | act (i : ActiveAddr) (a : Act 6) (h : Device.Clifford a) (t) :
      Visits D p [(i, none)] (Timed.act (D i) a) t [some a]
  | load {A : Type} {l : List Timing.Slot} {M : Run 6 m A} {a : List (Step 6)}
      (i : ActiveAddr) (u : QRM15Point) (t : (inject (D i) (p u) M).Tape)
      (h : Visits D p l M t.2.2 a) :
      Visits D p ((i, some u) :: l) (inject (D i) (p u) M) t (some (.read 0 .t) :: a)
  | bind {A B : Type} {l r : List Timing.Slot} {M : Run 6 m A} {N : A → Run 6 m B}
      {a b : List (Step 6)} (t : (M.bind N).Tape)
      (h : Visits D p l M t.1 a) (g : Visits D p r (N (M.value t.1)) t.2 b) :
      Visits D p (l ++ r) (M.bind N) t (a ++ b)

theorem observe {M : Supplies m → Run 6 m A} (h : Clock.Trace D l M)
    (p : Supplies m) (t : (M p).Tape) : ∃ a, Visits D p l (M p) t a := by
  induction h with
  | ret z => exact ⟨_, .ret z t⟩
  | pad i => exact ⟨_, .pad i t⟩
  | act i a f => exact ⟨_, .act i a f t⟩
  | @load _ _ L i u _ ih =>
    obtain ⟨a, ha⟩ := ih t.2.2
    exact ⟨_, .load (M := L p) i u t ha⟩
  | @bind _ _ _ _ M N _ _ ih ig =>
    obtain ⟨a, ha⟩ := ih t.1
    obtain ⟨b, hb⟩ := ig ((M p).value t.1) t.2
    exact ⟨_, .bind (M := M p) (N := fun x => N x p) t ha hb⟩

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
