/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Binding

/-!
# Controller for physical Clifford gadgets and child injection

Construct the controller from the actual gadget syntax and the
eight-cycle injection with its measured ZZ continuation. The
script does not take a device table or private measurements.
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

variable {m k : ℕ}

noncomputable def idle (b : Fin k → ActiveAddr) :
    Script m (Timing.slots b) (fun D _ => padding 6 k (fun j => D (b j))) := by
  induction k with
  | zero =>
    simp only [Timing.slots, List.finRange_zero, List.map_nil, padding]
    exact .ret _
  | succ k ih =>
    simp only [padding, Timing.slots_succ]
    exact (Script.pad (m := m) (b 0)).seq (ih fun j => b j.succ)

noncomputable def gadget (b : Fin k → ActiveAddr) (G : Gadget 6 k) (free : Device.Free G) :
    Script m (Timing.slots b) (fun D _ => Timed.execute G (fun j => D (b j))) := by
  induction G with
  | halt =>
    simp only [Timed.execute]
    exact idle b
  | step a next ih =>
    rw [Device.Free] at free
    simp only [Timed.execute, Timing.slots_succ]
    exact .bind (.act (b 0) a free.1) (fun t => ih t (fun j => b j.succ) (free.2 t))

noncomputable def toggled (b : ToggleAddr → ActiveAddr) (u : QRM15Point) (is : List (Fin 4)) :
    Script m (is.flatMap fun i => Timing.slots fun j : Fin 8 => b (i, j))
      (fun D _ => toggles (fun a => D (b a)) u is) := by
  induction is with
  | nil => simp only [toggles, List.flatMap_nil]; exact .ret _
  | cons i is ih =>
    simp only [toggles, List.flatMap_cons]
    refine Script.seq ?_ ih
    simp only [toggle]
    split_ifs
    · exact idle _
    · refine gadget (fun j => b (i, j))
        (Logical.Gate.cnot i.succ 0 (Fin.succ_ne_zero i)).gadget ?_
      simp [Logical.Gate.gadget, Gadget.cnot, Device.Free, Device.Clifford]

noncomputable def move (b : MoveAddr → ActiveAddr) (u : QRM15Point) :
    Script m (Timing.moves b) (fun D _ => compute (fun j => D (b j)) u) :=
  (Script.act (m := m) (b (.inl ()))
    (.gate .x 1 0 (Fin.succ_ne_zero (0 : Fin 5))) trivial).seq
      (toggled (fun a => b (.inr a)) u _)

noncomputable def injection (b : Fin 8 → ActiveAddr) (u : QRM15Point) :
    Script m (Timing.injection b u) (fun D p => consume (fun j => D (b j)) 0 (p u)) := by
  simp only [Timing.injection, Timing.slots_succ, consume]
  have h := Script.act (m := m) (b 1) (.merge (zz (0 : Fin 5))) trivial
  exact Script.load (b 0) u (h.bind (N := fun t D _ => Timed.execute (afterZZ (0 : Fin 5) t)
    (fun j => D (b j.succ.succ))) fun t =>
      gadget (fun j => b j.succ.succ) _ (afterZZ_free _ t))

end Program

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
