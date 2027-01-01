/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Responses

/-!
# Fixed choices during and after a measured retry

Only the preceding controller bits determine a scheduled instruction.
The retry selection is determined by the completed records of the
three attempts. This includes selection of the physical fallback.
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

open Relay (Packet)

variable {m : ℕ} (S : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m))
    (v : (retry S C).Tape) (U : Retry → Panel m) (D : Retry → QRM15Point → Draw (Packet m))
    (w : (retry U D).Tape)

noncomputable def signals (c : Retry) :=
  reports (S c) (supplies S C v c) (measured S C v c)

theorem decisions (c : Retry) (j : Fin 1146)
    (h : (signals S C v c).take j.val = (signals U D w c).take j.val) :
    actions S C v c j = actions U D w c j := by
  have e := (history (S c) (supplies S C v c) (measured S C v c)
    (U c) (supplies U D w c) (measured U D w c) j h).1
  have a := congrArg (fun l : List (Step 6) => l[j.val]?) e
  have g := count (S c) (supplies S C v c) (measured S C v c)
  have f := count (U c) (supplies U D w c) (measured U D w c)
  simp only [List.getElem?_take_of_succ] at a
  rw [List.getElem?_eq_getElem (g.symm ▸ j.isLt),
    List.getElem?_eq_getElem (f.symm ▸ j.isLt)] at a
  exact Option.some.inj a

theorem acceptance (c : Retry) (h : signals S C v c = signals U D w c) :
    accepted S C v c = accepted U D w c := by
  have e := (history (S c) (supplies S C v c) (measured S C v c)
    (U c) (supplies U D w c) (measured U D w c) 1146
    (congrArg (List.take 1146) h)).2 le_rfl
  have g : accepted S C v c = false ↔ accepted U D w c = false := by
    rw [rejects, rejects, e]
  revert g
  generalize accepted S C v c = a
  generalize accepted U D w c = b
  cases a <;> cases b <;> decide

theorem winner (h : signals S C v = signals U D w) :
    pick (accepted S C v) = pick (accepted U D w) :=
  congrArg pick (funext fun c => acceptance S C v U D w c (congrFun h c))

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
