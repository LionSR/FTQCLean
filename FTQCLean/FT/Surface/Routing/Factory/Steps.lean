/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Sequence

/-!
# Instructions from a measured factory execution

Every private tape gives a list of 1,146 instructions and
padding steps. Only a tagged load can install a T packet. All
loads use the same work position as the branch interpreter.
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


def AllowedStep (e : Timing.Slot) (a : Step 6) : Prop :=
  match e.2 with
  | some _ => a = some (.read 0 .t)
  | none => ∀ b, a = some b → Device.Clifford b

theorem Visits.aligned {M : Run 6 m A} {t : M.Tape} {a : List (Step 6)}
    (h : Visits D p l M t a) : List.Forall₂ AllowedStep l a := by
  induction h with
  | ret => exact .nil
  | pad => exact .cons (fun _ e => (Option.some_ne_none _ e.symm).elim) .nil
  | act _ _ h _ => exact .cons (fun _ e => Option.some.inj e ▸ h) .nil
  | load _ _ _ _ ih => exact .cons rfl ih
  | bind _ _ _ ih ig => exact List.rel_append ih ig

variable (s : Panel m) (q : Supplies m) (v : (round s q).Tape)

noncomputable def steps := ((Program.program m).replay (Clock.ports s) q v).1

noncomputable def reports := ((Program.program m).replay (Clock.ports s) q v).2

theorem observed : Visits (Clock.ports s) q Timing.schedule (round s q) v (steps s q v) :=
  (Program.program m).follows (Clock.ports s) q v

theorem history (u : Panel m) (p : Supplies m) (w : (round u p).Tape)
    (j : ℕ) (h : (reports s q v).take j = (reports u p w).take j) :
    (steps s q v).take (j + 1) = (steps u p w).take (j + 1) ∧
    (1146 ≤ j → (round s q).value v = (round u p).value w) := by
  have g := (Program.program m).causal (Clock.ports s) q v (Clock.ports u) p w j h
  rw [Timing.length] at g
  exact g

theorem count : (steps s q v).length = 1146 :=
  (observed s q v).aligned.length_eq.symm.trans Timing.length

noncomputable def execute (j : Fin 1146) :=
  (steps s q v).get (j.cast (count s q v).symm)

theorem instruction (j : Fin 1146) : AllowedStep (event j) (execute s q v j) :=
  (observed s q v).aligned.get (i := j.val) (Timing.length.symm ▸ j.isLt)
    ((count s q v).symm ▸ j.isLt)

theorem installs : Loads (execute s q v) := by
  intro u
  have h := instruction s q v (loadIndex u)
  rw [loaded] at h
  exact h

theorem only_load (j : Fin 1146) (i : Fin 6)
    (h : execute s q v j = some (.read i .t)) : ∃ u, j = loadIndex u ∧ i = 0 := by
  have g := instruction s q v j
  rw [h, AllowedStep] at g
  split at g
  next u a => exact ⟨u, unique_load a, by simpa using g⟩
  exact (g _ rfl rfl).elim

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
