/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Control

/-!
# A fixed factory controller with measured branches

A single script serves all devices, inputs and fault labels.
Its record is extracted from the actual Kraus tape. Equal past
responses give equal next instructions even across different
fault draws and private tapes.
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

variable {m : ℕ} {A B : Type} {l r : List Timing.Slot}
    {M : Clock.Active m → Supplies m → Run 6 m A}
    {N : A → Clock.Active m → Supplies m → Run 6 m B}

open Control (Aligned Before)

structure Script (m : ℕ) {A : Type} (l : List Timing.Slot)
    (M : Clock.Active m → Supplies m → Run 6 m A) where
  replay : ∀ D p, (M D p).Tape → Control.Record
  aligned : ∀ D p t, Aligned l.length (replay D p t)
  follows : ∀ D p t, Visits D p l (M D p) t (replay D p t).1
  causal : ∀ D p t E q u, Before l.length (replay D p t) (replay E q u)
    ((M D p).value t) ((M E q).value u)

namespace Script

noncomputable def ret (a : A) : Script m [] (fun _ _ => Process.ret _ a) where
  replay _ _ _ := ([], [])
  aligned _ _ _ := ⟨rfl, rfl⟩
  follows _ _ t := .ret _ t
  causal _ _ _ _ _ _ := Control.fixed _ _ a

noncomputable def pad (i : ActiveAddr) : Script m [(i, none)] (fun D _ => sweep (D i) 6) where
  replay _ _ _ := ([none], [0])
  aligned _ _ _ := ⟨rfl, rfl⟩
  follows _ _ t := .pad _ t
  causal _ _ _ _ _ _ _ _ := ⟨rfl, fun _ => Subsingleton.elim _ _⟩

noncomputable def act (i : ActiveAddr) (a : Act 6) (free : Device.Clifford a) :
    Script m [(i, none)] (fun D _ => Timed.act (D i) a) where
  replay D _ t := ([some a], [(Timed.act (D i) a).value t])
  aligned _ _ _ := ⟨rfl, rfl⟩
  follows _ _ t := .act i a free t
  causal _ _ _ _ _ _ := Control.seen (some a) _ _

noncomputable def load (i : ActiveAddr) (u : QRM15Point) (h : Script m l M) :
    Script m ((i, some u) :: l) (fun D p => inject (D i) (p u) (M D p)) where
  replay D p t := Control.join ([some (.read 0 .t)], [0]) (h.replay D p t.2.2)
  aligned D p t := by
    rw [List.length_cons, Nat.add_comm]
    exact Aligned.join (l := 1) ⟨rfl, rfl⟩ (h.aligned D p t.2.2)
  follows D p t := .load i u t (h.follows D p t.2.2)
  causal D p t E q v := by
    rw [List.length_cons, Nat.add_comm]
    exact Before.join (Control.fixed 1 ([some (.read 0 .t)], [0]) ())
      (fun _ => h.causal D p t.2.2 E q v.2.2) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

end Script

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
