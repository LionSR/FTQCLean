/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Contacts

/-!
# Port assignments for a guarded operation and for padding

The distinguished pair uses line zero for a gate or merge.
At a read it uses line one to recover the incoming pair. Its
first member is then detected, and line zero selects the fresh
input. Spectator pairs always use their respective guard lines.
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

abbrev Step (p : ℕ) := Option (Act p)

variable {p w : ℕ}

def plan (size : p = (w + 1) * 2) : Step p → Pairs p w
  | none => Pairs.regular size
  | some a => Pairs.plan size a

def usesFront : Step p → Bool
  | some (.merge _) | some (.gate ..) => true
  | _ => false

def line (w : ℕ) (a : Step p) : Fin (w + 1) ↪ Fin (w + 2) where
  toFun i := if usesFront a ∧ i = 0 then 0 else i.succ
  inj' := by
    intro i j h
    dsimp only at h
    split at h <;> split at h
    · exact ‹_ ∧ i = 0›.2.trans ‹_ ∧ j = 0›.2.symm
    · exact (Fin.succ_ne_zero _ h.symm).elim
    · exact (Fin.succ_ne_zero _ h).elim
    exact Fin.succ_injective _ h

theorem guard (a : Step p) (i : Fin w) : line w a i.succ = i.succ.succ :=
  ite_eq_right fun h => Fin.succ_ne_zero _ h.2

theorem front (a : Step p) : line w a 0 = if usesFront a then 0 else Fin.succ 0 := by
  change (if usesFront a ∧ (0 : Fin (w + 1)) = 0 then 0 else Fin.succ 0) = _
  simp

theorem parity (w : ℕ) (g : Pair p) : line w (some (.merge g)) 0 = 0 := by
  simp [front, usesFront]

theorem detector (w : ℕ) (i : Fin p) (b : Target) :
    line w (some (.read i b)) 0 = Fin.succ 0 := by simp [front, usesFront]

def surgery : Step p → Fin (w + 1) → Bool
  | some (.merge _), i => decide (i = 0)
  | _, _ => false

def incoming (K : ℕ) : Step p → Fin (w + 1) × Bool → Equiv.Perm (Q K)
  | some (.merge g), (i, _) => if i = 0 ∧ g.rough then Fold.tau _ else Equiv.refl _
  | some (.gate .had ..), (i, b) =>
      if i = 0 ∧ b = false then Fold.tau _ else Equiv.refl _
  | _, _ => Equiv.refl _

def outgoing (K : ℕ) : Step p → Fin (w + 1) × Bool → Equiv.Perm (Q K)
  | some (.merge g), (i, _) => if i = 0 ∧ g.rough then Fold.tau _ else Equiv.refl _
  | _, _ => Equiv.refl _

def reload : Step p → Fin p → Option Target
  | some (.read i b), j => if j = i then some b else none
  | _, _ => none

theorem only_one {a : Step p} {i j : Fin p} {b c : Target}
    (h : reload a i = some b) (g : reload a j = some c) : i = j := by
  cases a with
  | none => contradiction
  | some a =>
    cases a with
    | gate | merge => contradiction
    | read q dst =>
      rw [reload] at h g
      split at h <;> split at g <;> simp_all

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
