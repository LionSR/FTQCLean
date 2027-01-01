/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Scan

/-!
# Inputs and outputs of the checked extraction paths

The exposed data pins are the actual entry and final ledger
locations. Both types of ancillas start on their preparation
and end at readout, separate from those data pins.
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

namespace Wiring

namespace Extraction

open Memory.Extraction (Scan Pulse Round Beat Moment first last single zBeat xBeat
  pulses beats beats_perm beat_count clock clock_length clock_perm)

variable {T : ℕ}

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X)

def opening (T : ℕ) : Fin (scan T) := ⟨0, Nat.succ_pos _⟩

def closing (T : ℕ) : Fin (scan T) := Fin.last ((T + 1) * 21)

theorem at_start (T : ℕ) (q : P) :
    data R T q (opening T) = (PatchWire.enter R T q, false) := by
  have h : index T (.inl (0, single)) = opening T :=
    Fin.ext (PatchWire.entry_time R T q)
  change dataPin R ((index T).symm (opening T)) q = _
  rw [← h, Equiv.symm_apply_apply]
  rfl

theorem at_end (T : ℕ) (q : P) :
    data R T q (closing T) = (.inr q, false) := by
  have h : index T (.inr ()) = closing T :=
    Fin.ext (Nat.succ.inj (Offset.last_scan (T := T) R q))
  change dataPin R ((index T).symm (closing T)) q = _
  rw [← h, Equiv.symm_apply_apply]
  rfl

theorem start (T : ℕ) (q : P) : (scanEdges R T).source (PatchWire.enter R T q, false) := by
  rw [← at_start]
  exact Part.source (pieces R T) (separate R T) (i := .inl q) (a := opening T)
    (chain.first ((T + 1) * 21))

theorem finish (T : ℕ) (q : P) : (scanEdges R T).sink (.inr q, false) := by
  rw [← at_end]
  exact Part.sink (pieces R T) (separate R T) (i := .inl q) (a := closing T)
    (chain.last ((T + 1) * 21))

theorem z_cycle (r : Fin (T + 1)) (c : Z) :
    (scanEdges R T).source (zPin R r c 0) ∧ (scanEdges R T).sink (zPin R r c 9) ∧
    ∀ i : Fin 9, (scanEdges R T).edge (zPin R r c i.castSucc) (zPin R r c i.succ) :=
  ⟨Part.source (pieces R T) (separate R T) (i := .inr (r, .inl c)) (a := (0 : Fin 10))
      (chain.first 9),
    Part.sink (pieces R T) (separate R T) (i := .inr (r, .inl c)) (a := (9 : Fin 10))
      (chain.last 9),
    fun i => Part.link (pieces R T) (separate R T) (i := .inr (r, .inl c))
      (a := i.castSucc) (b := i.succ) (chain.step i)⟩

theorem x_cycle (r : Fin (T + 1)) (c : X) :
    (scanEdges R T).source (xPin R r c 0) ∧ (scanEdges R T).sink (xPin R r c 9) ∧
    ∀ i : Fin 9, (scanEdges R T).edge (xPin R r c i.castSucc) (xPin R r c i.succ) :=
  ⟨Part.source (pieces R T) (separate R T) (i := .inr (r, .inr c)) (a := (0 : Fin 10))
      (chain.first 9),
    Part.sink (pieces R T) (separate R T) (i := .inr (r, .inr c)) (a := (9 : Fin 10))
      (chain.last 9),
    fun i => Part.link (pieces R T) (separate R T) (i := .inr (r, .inr c))
      (a := i.castSucc) (b := i.succ) (chain.step i)⟩

end Extraction

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
