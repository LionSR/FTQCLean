/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Line

/-!
# A memory step or Clifford gate with a prepared Bell pair

Comparison is on the full operator, before the next readout or
controller choice. The register may be entangled with spectators.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Block Square Kind)
open Bell (Allowed Single Sheet EndDraw packMask)
open Memory.Extraction (DeviceDraw MemoryDraw)
open Relay (Packet)

variable {R : Type} {m n : ℕ}

open Bell (MemTape MergeTape)
open SurfaceDual
open Initialization (chain)

variable {u : Line m} {D : R → EndDraw m} {v : Relay.Row m}

theorem lift_phase {x y : QubitOp (Patches m)} (i j : Fin n) (h : Scanned.Phase x y) :
    Scanned.Phase (PatchRegister.lift i j x) (PatchRegister.lift i j y) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, hc, ?_⟩
  ext u v
  simp only [PatchRegister.lift, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem rotate_phase {x y : QubitOp (Patches m)} (g : Pair n) (h : Scanned.Phase x y) :
    Scanned.Phase (g.oriented x) (g.oriented y) := by
  unfold Pair.oriented
  split
  · exact ((Scanned.Phase.refl _).mul h).mul (Scanned.Phase.refl _)
  exact h

namespace Line

variable (s : Line m)

noncomputable def hold (r : MemTape m m) :=
  s.station.terminal (Bell.memDecode r.1) r.2 * MemoryDraw.beforeTerminal s.memory r.1

theorem hold_tp : Kraus.IsTP s.hold :=
  tp_pair (Bell.before_tp s.memory) (L := fun o => s.station.terminal (Bell.memDecode o))
    (fun _ => s.station.tp _)

noncomputable def recover (i j : Fin n) (r : MemTape m m) := PatchRegister.lift i j (s.hold r)

theorem recover_tp {i j : Fin n} (h : i ≠ j) : Kraus.IsTP (s.recover i j) :=
  PatchRegister.lift_tp h s.hold_tp

noncomputable def gate (g : Memory.Gate) (i j : Fin n) (r : MemTape m m) :=
  s.recover i j r * g.ideal i m

theorem gate_tp (g : Memory.Gate) {i j : Fin n} (h : i ≠ j) : Kraus.IsTP (s.gate g i j) :=
  tp_after (s.recover_tp h) (g.isometry i m)

end Line

namespace Valid

theorem hold (h : Valid D u v) (r : MemTape m m) :
    Scanned.Phase (u.hold r) (Bell.memory (DeviceDraw.memory v.base) v.last r) := by
  rw [h.memory]
  exact (h.station.same (Bell.memDecode r.1) r.2).mul (Scanned.Phase.refl _)

theorem recover (h : Valid D u v) (i j : Fin n) (r : MemTape m m) :
    Scanned.Phase (u.recover i j r) (Bell.recover i j (DeviceDraw.memory v.base) v.last r) :=
  lift_phase i j (h.hold r)

theorem gate (h : Valid D u v) (g : Memory.Gate) (i j : Fin n) (r : MemTape m m) :
    Scanned.Phase (u.gate g i j r) (Bell.gate g i j (DeviceDraw.memory v.base) v.last r) :=
  (h.recover i j r).mul (Scanned.Phase.refl _)

end Valid

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
