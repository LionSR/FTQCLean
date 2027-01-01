/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Line

/-!
# The native register and factory operations

Surgery uses the raw gate-by-gate operator. The proof compares
the unnormalized operation for each record, without assuming
a good physical draw or an encoded state.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet)
open Bell (MergeTape MemTape)

variable {n m k : ℕ}

def SamePacket (p q : Packet m) := Phase p.ket q.ket

theorem SamePacket.refl (p : Packet m) : SamePacket p p := Phase.refl _

noncomputable def actual (u : Line m) (p : Packet m) : Act n → Register.Instrument n m
  | .merge g => ⟨MergeTape m m, Merged.surgery g u.merge u.last, Bell.parity,
      Merged.surgery_tp g u.merge u.last⟩
  | .gate g i j h => ⟨MemTape m m, Bell.gate g i j u.memory u.last, fun _ => 0,
      Bell.gate_tp g h u.memory u.last⟩
  | .read i dst => ⟨PatchWord m, Readout.actual i (Target.supply p.ket dst) u.mask,
      Readout.decoded, Readout.tp_actual i (Target.supply_mass p.ket dst) _⟩

noncomputable def command (s : Line m) (a : Act n) : Run n m F2 :=
  liftInstrument (actual s (Packet.zero m) a)

noncomputable def load (s : Line m) (p : Packet m) (n : ℕ) : Run (n + 1) m Unit :=
  ⟨PatchWord m, fun _ => (), Readout.actual 0 p.ket s.mask, Readout.tp_actual 0 p.unit _⟩

variable {u : Line m} {v : Relay.Row m} {p q : Packet m}

theorem actual_same (h : Matches u v) (e : SamePacket p q) (a : Act n) :
    SameProcess (liftInstrument (actual u p a)) (liftInstrument (Relay.actual v q a)) := by
  cases a with
  | merge g =>
    refine ⟨Equiv.refl (MergeTape m m), fun t => ⟨rfl, ?_⟩⟩
    change Phase (Merged.surgery g u.merge u.last t)
      (Bell.surgery g (Memory.Extraction.DeviceDraw.device v.base).merge v.last t)
    rw [h.merge, h.last]
    exact Phase.merge g _ _ _
  | gate g i j ne =>
    refine ⟨Equiv.refl (MemTape m m), fun t => ⟨rfl, ?_⟩⟩
    change Phase (Bell.gate g i j u.memory u.last t)
      (Bell.gate g i j (Memory.Extraction.DeviceDraw.memory v.base) v.last t)
    rw [h.memory, h.last]
    exact Phase.refl _
  | read i dst =>
    refine ⟨Equiv.refl (PatchWord m), fun t => ⟨rfl, ?_⟩⟩
    change Phase (Readout.actual i (Target.supply p.ket dst) u.mask t)
      (Readout.actual i (Target.supply q.ket dst) (Bell.readMask v.base) t)
    rw [h.mask]
    exact (Phase.supply e dst).read i u.mask t

theorem command_same (h : Matches u v) (a : Act n) :
    SameProcess (command u a) (Relay.command v a) := by
  have he : Relay.command v a = liftInstrument (Relay.actual v (Packet.zero m) a) := by
    cases a <;> rfl
  rw [he]
  exact actual_same h (SamePacket.refl _) a

theorem load_same (h : Matches u v) (e : SamePacket p q) (n : ℕ) :
    SameProcess (load u p n) (Relay.load v q n) := by
  refine ⟨Equiv.refl (PatchWord m), fun t => ⟨rfl, ?_⟩⟩
  change Phase (Readout.actual (0 : Fin (n + 1)) p.ket u.mask t)
    (Readout.actual 0 q.ket (Bell.readMask v.base) t)
  rw [h.mask]
  exact Phase.read e 0 u.mask t

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
