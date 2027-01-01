/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Operation

/-!
# Feed-forward in a distillation attempt

A factory command can request any stabilizer preparation. Its
comparison follows the same visible value and carries a new frame
on the replaced patch. The separate child load consumes a physical
packet, even when that child failed.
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

open Bell (Frame Live Agrees Homogeneous Follow)
open Scanned (SameProcess)
open Relay (Follows)

def Line.defaultPacket (s : Line m) : Packet m :=
  ⟨(s.reset (.basis false)).ket, (s.reset (.basis false)).unit⟩

noncomputable def command (s : Line m) (a : Act n) : Run n m F2 :=
  liftInstrument (actual s s.defaultPacket a)

noncomputable def load (s : Line m) (p : Packet m) (n : ℕ) : Run (n + 1) m Unit :=
  ⟨PatchWord m, fun _ => (), Readout.actual 0 p.ket s.mask, Readout.tp_actual 0 p.unit _⟩

theorem Valid.default_supply (h : Valid D u v) (dst : Target) :
    ∃ b, Allowed D b ∧ Scanned.Phase (u.install u.defaultPacket dst).ket
      (pa b *ᵥ Target.supply (resetZero m).ket dst) := by
  cases dst with
  | zero => exact h.reset (.basis false)
  | plus => exact h.reset (.basis true)
  | y => exact h.reset .y
  | t =>
    change ∃ b, Allowed D b ∧ Scanned.Phase _
      (pa b *ᵥ Target.supply (Relay.Packet.zero m).ket .t)
    rw [Relay.Packet.supply_t]
    exact h.reset (.basis false)

theorem follows_of_same {A : Type} {P Q T : Run n m A}
    (h : SameProcess P Q) (k : Follows D Q T) : Follows D P T := by
  intro a ha ψ enc r nz
  obtain ⟨e, he⟩ := h.records (Scanned.Phase.refl (a.op *ᵥ ψ))
  obtain ⟨bit, pe⟩ := he r
  obtain ⟨c, _, eq⟩ := Initialization.reverse pe
  have live : Q.run (a.op *ᵥ ψ) (e r) ≠ 0 := fun z =>
    nz (by rw [eq, z, smul_zero])
  obtain ⟨t, ht, he, b, hb, z, hz⟩ := k a ha enc _ live
  exact ⟨t, bit.trans ht, he, b, hb, c * z, by rw [eq, hz, smul_smul]⟩

theorem command_follows (h : Valid D u v) (act : Act n) :
    Follows D (command u act) (v.compare.act act) := by
  cases act with
  | merge g =>
    exact follows_of_same (h.merge_same u.defaultPacket (Packet.zero m) g)
      (Relay.command_follows h.row (.merge g))
  | gate g i j ne =>
    exact follows_of_same (h.gate_same u.defaultPacket (Packet.zero m) g ne)
      (Relay.command_follows h.row (.gate g i j ne))
  | read i dst =>
    obtain ⟨b, hb, hp⟩ := h.default_supply dst
    intro a ha ψ enc r nz
    change PatchWord m at r
    have ph := hp.read i (Bell.readMask v.base) r
    rw [h.mask] at ph
    obtain ⟨c, _, eq⟩ := Initialization.reverse (ph.apply (Scanned.Phase.refl (a.op *ᵥ ψ)))
    change Readout.actual i (u.install u.defaultPacket dst).ket u.mask r *ᵥ (a.op *ᵥ ψ) ≠ 0 at nz
    rw [eq] at nz
    have live : Readout.actual i (pa b *ᵥ Target.supply (resetZero m).ket dst)
        (Bell.readMask v.base) r *ᵥ (a.op *ᵥ ψ) ≠ 0 := by
      rw [h.mask]
      exact fun z => nz (by rw [z, smul_zero])
    obtain ⟨t, ht, he, z, hz⟩ := Relay.match_read h.row i (Relay.supply_mem dst) ha enc b r live
    rw [h.mask] at hz
    refine ⟨t, ht, he, _, Relay.live_set ha i hb, c * z, ?_⟩
    change Readout.actual i (u.install u.defaultPacket dst).ket u.mask r *ᵥ (a.op *ᵥ ψ) = _
    rw [eq, hz, smul_smul]
    rfl

theorem load_follows (h : Valid D u v) {p : Packet m} {q : Patch m} (hp : p.Carries D q)
    (n : ℕ) : Follows D (load u p n) (loadChild v.compare q n) := by
  have same : SameProcess (load u p n) (Relay.load v p n) := by
    refine ⟨.refl (PatchWord m), fun t => ⟨rfl, ?_⟩⟩
    change Scanned.Phase (Readout.actual (0 : Fin (n + 1)) p.ket u.mask t)
      (Readout.actual 0 p.ket (Bell.readMask v.base) t)
    rw [h.mask]
    exact Scanned.Phase.refl _
  exact follows_of_same same (Relay.load_follows h.row hp n)

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
