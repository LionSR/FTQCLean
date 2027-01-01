/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Surgery

/-!
# Universal operations with physical replacements

A T load receives an actual factory packet. The other destructive
loads use the preassigned stabilizer circuits. No controller can
inspect the supplied state, frame or private preparation result.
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

namespace Line

def reset (s : Line m) (k : Kind) := s.extra (.inr (.inl k))

def install (s : Line m) (p : Packet m) : Target → Square m
  | .zero => s.reset (.basis false)
  | .plus => s.reset (.basis true)
  | .y => s.reset .y
  | .t => ⟨p.ket, p.unit⟩

end Line

noncomputable def actual (s : Line m) (p : Packet m) : Act n → Register.Instrument n m
  | .merge g => ⟨MergeTape m m, s.surgery g, Bell.parity, s.surgery_tp g⟩
  | .gate g i j h => ⟨MemTape m m, s.gate g i j, fun _ => 0, s.gate_tp g h⟩
  | .read i dst => ⟨PatchWord m, Readout.actual i (s.install p dst).ket s.mask,
      Readout.decoded, Readout.tp_actual i (s.install p dst).unit _⟩

theorem Valid.reset (h : Valid D u v) (k : Kind) :
    Supplied D (u.reset k) k.target := h.extra (.inr (.inl k))

theorem Valid.installed (h : Valid D u v) {p : Packet m} (ok : p.Good D) (dst : Target) :
    ∃ b, Allowed D b ∧ ∃ out, mass out = 1 ∧ (∃ c : ℂ, out = c • Target.ket m dst) ∧
      (u.install p dst).ket = pa b *ᵥ out := by
  cases dst with
  | zero => exact (h.reset (.basis false)).take
  | plus => exact (h.reset (.basis true)).take
  | y => exact (h.reset .y).take
  | t =>
    obtain ⟨q, ⟨b, hb, he⟩, perfect⟩ := ok
    exact ⟨b, hb, q.ket, q.unit, perfect trivial, he⟩

theorem Valid.merge_same (h : Valid D u v) (p q : Packet m) (g : Pair n) :
    SameProcess (liftInstrument (actual u p (.merge g)))
      (liftInstrument (Relay.actual v q (.merge g))) :=
  ⟨.refl (MergeTape m m), fun t => ⟨rfl, h.surgery g t⟩⟩

theorem Valid.gate_same (h : Valid D u v) (p q : Packet m) (g : Memory.Gate)
    {i j : Fin n} (ne : i ≠ j) :
    SameProcess (liftInstrument (actual u p (.gate g i j ne)))
      (liftInstrument (Relay.actual v q (.gate g i j ne))) :=
  ⟨.refl (MemTape m m), fun t => ⟨rfl, h.gate g i j t⟩⟩

theorem agrees {a : Frame n m} (safe : Valid D u v) {p : Packet m} (supply : p.Good D)
    (act : Act n) (ha : Live D a) {C V : Follow n m}
    (hc : Homogeneous C) (hv : Homogeneous V) (next : ∀ b, Live D b → Agrees b C V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (actual u p act).eval C (a.op *ᵥ ψ) = (act.ideal m).eval V ψ := by
  cases act with
  | merge g =>
    refine Eq.trans (Scanned.eval_match (safe.merge_same p p g) (V := C)
      (fun _ _ => rfl) hc _) ?_
    exact Relay.agrees safe.row supply _ ha hc hv next enc
  | gate g i j h =>
    refine Eq.trans (Scanned.eval_match (safe.gate_same p p g h) (V := C)
      (fun _ _ => rfl) hc _) ?_
    exact Relay.agrees safe.row supply _ ha hc hv next enc
  | read i dst =>
    obtain ⟨b, hb, out, unit, good, he⟩ := safe.installed supply dst
    have e := Relay.handoff a i dst unit good _ (safe.row.safe.read ha i) hc hv
      (next _ (Relay.live_set ha i hb)) enc
    rw [← he, safe.mask] at e
    exact e

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
