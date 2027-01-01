/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Selection

/-!
# A T handoff with a surviving physical Pauli

The read-and-replace instrument receives a normalized packet
without inspecting its frame, logical label or syndrome. The old
frame affects the observed word. The supplied packet contributes
its own frame to the replacement and every later operation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

variable {m n k s : ℕ} {R Y : Type} {D : R → EndDraw m} {a : Frame n m}

theorem Packet.supply_t (p : Packet m) : Target.supply p.ket .t = p.ket := by
  have live : p.ket ≠ 0 := fun h => zero_ne_one
    (((mass_eq_zero_iff p.ket).mpr h).symm.trans p.unit)
  simp [Target.supply, normalized, live, p.unit]

theorem Packet.Good.delivers {p : Packet m} (ok : p.Good D) (dst : Target) :
    ∃ b, Allowed D b ∧ ∃ out, mass out = 1 ∧ (∃ c : ℂ, out = c • Target.ket m dst) ∧
      Target.supply p.ket dst = pa b *ᵥ out := by
  cases dst with
  | t =>
    obtain ⟨q, ⟨b, hb, he⟩, perfect⟩ := ok
    exact ⟨b, hb, q.ket, q.unit, perfect trivial, p.supply_t.trans he⟩
  | zero | y | plus =>
    refine ⟨0, allowed_zero D, _, Target.norm _ _, ⟨1, (one_smul ..).symm⟩, ?_⟩
    rw [pa_zero, Matrix.one_mulVec]
    rfl

theorem handoff (a : Frame n m) (i : Fin n) (dst : Target) {out : PatchWord m → ℂ}
    (unit : mass out = 1) (ok : ∃ c : ℂ, out = c • Target.ket m dst) (e : PatchWord m)
    (good : ¬ Readout.Fails (observed e (a i))) {C V : Follow n m}
    (hc : Homogeneous C) (hv : Homogeneous V) {b : Single m} (next : Agrees (a.set i b) C V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ y, C (Readout.decoded y) (Readout.actual i (pa b *ᵥ out) e y *ᵥ (a.op *ᵥ ψ)) =
      ∑ z, V (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) := by
  refine Eq.trans ?_ (Readout.continuation i unit (Target.norm m dst) ok good V hv enc)
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.mulVec_mulVec, read_with, Matrix.smul_mulVec, hc, phase_unit, one_mul,
    ← Matrix.mulVec_mulVec]
  exact next _ _ (reset_mem _ (Target.mem m dst) ok _ _ enc)

noncomputable def actual (u : Row m) (p : Packet m) : Act n → Register.Instrument n m
  | .merge g => ⟨MergeTape m m, surgery g (Memory.Extraction.DeviceDraw.device u.base).merge
      u.last, parity, surgery_tp g _ u.last⟩
  | .gate g i j h => ⟨MemTape m m,
      gate g i j (Memory.Extraction.DeviceDraw.memory u.base) u.last, fun _ => 0,
      gate_tp g h _ u.last⟩
  | .read i dst => ⟨PatchWord m, Readout.actual i (Target.supply p.ket dst) (readMask u.base),
      Readout.decoded, Readout.tp_actual i (Target.supply_mass p.ket dst) _⟩

theorem agrees {u : Row m} (safe : u.Valid D) {p : Packet m} (supply : Packet.Good D p)
    (act : Act n) (ha : Live D a) {C V : Follow n m}
    (hc : Homogeneous C) (hv : Homogeneous V) (next : ∀ b, Live D b → Agrees b C V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    (actual u p act).eval C (a.op *ᵥ ψ) = (act.ideal m).eval V ψ := by
  cases act with
  | merge g =>
    exact merge_agrees a g _ _ (safe.safe.merge ha g) hv
      (next _ (safe.live ha g.i g.j g.rough)) enc
  | gate g i j h =>
    exact gate_agrees a g h _ _ (safe.safe.gate ha g h) hv (next _ (safe.live ha i j false)) enc
  | read i dst =>
    obtain ⟨b, hb, out, unit, good, he⟩ := supply.delivers dst
    have h := handoff a i dst unit good _ (safe.safe.read ha i) hc hv
      (next _ (live_set ha i hb)) enc
    rw [← he] at h
    exact h

variable [DecidableEq Y]

theorem controller (P : Controller n s Y k) (u : Fin k → Fin s → Row m)
    (p : Fin k → Fin s → Packet m)
    (safe : ∀ i j, (u i j).Valid D) (ok : ∀ i j, Packet.Good D (p i j))
    (ha : Live D a) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (y : Y) :
    P.eval (fun i j => actual (u i j) (p i j)) (a.op *ᵥ ψ) y = P.ideal ψ y := by
  induction P generalizing ψ a with
  | output z => simp [Controller.eval, Controller.ideal, Frame.mass_op]
  | step c act next ih =>
    rw [Controller.ideal, Controller.eval, Controller.eval]
    refine agrees (safe 0 c) (ok 0 c) act ha ?_ ?_ ?_ enc
    · exact fun b e φ => (next b).eval_smul _ e φ y
    · exact fun b e φ => (next b).ideal_smul e φ y
    · intro b hb z φ hφ
      exact ih z (fun i => u i.succ) (fun i => p i.succ)
        (fun i => safe i.succ) (fun i => ok i.succ) hb hφ

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
