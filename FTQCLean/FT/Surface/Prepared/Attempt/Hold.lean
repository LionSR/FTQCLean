/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Packet
import FTQCLean.FT.Surface.Prepared.Memory

/-!
# A physical companion for a delayed child

A successful child paired with a noisy zero has an admitted joint
frame. A failed child can be arbitrary. Even that input reaches some
encoded state up to the final frame on each positive branch, once
the last protected wait has finished. No acceptance test is added.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)
open Bell (Single Allowed EndDraw)
open Initialization (Block Square)
variable {R : Type} {m : ℕ} {D : R → EndDraw m}

open Scanned (SameProcess)
open Bell (packMask)
open Relay.Storage (Carried)
open Memory.Extraction (DeviceDraw)

namespace Storage

variable {k : ℕ} {s : Fin k → Line m} {d : Fin k → Relay.Row m}
    {p : Packet m} {u : Square m}

noncomputable def initial (u : Square m) (p : Packet m) :=
  pairBlock u ⟨p.ket, p.unit⟩

noncomputable def tick (s : Line m) : Hold.PairRun m :=
  ⟨Bell.MemTape m m, fun _ => (), s.hold, s.hold_tp⟩

noncomputable def waitFor : (k : ℕ) → (Fin k → Line m) → Hold.PairRun m
  | 0, _ => Process.ret _ ()
  | k + 1, s => (waitFor k fun i => s i.castSucc).thenDo (tick (s (Fin.last k)))

noncomputable def batch (s : Fin k → Line m) : Batch (Early.Word m) m :=
  (waitFor k s).thenDo (Hold.discardZero m)

noncomputable def release (s : Fin k → Line m) (u : Square m) (p : Packet m) :=
  (batch s).draw (initial u p).ket (initial u p).unit fun r =>
    pack ((batch s).run (initial u p).ket r)

theorem initial_carried (hu : Supplied D u .zero) (hp : p.Good D) :
    Carried D (initial u p).ket := by
  obtain ⟨a, ha, e⟩ := hu
  obtain ⟨x, _, he⟩ := Initialization.reverse e
  obtain ⟨b, hb, y, hy⟩ := hp.ray
  refine ⟨a, b, ha, hb, x * y, ?_⟩
  change tensorSum u.ket p.ket = _
  rw [he, hy, tensorSum_smul_left, tensorSum_smul_right, smul_smul,
    Hold.initial, Relay.pa_tensor]
  rfl

theorem keep_tick {s : Line m} {d : Relay.Row m} (ok : Valid D s d)
    {x : Early.Word m → ℂ} (hx : Carried D x) (r : Bell.MemTape m m) :
    Carried D (s.hold r *ᵥ x) := by
  have prev : Carried D (Bell.memory (DeviceDraw.memory d.base) d.last r *ᵥ x) :=
    Relay.Storage.tick_carried (u := d) ok.row hx r
  obtain ⟨a, b, ha, hb, c, hc⟩ := prev
  obtain ⟨z, _, hz⟩ := Initialization.reverse (ok.hold r)
  refine ⟨a, b, ha, hb, z * c, ?_⟩
  rw [hz, Matrix.smul_mulVec, hc, smul_smul]

theorem carry (ok : ∀ j, Valid D (s j) (d j)) {x : Early.Word m → ℂ} (hx : Carried D x)
    (r : (waitFor k s).Tape) : Carried D ((waitFor k s).run x r) := by
  induction k with
  | zero =>
    simp only [waitFor, Process.ret, Process.run, Matrix.one_mulVec]
    exact hx
  | succ k ih =>
    simp only [waitFor, Process.thenDo] at r ⊢
    rw [Process.run_bind]
    have carried := ih (s := fun j => s j.castSucc) (d := fun j => d j.castSucc)
      (fun j => ok _) r.1
    exact keep_tick (ok (Fin.last k)) carried r.2

theorem arbitrary (pos : 0 < k) (ok : ∀ j, Valid D (s j) (d j))
    (x : Early.Word m → ℂ) (r : (batch s).Tape) :
    ∃ a, Allowed D a ∧ ∃ φ ∈ (surfaceCode m).toStabCode.codeSpace,
      (batch s).run x r = pa a *ᵥ φ := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [batch, waitFor, Process.thenDo] at r ⊢
    rw [Process.run_bind, Process.run_bind]
    let i := Fin.last k
    let y := (waitFor k fun j => s j.castSucc).run x r.1.1
    obtain ⟨φ, he, h⟩ := Relay.memory_range (DeviceDraw.memory (d i).base) (d i).last r.1.2 y
    obtain ⟨z, _, hz⟩ := Initialization.reverse ((ok i).hold r.1.2)
    refine ⟨_, (ok i).row.leave true, ?_⟩
    change ∃ v ∈ _, (Hold.discardZero m).run ((s i).hold r.1.2 *ᵥ y) r.2 = _
    rw [hz, Matrix.smul_mulVec, h, ← Matrix.mulVec_smul]
    exact Relay.take_mem _ (Submodule.smul_mem _ z he) r.2

end Storage

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
