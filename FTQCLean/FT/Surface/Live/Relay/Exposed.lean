/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Detected

/-!
# Through the last check, discard and first-success selector

The last sweep protects the target with its companion. Later
instructions act on spectators only. A detectable feedback error
therefore survives through the recorded check and physical discard.
A successful flag leaves the resulting packet untouched.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Corner

open Memory.Extraction (DeviceDraw)
open Bell.LastPulse (corner_seen)
open Sweep.Latency.Concurrent.Live (q rate small)

variable {m : ℕ}

def Seen (s : Row m) := (readProblem m).H *ᵥ (side s.last.release true).1 ≠ 0

theorem sweep_marked (s : Ports m) (hit : Seen (s 1)) (ψ : SurfReg 6 m → ℂ)
    (r : (sweep s 6).Tape) : Marked ((sweep s 6).run ψ r) := by
  simp only [sweep, Process.thenDo] at r ⊢
  rw [Process.run_bind, Process.run_bind]
  have a : Marked ((pair s 6 0).run ψ r.1) := marked_pair (s 1) r.1 ψ hit
  have b : Marked ((pair s 6 1).run ((pair s 6 0).run ψ r.1) r.2.1) :=
    a.pair (i := 2) (j := 3) (by decide) (by decide) (by decide)
      (memory (DeviceDraw.memory (s 2).base) (s 2).last r.2.1)
  exact b.pair (i := 4) (j := 5) (by decide) (by decide) (by decide)
    (memory (DeviceDraw.memory (s 3).base) (s 3).last r.2.2)

theorem final_read (s : Ports m) (hit : Seen (s 1)) (i : Fin 4) (ψ : SurfReg 6 m → ℂ)
    (r : (act s (.read i.succ.succ .zero)).Tape) :
    Marked ((act s (.read i.succ.succ .zero)).run ψ r) := by
  simp only [act, Process.thenDo] at r ⊢
  rw [Process.run_bind]
  have ne : i.succ.succ ≠ target := fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e)
  have h := sweep_marked s hit ψ r.1
  let e := readMask (s 0).base
  exact h.spectator ne (Readout.replace (Target.ket m .zero) r.2 * Pauli.toMatrix (Pauli.ofX e))

theorem probe_marked (s : ProbeAddr → Ports m) (i : Fin 4)
    (hit : Seen (s (i, .inr ()) 1)) (ψ : SurfReg 6 m → ℂ)
    (r : (probe s i).Tape) : Marked ((probe s i).run ψ r) := by
  simp only [probe, Process.thenDo] at r ⊢
  rw [Process.run_bind]
  exact final_read _ hit i _ r.2

theorem probes_marked (s : ProbeAddr → Ports m) (i : Fin 4)
    (hit : Seen (s (i, .inr ()) 1)) (l : List (Fin 4)) (ψ : SurfReg 6 m → ℂ)
    (r : (probes s (i :: l)).Tape) : Marked ((probes s (i :: l)).run ψ r) := by
  simp only [probes] at r ⊢
  rw [Process.run_bind, Process.run_bind]
  simp only [Process.run, Process.ret, Matrix.one_mulVec]
  exact probe_marked s i hit _ r.2.1

def finalAddr (i : Fin 4) : Addr := .inl (.inr (i, .inr ()), 1)

theorem round_marked (s : Panel m) (i : Fin 4) (l : List (Fin 4))
    (last : (univ : Finset (Fin 4)).toList = i :: l) (hit : Seen (s (finalAddr i)))
    (p : Supplies m) (ψ : SurfReg 6 m → ℂ) (r : (round s p).Tape) :
    Marked ((round s p).run ψ r) := by
  have tail := probes_marked (fun j a => s (.inl (.inr j, a))) i hit l
  rw [← last] at tail
  simp only [round, Process.thenDo] at r ⊢
  rw [Process.run_bind]
  exact tail _ r.2

theorem raw_marked (s : Panel m) (i : Fin 4) (l : List (Fin 4))
    (last : (univ : Finset (Fin 4)).toList = i :: l) (hit : Seen (s (finalAddr i)))
    (p : Supplies m) (r : (raw s p).Tape) :
    OffCode ((raw s p).run (encode m prep) r) := by
  unfold raw at r ⊢
  rw [Process.run_bind]
  exact (round_marked s i l last hit p _ r.1).drop r.2

theorem accepted_marked (s : Panel m) (i : Fin 4) (l : List (Fin 4))
    (last : (univ : Finset (Fin 4)).toList = i :: l) (hit : Seen (s (finalAddr i)))
    (p : Supplies m) :
    (candidate s p).Ensures (fun x => ∀ v, x = some v → OffCode v.ket) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live v hv => ?_
  split at hv
  · rw [← Option.some.inj hv]
    exact (raw_marked s i l last hit p r).pack live
  · contradiction

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
