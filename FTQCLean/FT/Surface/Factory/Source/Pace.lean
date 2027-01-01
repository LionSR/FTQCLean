/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.IdleSource
import FTQCLean.FT.Surface.Factory.Source.Wait

/-!
# Preparation, growth and standby at register-instruction granularity

The source starts the five preparations together and takes the five
marked CNOTs in order, with three noisy idles per CNOT tick.
Each growth stage has two consecutive strip
merges. Each storage tick uses the next reserved memory port, in
order, up to the child's release. Stabilizer initialization, discard,
terminal code tests and classical processing are instantaneous here.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Timing

open Raw

variable {K m k : ℕ}

/-- The five joint CNOT locations are used in increasing order, starting
after a simultaneous tick for the five raw preparations. -/
inductive Encoded (P : Idle.Faults) : ℕ → (Bits5 → ℂ) → Prop
  | start : Encoded P 1 (Raw.start (Idle.active P))
  | step (j : Fin 5) {v : Bits5 → ℂ} (prev : Encoded P (j.val + 1) v) :
      Encoded P (j.val + 2) (Idle.layer P j v)

theorem encoder (P : Idle.Faults) : Encoded P 6 (Idle.run P) :=
  .step 4 <| .step 3 <| .step 2 <| .step 1 <| .step 0 .start

/-- A strip merge includes its preparation and the noisy syndrome
instrument. A stage applies the left and then the right merge. -/
inductive Growth :
    {k : ℕ} → ℕ → Process (PatchWord 1) (PatchWord (k + 1)) Unit → Prop
  | done : Growth (k := 0) 0 (Process.ret _ ())
  | stage {k t : ℕ} {G : Process (PatchWord 1) (PatchWord (k + 1)) Unit}
      (F : Expansion.Lines k) (prev : Growth (k := k) t G) :
      Growth (k := k + 1) (t + 2) (G.thenDo F.process)

theorem growth (F : Expansion.History K) :
    Growth (k := K) (2 * K) (Expansion.grow K F) := by
  induction K with
  | zero => rw [Expansion.grow, Nat.mul_zero]; exact .done
  | succ k ih =>
    rw [Expansion.grow, Nat.mul_succ]
    exact .stage _ (ih _)

/-- Waiting performs a noisy two-patch recovery per tick, with no
unprotected gaps and no dependence on the waiting state's value. -/
inductive Standby (D : Addr → Device m) : List Addr → Hold.PairRun m → Prop
  | done : Standby D [] (Process.ret _ ())
  | idle (i : Addr) {l : List Addr} {G : Hold.PairRun m}
      (later : Standby D l G) :
      Standby D (i :: l) ((Hold.idle (D i).memory).thenDo G)

variable (D : Addr → Device m)

theorem storage_trace (a : Fin k → Addr) :
    Standby D ((List.finRange k).map a)
      (Hold.storage k fun i => (D (a i)).memory) := by
  induction k with
  | zero =>
    rw [List.finRange_zero, List.map_nil, Hold.storage]
    exact .done
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map, Hold.storage]
    exact .idle _ (ih (fun i => a i.succ))

noncomputable def waiting (u : QRM15Point) : List Addr :=
  (List.finRange (Hold.delay u)).map (Hold.address u)

theorem waiting_length (u : QRM15Point) : (waiting u).length = Hold.delay u := by
  simp [waiting]

theorem waiting_nodup (u : QRM15Point) : (waiting u).Nodup :=
  (List.nodup_finRange _).map (Hold.unique u)

theorem waiting_trace (u : QRM15Point) :
    Standby D (waiting u) (Hold.storage (Hold.delay u) (Hold.faults D u)) :=
  storage_trace D (Hold.address u)

end Timing

end LatticeSurgery.Seam.Parallel.Register.Factory
