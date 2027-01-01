/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Online
import FTQCLean.FT.Surface.Timed.Factory

/-!
# A schedule for every controller branch

The same reservation list is passed to all branches. A step uses
the next matching and packet, and advances by a fixed number of
native layers. A branch that has already produced an output need
not retain any live data.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet)
open Bell (MemTape RegOp)

namespace Clock

variable {n w k K r : ℕ} {Y : Type} [DecidableEq Y]
    (size : n = (w + 1) * 2)

structure Reservation (K r w : ℕ) where
  slot : ℕ
  patch : Fin (w + 2) → Local K → Stamp
  factory : Markers K r
  seed : Sources K r

abbrev Result (n K : ℕ) (Y : Type) := (SurfReg n (K + 1) → ℂ) → Y → ℝ

structure Served (R : Reservation K r w)
    (D : Bank (K + 1) w) (F : Draw (Packet (K + 1))) : Prop where
  patches : ∀ i, Assigned (D i) (R.patch i)
  production : Production K r R.factory R.seed (duration K r) F
  arrival : launch K R.slot + duration K r = boundary K r R.slot + span (K + 1)

inductive Executes (K r : ℕ) (size : n = (w + 1) * 2) :
    {k : ℕ} → (Fin k → Reservation K r w) → ℕ → Controller n 1 Y k → Result n K Y → Prop
  | done {k : ℕ} (R : Fin k → Reservation K r w) (t : ℕ) (z : Y) :
      Executes K r size R t (.output z) (fun ψ y => if y = z then mass ψ else 0)
  | step {k : ℕ} (R : Fin (k + 1) → Reservation K r w) (t : ℕ)
      (c : Fin 1) (a : Act n) (next : F2 → Controller n 1 Y k)
      (D : Bank (K + 1) w) (F : Draw (Packet (K + 1))) (later : F2 → Result n K Y)
      (clock : boundary K r (R 0).slot = t)
      (wire : Served (R 0) D F)
      (all : ∀ i : Fin n, ∃! u, u.1 ∈ prior w a ++ active w a ∧ Pairs.plan size a u = i)
      (distinct : (prior w a ++ active w a).Nodup)
      (rest : ∀ b, Executes K r size (fun i => R i.succ) (t + span (K + 1))
        (next b) (later b)) :
      Executes K r size R t (.step c a next)
        (fun ψ y => F.expect fun p =>
          evalParallel size D p a (fun b φ => later b φ y) ψ)

theorem executes (P : Controller n 1 Y k) (D : Fin k → Bank (K + 1) w)
    (F : Fin k → Draw (Packet (K + 1))) (R : Fin k → Reservation K r w)
    (t : ℕ) (ready : ∀ i, Served (R i) (D i) (F i))
    (clock : ∀ i, boundary K r (R i).slot = t + i.val * span (K + 1)) :
    Executes K r size R t P (online size P D F) := by
  induction P generalizing t with
  | output z => exact .done R t z
  | step c a next ih =>
    refine .step R t c a next (D 0) (F 0)
      (fun b => online size (next b) (fun i => D i.succ) (fun i => F i.succ))
      ?_ (ready 0) (once size a) (exclusive _ a) ?_
    · simpa only [Fin.val_zero, zero_mul, add_zero] using clock 0
    intro b
    refine ih b _ _ _ _ (fun i => ready i.succ) ?_
    intro i
    rw [clock, Fin.val_succ, Nat.succ_mul]
    omega

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
