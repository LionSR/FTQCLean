/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Output

/-!
# Release at the next instruction

For fixed physical faults and preparation records the next packet
is sampled without exposing future tapes to the controller. This
online recursion has exactly the same law as the preallocated
product, even on bad seeds and when the program halts early.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet)
variable {n m w k : ℕ} {Y : Type} [DecidableEq Y]

theorem next_tape {A : Type} (F : Fin (k + 1) → Draw A) (f : A → (Fin k → A) → ℝ) :
    (Draw.all F).expect (fun R => f (R 0) (fun i => R i.succ)) =
      (F 0).expect fun p => (Draw.all fun i => F i.succ).expect (f p) := by
  simp only [Draw.expect, Draw.all]
  erw [← (Fin.consEquiv fun i => (F i).Tape).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]

variable (size : n = (w + 1) * 2)

noncomputable def play :
    {k : ℕ} → Controller n 1 Y k → (Fin k → Bank m w) → (Fin k → Draw (Packet m)) →
      (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, _, _, ψ, y => if y = z then mass ψ else 0
  | _, .step _ a next, D, F, ψ, y =>
    (F 0).expect fun p => (instrument (layer size (D 0) p a)).eval
      (fun b φ => play (next b) (fun i => D i.succ) (fun i => F i.succ) φ y) ψ

theorem distribute (F : Draw (Packet m)) {A : Type} (D : Draw A)
    (s : Bank m w) (a : Act n) (C : A → Bell.Follow n m) (ψ : SurfReg n m → ℂ) :
    (F.expect fun p => D.expect fun r => (instrument (layer size s p a)).eval (C r) ψ) =
      F.expect fun p => (instrument (layer size s p a)).eval
        (fun b φ => D.expect fun r => C r b φ) ψ := by
  simp only [Draw.expect, Instrument.eval]
  refine sum_congr rfl fun t _ => congrArg (F.weight t * ·) ?_
  simp_rw [Finset.mul_sum]
  rw [sum_comm]

theorem play_eq (P : Controller n 1 Y k) (D : Fin k → Bank m w) (F : Fin k → Draw (Packet m))
    (ψ : SurfReg n m → ℂ) (y : Y) :
    (Draw.all F).expect (fun R =>
      P.eval (fun i _ a => instrument (layer size (D i) (R i) a)) ψ y) = play size P D F ψ y := by
  induction P generalizing ψ with
  | output z => simp only [Controller.eval, play, Draw.expect_const]
  | step c a next ih =>
    simp only [Controller.eval, play]
    let C := fun (r : Fin _ → Packet m) b φ =>
      (next b).eval (fun i _ e => instrument (layer size (D i.succ) (r i) e)) φ y
    refine (next_tape F fun p r => (instrument (layer size (D 0) p a)).eval (C r) ψ).trans ?_
    rw [distribute]
    simp only [C, ih]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
