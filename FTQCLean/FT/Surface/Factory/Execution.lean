/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Concurrent
import FTQCLean.FT.Surface.Factory.Synchronous

/-!
# A concurrent execution certificate for every adaptive path

Use the row cursor of the register evaluator. A non-T operation
reserves one full sweep and one instruction. At a T load the factory
starts immediately after that sweep and finishes in exactly W ticks.
There is one further full sweep of the data per elapsed tick. The
resulting state, including any fallback, passes directly to the load.

The cursor and the availability of the required factory are checked
on every decoded continuation, irrespective of its probability.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency.Concurrent

variable {n k K W N : ℕ} {Y : Type} [DecidableEq Y]

/-- No operation uses rows outside the table. The load branch
requires a scheduled realization of its actual private draw. -/
inductive Executes (hn : 0 < n) (K W N : ℕ) (D : Rows (K + 1)) :
    {k : ℕ} → Controller (n + 1) 1 Y k → ℕ → (Vector n (K + 1) → Y → ℝ) → Prop
  | out {k o : ℕ} (z : Y) (fit : o ≤ N) :
      Executes hn K W N D (k := k) (.output z) o
        (fun ψ y => if y = z then mass ψ else 0)
  | ordinary {k o : ℕ} (c : Fin 1) (a : Act (n + 1)) (free : Device.Clifford a)
      {next : F2 → Controller (n + 1) 1 Y k} {U : F2 → Vector n (K + 1) → Y → ℝ}
      (fit : o + width n < N)
      (tail : ∀ b, Executes hn K W N D (next b) (o + width n + 1) (U b)) :
      Executes hn K W N D (.step c a next) o (fun ψ y =>
        protect D hn o 0 (width n) (fun φ =>
          (a.actual (D (o + width n)).device.plain).eval (fun b χ => U b χ y) φ) ψ)
  | load {k o : ℕ} (c : Fin 1) (i : Fin (n + 1))
      {next : F2 → Controller (n + 1) 1 Y k} {U : F2 → Vector n (K + 1) → Y → ℝ}
      (fit : o + width n + W * width n < N)
      (supply : Timing.Production K W (D (o + width n + W * width n)).supply)
      (tail : ∀ b, Executes hn K W N D (next b) (o + width n + W * width n + 1) (U b)) :
      Executes hn K W N D (.step c (.read i .t) next) o (fun ψ y =>
        let t := o + width n + W * width n
        protect D hn o 0 (width n) (fun φ =>
          (D t).supply.expect fun p =>
            byTick D hn W (o + width n)
              (fun χ => ((Act.read i .t).actual ((D t).device.site p)).eval
                (fun b ξ => U b ξ y) χ) φ) ψ)

theorem Executes.congr {D : Rows (K + 1)} {hn : 0 < n} {o : ℕ}
    {P : Controller (n + 1) 1 Y k} {U V : Vector n (K + 1) → Y → ℝ}
    (h : Executes hn K W N D P o U) (e : U = V) : Executes hn K W N D P o V := e ▸ h

theorem executes (D : Rows (K + 1)) (hn : 0 < n)
    (ready : ∀ i < N, Timing.Production K W (D i).supply)
    (P : Controller (n + 1) 1 Y k) (o : ℕ) (fit : o + count n W k ≤ N) :
    Executes hn K W N D P o (run D hn W P o) := by
  induction P generalizing o with
  | output z =>
    exact .out z (by omega)
  | @step k c a next ih =>
    rw [← step_size, pairs] at fit
    have short (x : Act (n + 1)) (free : Device.Clifford x) :=
      Executes.ordinary c x free (o := o) (next := next) (by omega)
        (fun b => ih b (o + width n + 1) (by omega))
    cases a with
    | gate g i j h => exact short (.gate g i j h) trivial
    | merge g => exact short (.merge g) trivial
    | read i dst =>
      cases dst with
      | zero => exact short (.read i .zero) (by simp [Device.Clifford])
      | plus => exact short (.read i .plus) (by simp [Device.Clifford])
      | y => exact short (.read i .y) (by simp [Device.Clifford])
      | t =>
        have ht : o + width n + W * width n < N := by omega
        have h := Executes.load c i (o := o) (next := next) ht (ready _ ht)
          (fun b => ih b (o + width n + W * width n + 1) (by omega))
        refine h.congr ?_
        funext ψ y
        simp only [run, execute_load]

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
