/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Overlap

/-!
# Concurrent register and factory evaluation

A source instruction first gets its baseline sweep. For a T load
the extra W full sweeps act only on the register. At the same time
the factory in the reserved load row runs on disjoint patches. At
the end of this interval the controller immediately consumes that
supply, including the fallback on an erased factory. All other
instructions proceed directly and never request a supply.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency.Concurrent

variable {n m k : ℕ} {Y : Type} [DecidableEq Y]

variable (D : Rows m) (hn : 0 < n) (W : ℕ)

/-- The two instruments in the T branch have no communication before
the load. The factory row depends only on the cursor, width and W. -/
noncomputable def execute (b : ℕ) (C : ℕ → F2 → Vector n m → ℝ) (ψ : Vector n m) :
    Act (n + 1) → ℝ
  | .read i .t =>
    let t := b + W * width n
    (D t).supply.expect fun p =>
      protect D hn b (width n) (W * width n)
        (fun φ => ((Act.read i .t).actual ((D t).device.site p)).eval (C (t + 1)) φ) ψ
  | a => (a.actual (D b).device.plain).eval (C (b + 1)) ψ

noncomputable def run : {k : ℕ} → Controller (n + 1) 1 Y k → ℕ → Vector n m → Y → ℝ
  | _, .output z, _, ψ, y => if y = z then mass ψ else 0
  | _, .step _ a next, o, ψ, y =>
    protect D hn o 0 (width n) (fun φ =>
      execute D hn W (o + width n) (fun t b χ => run (next b) t χ y) φ a) ψ

theorem eval_short (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D ((reserve (W * width n) (rounds hn (width n) id)).follow selectSite P) o ψ y =
      protect D hn o 0 (width n) (fun φ => eval D P (o + width n) φ y) ψ := by
  rw [eval_reserve]
  refine eval_rounds D hn P o 0 _ _ ?_ ψ y
  intro i
  ext
  simp [atPair, Nat.mod_eq_of_lt i.isLt]

theorem eval_long (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D ((rounds hn (pairs n W) (pair n W)).follow selectSite P) o ψ y =
      protect D hn o 0 (width n)
        (protect D hn (o + width n) (width n) (W * width n)
          (fun φ => eval D P (o + width n + W * width n) φ y)) ψ := by
  have hf (i : Fin (pairs n W)) : pair n W i = atPair n (0 + i.val) := by rw [zero_add]; rfl
  rw [eval_rounds D hn P o 0 _ _ hf, pairs, protect_add, zero_add]
  rw [add_comm (W * width n) (width n), ← add_assoc]

theorem eval_instruction (c : Fin 1) (a : Act (n + 1))
    (next : F2 → Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D ((before hn W a).follow selectSite (.step c a next)) o ψ y =
      protect D hn o 0 (width n) (fun φ =>
        execute D hn W (o + width n) (fun t b χ => eval D (next b) t χ y) φ a) ψ := by
  have short (x : Act (n + 1)) :
      eval D ((reserve (W * width n) (rounds hn (width n) id)).follow selectSite
        (.step c x next)) o ψ y =
        protect D hn o 0 (width n) (fun φ => OnDemand.request (D (o + width n)).device
          (D (o + width n)).supply (fun b χ => eval D (next b) (o + width n + 1) χ y) φ x) ψ := by
    rw [eval_short]
    simp only [eval_step]
  cases a with
  | gate g i j h => exact short (.gate g i j h)
  | merge g => exact short (.merge g)
  | read i dst =>
    cases dst with
    | zero => exact short (.read i .zero)
    | plus => exact short (.read i .plus)
    | y => exact short (.read i .y)
    | t =>
      refine (eval_long D hn W (.step c (.read i .t) next) o ψ y).trans ?_
      apply congrArg (fun C => protect D hn o 0 (width n) C ψ)
      funext φ
      rw [execute]
      symm
      refine (overlap D hn _ _ _ _ _ _).trans ?_
      simp only [eval_step, OnDemand.request]

theorem run_eq (P : Controller (n + 1) 1 Y k) (o : ℕ) (ψ : Vector n m) (y : Y) :
    run D hn W P o ψ y = eval D (insert hn W P) o ψ y := by
  induction P generalizing o ψ with
  | output z => rfl
  | step c a next ih =>
    rw [run, insert, eval_cast, eval_instruction]
    simp_rw [ih]

/-- One complete data-register sweep per elapsed factory tick. -/
noncomputable def byTick : ℕ → ℕ → (Vector n m → ℝ) → Vector n m → ℝ
  | 0, _, C => C
  | w + 1, o, C => protect D hn o 0 (width n) (byTick w (o + width n) C)

theorem periodic (j w o : ℕ) (C : Vector n m → ℝ) :
    protect D hn o (j + width n) w C = protect D hn o j w C := by
  induction w generalizing j o with
  | zero => funext ψ; rw [protect, protect]
  | succ w ih =>
    funext ψ
    have h : atPair n (j + width n) = atPair n j := by ext; simp [atPair]
    rw [protect, protect, h, add_right_comm j (width n) 1, ih]

theorem protect_ticks (o : ℕ) (C : Vector n m → ℝ) :
    protect D hn o (width n) (W * width n) C = byTick D hn W o C := by
  induction W generalizing o with
  | zero => funext ψ; rw [zero_mul, protect, byTick]
  | succ W ih =>
    have h := periodic D hn 0 ((W + 1) * width n) o C
    rw [zero_add] at h
    rw [h, byTick, Nat.succ_mul]
    funext ψ
    rw [protect_add, zero_add, ih]

theorem execute_load (i : Fin (n + 1)) (b : ℕ) (C : ℕ → F2 → Vector n m → ℝ)
    (ψ : Vector n m) :
    execute D hn W b C ψ (.read i .t) =
      let t := b + W * width n
      (D t).supply.expect fun p =>
        byTick D hn W b
          (fun φ => ((Act.read i .t).actual ((D t).device.site p)).eval (C (t + 1)) φ) ψ := by
  simp only [execute, protect_ticks]

/-- No change to the table beyond the finite reservation can affect an
adaptive execution, even on a bad fault path. -/
theorem run_congr (P : Controller (n + 1) 1 Y k) (o : ℕ) {D' : Rows m}
    (h : ∀ i : Fin (count n W k), D (o + i.val) = D' (o + i.val))
    (ψ : Vector n m) (y : Y) : run D hn W P o ψ y = run D' hn W P o ψ y := by
  rw [run_eq, run_eq, eval, eval]
  simp_rw [h]

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
