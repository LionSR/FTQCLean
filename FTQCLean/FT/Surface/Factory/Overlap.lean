/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Latency

/-!
# Evaluating the register while a factory runs

Read the controller from a finite interval of rows. The row cursor
advances only for an executed instruction. For a T load the first
sweep is followed by W further sweeps on live data. At a fixed fault
draw the entire private instrument of the independent factory may
run during those W sweeps. Its result is used only at the load.
No averaging or independence assumption on physical faults enters
the exchange of private sums.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Sweep.Latency

namespace Concurrent

variable {n m k l : ℕ} {Y : Type} [DecidableEq Y]

structure Row (m : ℕ) where
  device : Device m
  supply : Draw (Patch m)

abbrev Rows (m : ℕ) := ℕ → Row m
abbrev Vector (n m : ℕ) := SurfReg (n + 1) m → ℂ

variable (D : Rows m)

/-- Evaluate the reserved controller starting at the given cursor. -/
noncomputable def eval (P : Controller (n + 1) 1 Y k) (o : ℕ)
    (ψ : Vector n m) (y : Y) : ℝ :=
  OnDemand.run P (fun i _ => (D (o + i.val)).device)
    (fun i _ => (D (o + i.val)).supply) ψ y

theorem eval_step (c : Fin 1) (a : Act (n + 1)) (next : F2 → Controller (n + 1) 1 Y k)
    (o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D (.step c a next) o ψ y =
      OnDemand.request (D o).device (D o).supply
        (fun b φ => eval D (next b) (o + 1) φ y) ψ a := by
  simp only [eval, OnDemand.run, Fin.val_zero, Nat.add_zero, Fin.val_succ, Nat.succ_add,
    Nat.add_succ]

theorem eval_cast (P : Controller (n + 1) 1 Y k) (e : k = l) (o : ℕ)
    (ψ : Vector n m) (y : Y) :
    eval D (e ▸ P : Controller (n + 1) 1 Y l) o ψ y = eval D P o ψ y := by
  subst l
  rfl

theorem eval_extend (P : Controller (n + 1) 1 Y k) (r o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D (P.extend r) o ψ y = eval D P o ψ y := by
  induction P generalizing o ψ with
  | output z => rfl
  | step c a next ih =>
    simp only [Controller.extend, eval_step, ih]

theorem eval_pad (P : Controller (n + 1) 1 Y k) (r o : ℕ) (ψ : Vector n m) (y : Y) :
    eval D (P.pad r) o ψ y = eval D P o ψ y := by
  rw [Controller.pad, eval_cast, eval_extend]

theorem eval_reserve (P : Controller (n + 1) 1 Y k) (G : Gadget (n + 1) l) (r o : ℕ)
    (ψ : Vector n m) (y : Y) :
    eval D ((reserve r G).follow selectSite P) o ψ y =
      eval D (G.follow selectSite P) o ψ y := by
  induction G generalizing o ψ with
  | halt => rw [reserve, Gadget.follow, Gadget.follow, eval_pad, eval_pad]
  | step a next ih => simp only [reserve, Gadget.follow, eval_step, ih]

def atPair (n j : ℕ) : Fin (width n) := ⟨j % width n, Nat.mod_lt _ (by unfold width; omega)⟩

variable (hn : 0 < n)

/-- The cursor o counts used physical rows. The phase j counts
pair positions from the beginning of the current waiting interval. -/
noncomputable def protect : ℕ → ℕ → ℕ → (Vector n m → ℝ) → Vector n m → ℝ
  | _, _, 0, C, ψ => C ψ
  | o, j, w + 1, C, ψ =>
    ((idle hn (atPair n j)).actual (D o).device.plain).eval
      (fun _ => protect (o + 1) (j + 1) w C) ψ

theorem protect_add (o j a b : ℕ) (C : Vector n m → ℝ) (ψ : Vector n m) :
    protect D hn o j (b + a) C ψ =
      protect D hn o j a (protect D hn (o + a) (j + a) b C) ψ := by
  induction a generalizing o j ψ with
  | zero => rw [Nat.add_zero, protect, Nat.add_zero, Nat.add_zero]
  | succ a ih =>
    rw [Nat.add_succ, protect, protect]
    apply congrArg (fun F => ((idle hn (atPair n j)).actual (D o).device.plain).eval
      (fun _ => F) ψ)
    funext φ
    simpa only [Nat.succ_add, Nat.add_succ] using ih (o + 1) (j + 1) φ

theorem overlap {A : Type} (S : Draw A) (o j w : ℕ) (C : A → Vector n m → ℝ)
    (ψ : Vector n m) :
    S.expect (fun s => protect D hn o j w (C s) ψ) =
      protect D hn o j w (fun φ => S.expect (fun s => C s φ)) ψ := by
  induction w generalizing o j ψ with
  | zero => simp only [protect]
  | succ w ih =>
    simp only [protect]
    rw [Draw.expect_instrument]
    simp_rw [ih]

theorem eval_rounds (P : Controller (n + 1) 1 Y k) (o j w : ℕ)
    (f : Fin w → Fin (width n)) (hf : ∀ i, f i = atPair n (j + i.val))
    (ψ : Vector n m) (y : Y) :
    eval D ((rounds hn w f).follow selectSite P) o ψ y =
      protect D hn o j w (fun φ => eval D P (o + w) φ y) ψ := by
  induction w generalizing o j ψ with
  | zero => rw [rounds, Gadget.follow, eval_pad, Nat.add_zero, protect]
  | succ w ih =>
    have h0 : f 0 = atPair n j := hf 0
    have hs (i : Fin w) : f i.succ = atPair n (j + 1 + i.val) := by
      rw [hf, Fin.val_succ, Nat.succ_add, Nat.add_succ]
    rw [rounds, Gadget.follow, eval_step, protect, h0]
    simp only [idle, OnDemand.request]
    simp_rw [ih (o + 1) (j + 1) _ hs, Nat.succ_add, Nat.add_succ]

end Concurrent

end Sweep.Latency

end LatticeSurgery.Seam.Parallel.Register.Factory
