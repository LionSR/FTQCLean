/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Expectation
import FTQCLean.FT.Surface.Factory.SweepThreshold

/-!
# Preparing a supply only at the requested T load

At a fixed global draw, run the controller in order. Each time it
actually loads T, sample that site's factory and immediately consume
its output. No other instruction draws a supply. The implementation
reads only the chosen site and never consults a future private record.

The result is exactly the fixed-layout output law, including failed
preparations, for arbitrary initial amplitudes and fault values.
There is no stockpile of finished states in this evaluation. It does
not assign a duration to preparation or introduce additional noise
while a register waits for the preparation to finish.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace OnDemand

variable {m n k s : ℕ} {Y : Type} [DecidableEq Y]

abbrev Devices (m k s : ℕ) := Fin k → Fin s → Device m
abbrev Supplies (m k s : ℕ) := Fin k → Fin s → Draw (Patch m)

noncomputable def request (d : Device m) (S : Draw (Patch m))
    (C : F2 → (SurfReg n m → ℂ) → ℝ) (ψ : SurfReg n m → ℂ) : Act n → ℝ
  | .read i .t => S.expect fun p => ((Act.read i .t).actual (d.site p)).eval C ψ
  | a => (a.actual d.plain).eval C ψ

theorem request_eq (d : Device m) (S : Draw (Patch m))
    (C : F2 → (SurfReg n m → ℂ) → ℝ) (ψ : SurfReg n m → ℂ) (a : Act n) :
    request d S C ψ a = S.expect fun p => (a.actual (d.site p)).eval C ψ := by
  cases a with
  | gate | merge => exact (S.expect_const _).symm
  | read i dst =>
    cases dst with
    | t => rfl
    | zero | plus | y => exact (S.expect_const _).symm

noncomputable def run : {k : ℕ} → Controller n s Y k → Devices m k s →
    Supplies m k s → (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, _, _, ψ, y => if y = z then mass ψ else 0
  | _, .step c a next, D, S, ψ, y =>
    request (D 0 c) (S 0 c)
      (fun b φ => run (next b) (fun i => D i.succ) (fun i => S i.succ) φ y) ψ a

noncomputable def reserved (P : Controller n s Y k) (D : Devices m k s)
    (S : Supplies m k s) (ψ : SurfReg n m → ℂ) (y : Y) : ℝ :=
  (Draw.all fun i => Draw.all (S i)).expect fun p =>
    P.eval (fun i j a => a.actual ((D i j).site (p i j))) ψ y

theorem run_eq (P : Controller n s Y k) (D : Devices m k s)
    (S : Supplies m k s) (ψ : SurfReg n m → ℂ) (y : Y) :
    run P D S ψ y = reserved P D S ψ y := by
  induction P generalizing ψ with
  | output z =>
    rw [run, reserved]
    simp only [Controller.eval, Draw.expect_const]
  | step c a next ih =>
    rw [run, request_eq, reserved, Draw.expect_cons]
    simp only [Controller.eval, Fin.cons_zero, Fin.cons_succ]
    rw [← Draw.expect_at (S 0) c]
    apply congrArg (Draw.expect (Draw.all (S 0)))
    funext row
    simp_rw [ih]
    unfold reserved
    rw [Draw.expect_instrument]

end OnDemand

variable {Ω Loc Y : Type} [Fintype Ω] [DecidableEq Y] {k n s K r : ℕ}

namespace Grid

variable [DecidableEq Loc] {path : Ω → Finset Loc} {N₀ : ℝ}
    (D : Grid path N₀ K r k s)

noncomputable def onDemand (P : Controller n s Y k) (μ : Ω → ℝ)
    (ψ : SurfReg n (K + 1) → ℂ) (y : Y) : ℝ :=
  ∑ ω, μ ω * OnDemand.run P (fun i j => hardware (D i j).port ω)
    (fun i j => (D i j).plant.sample ω) ψ y

theorem onDemand_eq (P : Controller n s Y k) (μ : Ω → ℝ) (ψ : SurfReg n (K + 1) → ℂ) :
    onDemand D P μ ψ = P.physical (schedule D) (Draw.law (supplies D) μ) ψ := by
  funext y
  rw [onDemand, Controller.physical, Fintype.sum_sigma]
  refine sum_congr rfl fun ω _ => ?_
  rw [OnDemand.run_eq, OnDemand.reserved, Draw.expect, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_assoc]
  rfl

end Grid

namespace Sweep

variable [DecidableEq (Locations K r n k s)]

noncomputable def onDemand (hn : 0 < n) (P : Logical.Circuit n Y k)
    (sel : Act (n + 1) → Fin s) (path : Ω → Finset (Locations K r n k s))
    (marks : Raw.Marks Ω (Locations K r n k s) (K + 1))
    (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  Grid.onDemand (Layout.grid path (Raw.values path marks)) (compile hn P sel) μ
    (encode (K + 1) ψ)

/-- The same law for every input, with all address reservations fixed
before drawing the global fault path. No rate or goodness premise. -/
theorem onDemand_eq (hn : 0 < n) (P : Logical.Circuit n Y k)
    (sel : Act (n + 1) → Fin s) (path : Ω → Finset (Locations K r n k s))
    (marks : Raw.Marks Ω (Locations K r n k s) (K + 1))
    (μ : Ω → ℝ) (ψ : Logical.State n) :
    onDemand hn P sel path marks μ ψ = output hn P sel path marks μ ψ :=
  Grid.onDemand_eq _ _ _ _

end Sweep

end LatticeSurgery.Seam.Parallel.Register.Factory
