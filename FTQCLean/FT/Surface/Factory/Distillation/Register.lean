/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Rejection

/-!
# Physical factory observations in the adaptive register

The complete register output can be evaluated on the same observations
as SlotBound and ReadOp. Every rejection is present at its original
weight. This equality holds for all controllers and input amplitudes,
independently of any bound on the fault rate.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m k s n : ℕ} {N₀ p : ℝ}

namespace Grid

variable [DecidableEq Loc] (D : Grid path N₀ K r k s)
  {Y : Type} [DecidableEq Y] [Fintype Ω]

noncomputable def observedSchedule : Schedule (Observation D) (K + 1) k s :=
  fun i j t => (hardware (D i j).port (Draw.seed (reports D) t)).site (state D i j t)

noncomputable def observedOutput (P : Controller n s Y k) (μ : Ω → ℝ)
    (ψ : SurfReg n (K + 1) → ℂ) : Y → ℝ :=
  P.physical (observedSchedule D) (Draw.weightAt (reports D) μ) ψ

private noncomputable def runWith (P : Controller n s Y k) (μ : Ω → ℝ)
    (ψ : SurfReg n (K + 1) → ℂ) (S : Ω → Draw (Fin k → Fin s → Patch (K + 1))) : Y → ℝ :=
  P.physical (fun i j t => (hardware (D i j).port t.fst).site ((S t.fst).value t.snd i j))
    (Draw.law S μ) ψ

theorem observed_eq (P : Controller n s Y k) (μ : Ω → ℝ) (ψ : SurfReg n (K + 1) → ℂ) :
    observedOutput D P μ ψ = P.physical (schedule D) (Draw.law (supplies D) μ) ψ := by
  let S := fun ω => (reports D ω).map fill
  have hS : S = supplies D := funext (forget D)
  refine Eq.trans (b := runWith D P μ ψ S) ?_ (congrArg (runWith D P μ ψ) hS)
  funext y
  let onTape : Schedule (Draw.Joint (reports D)) (K + 1) k s := fun i j t =>
    (hardware (D i j).port t.fst).site (fill ((reports D t.fst).value t.snd) i j)
  exact Draw.sum_observed (reports D) μ (fun t => P.run onTape t ψ y)

omit [Fintype Ω] in
theorem supply_eq (i : Fin k) (j : Fin s) {a b : Fin n} (ne : a ≠ b)
    (y : Observation D → PatchWord (K + 1)) (t : Observation D) :
    (observedSchedule D i j t).supply = (readOp D i j ne y).out t := rfl

end Grid

namespace Sweep

variable {Y : Type} [DecidableEq Y] [Fintype Ω] [DecidableEq (Locations K r n k s)]

/-- Equality through the public compiled output, including the memory rounds. -/
theorem observed_eq (hn : 0 < n) (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (path : Ω → Finset (Locations K r n k s))
    (marks : Raw.Marks Ω (Locations K r n k s) (K + 1))
    (μ : Ω → ℝ) (ψ : Logical.State n) :
    let D : Grid path 10 K r (steps n k) s := Layout.grid path (Raw.values path marks)
    Grid.observedOutput D (compile hn P sel) μ (encode (K + 1) ψ) =
      output hn P sel path marks μ ψ := by
  intro D
  exact Grid.observed_eq D _ _ _

end Sweep

end LatticeSurgery.Seam.Parallel.Register.Factory
