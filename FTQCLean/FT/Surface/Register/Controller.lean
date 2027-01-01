/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Instrument
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# Adaptive register output distributions

A controller has at most `k` instructions along any path, with `s` sites
reserved per step. Only public decoded bits control the future execution.
Private records are summed at each instruction. The global seed supplies
all sites before an outcome is sampled. It need not factor across sites.
-/

open Finset Matrix SurfaceComputation PatchRegister

namespace LatticeSurgery.Seam.Parallel.Register

variable {n m : ℕ}
variable {s k : ℕ} {Ω Y : Type}

abbrev Schedule (Ω : Type) (m k s : ℕ) := Fin k → Fin s → Ω → Site m

abbrev Implementation (n m k s : ℕ) :=
  Fin k → Fin s → Act n → Instrument n m

inductive Controller (n s : ℕ) (Y : Type) : ℕ → Type
  | output {k : ℕ} (y : Y) : Controller n s Y k
  | step {k : ℕ} (c : Fin s) (a : Act n) (next : F2 → Controller n s Y k) :
      Controller n s Y (k + 1)

namespace Controller

variable [DecidableEq Y]

noncomputable def eval : {k : ℕ} → Controller n s Y k → Implementation n m k s →
    (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, _, ψ, y => if y = z then mass ψ else 0
  | _, .step c a next, D, ψ, y =>
    (D 0 c a).eval (fun b φ => (next b).eval (fun i => D i.succ) φ y) ψ

noncomputable def ideal (P : Controller n s Y k) : (SurfReg n m → ℂ) → Y → ℝ :=
  P.eval fun _ _ a => a.ideal m

noncomputable def run (P : Controller n s Y k) (D : Schedule Ω m k s) (ω : Ω) :=
  P.eval fun i c a => a.actual (D i c ω)

theorem eval_smul (P : Controller n s Y k) (D : Implementation n m k s) (a : ℂ)
    (ψ : SurfReg n m → ℂ) (y : Y) :
    P.eval D (a • ψ) y = Complex.normSq a * P.eval D ψ y := by
  induction P generalizing ψ with
  | output z => simp [eval, mass_smul, mul_ite]
  | step c g next ih => simp only [eval, Instrument.eval, Matrix.mulVec_smul, ih, Finset.mul_sum]

theorem ideal_smul (P : Controller n s Y k) (a : ℂ) (ψ : SurfReg n m → ℂ) (y : Y) :
    P.ideal (a • ψ) y = Complex.normSq a * P.ideal ψ y :=
  P.eval_smul _ a ψ y

theorem eval_nonneg (P : Controller n s Y k) (D : Implementation n m k s)
    (ψ : SurfReg n m → ℂ) (y : Y) : 0 ≤ P.eval D ψ y := by
  induction P generalizing ψ with
  | output z =>
    rw [eval]
    split_ifs
    · exact mass_nonneg _
    · exact le_rfl
  | step c a next ih =>
    rw [eval, Instrument.eval]
    exact sum_nonneg fun _ _ => ih _ _ _

/-- No conditioning on a measured transcript. Goodness for every reserved site
suffices simultaneously for every controller and every encoded input. -/
theorem run_eq_ideal (P : Controller n s Y k) (D : Schedule Ω m k s) (ω : Ω)
    (good : ∀ i c, (D i c ω).Good) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    P.run D ω ψ = P.ideal ψ := by
  induction P generalizing ψ with
  | output z => funext y; simp [run, ideal, eval]
  | step c a next ih =>
    funext y
    have ok := good 0 c
    unfold run ideal
    rw [eval, eval]
    refine Eq.trans ?_ (a.continuation ok (fun b φ => (next b).ideal φ y)
      (fun b u φ => (next b).ideal_smul u φ y) enc)
    refine sum_congr rfl fun r _ => ?_
    exact congrFun (ih _ (fun i => D i.succ) (fun i => good i.succ)
      (a.actual_preserves ok r ψ enc)) y

variable [Fintype Y]

theorem sum_eval (P : Controller n s Y k) (D : Implementation n m k s)
    (ψ : SurfReg n m → ℂ) : ∑ y, P.eval D ψ y = mass ψ := by
  induction P generalizing ψ with
  | output z => simp [eval]
  | step c a next ih =>
    simp only [eval]
    exact (D 0 c a).total (fun b => (next b).eval (fun i => D i.succ))
      (fun b => ih b _) ψ

theorem ideal_dist (P : Controller n s Y k) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) :
    IsProbDist (P.ideal ψ) :=
  ⟨P.eval_nonneg _ ψ, (P.sum_eval _ ψ).trans unit⟩

theorem run_dist (P : Controller n s Y k) (D : Schedule Ω m k s) (ω : Ω)
    {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) : IsProbDist (P.run D ω ψ) :=
  ⟨P.eval_nonneg _ ψ, (P.sum_eval _ ψ).trans unit⟩

variable [Fintype Ω]

/-- Complete law, including all failed seeds and default outputs. -/
noncomputable def physical (P : Controller n s Y k) (D : Schedule Ω m k s) (μ : Ω → ℝ)
    (ψ : SurfReg n m → ℂ) (y : Y) := ∑ ω, μ ω * P.run D ω ψ y

theorem physical_dist (P : Controller n s Y k) (D : Schedule Ω m k s)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) :
    IsProbDist (P.physical D μ ψ) := by
  refine ⟨fun y => sum_nonneg fun ω _ =>
    mul_nonneg (hμ.nonneg ω) ((P.run_dist D ω unit).nonneg y), ?_⟩
  unfold physical
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, fun ω => (P.run_dist D ω unit).sum_eq_one, mul_one]
  exact hμ.sum_eq_one

open scoped Classical in
theorem statDist_le (P : Controller n s Y k) (D : Schedule Ω m k s)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1)
    (enc : ψ ∈ surfRegCode n m) (bad : Ω → Prop)
    (good : ∀ ω, 0 < μ ω → ¬ bad ω → ∀ i c, (D i c ω).Good) :
    statDist (P.physical D μ ψ) (P.ideal ψ) ≤ ∑ ω with bad ω, μ ω := by
  let B := fun ω => bad ω ∨ μ ω = 0
  have hB : ∑ ω with B ω, μ ω = ∑ ω with bad ω, μ ω := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hz : μ ω = 0 <;> simp [B, hz]
  rw [← hB]
  refine statDist_mixture_le hμ.nonneg hμ.sum_eq_one (fun ω => P.run_dist D ω unit)
    (P.ideal_dist unit) B ?_
  intro ω h
  exact P.run_eq_ideal D ω (good ω (lt_of_le_of_ne (hμ.nonneg ω)
    (fun eq => h (.inr eq.symm))) (fun hb => h (.inl hb))) enc

end Controller

end LatticeSurgery.Seam.Parallel.Register
