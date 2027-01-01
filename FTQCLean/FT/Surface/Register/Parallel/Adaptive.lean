/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Register
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# Adaptive decoded parity measurements on a surface-code register

A controller sees only the decoded bit. It can choose the next patch pair,
the parity basis, and any one of the physical regions reserved for that
step. Each leaf returns a classical output. The ideal and implemented laws
are sums of Born masses, with no postselection.

The physical support is drawn globally before execution. At a merge the
Pauli and report labels can depend on the global random seed and **all**
earlier detailed records, even the private ones. They cannot depend on
the current merge's future outcomes. All possible regions are charged
under the original law before the controller selects one. No conditional
noise hypothesis on a past measurement record is used.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel

/-- One reserved region. Previous records are listed most recent first. -/
structure Region (Ω : Type) (m : ℕ) where
  loc : Ω → Finset (Operation m m)
  faults : List (Record m m) → Ω → Faults m m
  onPath : ∀ h ω, (faults h ω).On (loc ω)

/-- Each of the `k` steps has `s` possible physical implementations. -/
abbrev Layout (Ω : Type) (m k s : ℕ) := Fin k → Fin s → Region Ω m

/-- An adaptive classical controller. Each node chooses a pair, basis
and region. It branches only on the publicly decoded bit. -/
inductive Program (n s : ℕ) (Y : Type) : ℕ → Type
  | output (y : Y) : Program n s Y 0
  | merge {k : ℕ} (c : Fin s) (g : Pair n) (next : F2 → Program n s Y k) :
      Program n s Y (k + 1)

variable {n m k s : ℕ} {Ω Y : Type}

def Unsafe (D : Layout Ω m k s) (ω : Ω) : Prop :=
  ∃ i c, Uncorrectable ((D i c).loc ω)

namespace Program

variable [DecidableEq Y]

/-- The ideal adaptive law on an unnormalized register vector. -/
noncomputable def ideal : {k : ℕ} → Program n s Y k → (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, ψ, y => if y = z then mass ψ else 0
  | _, .merge _ g next, ψ, y => ∑ b, (next b).ideal (g.ideal m b *ᵥ ψ) y

/-- Sum the detailed records of the actual corrected circuit. Only the
fault label selection at later merges may inspect private outcomes. -/
noncomputable def run : {k : ℕ} → Program n s Y k → Layout Ω m k s →
    List (Record m m) → Ω → (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, _, _, _, ψ, y => if y = z then mass ψ else 0
  | _, .merge c g next, D, h, ω, ψ, y =>
    ∑ r, (next r.bit).run (fun i => D i.succ) (r :: h) ω
      (g.actual ((D 0 c).faults h ω) r *ᵥ ψ) y

theorem ideal_smul (P : Program n s Y k) (a : ℂ) (ψ : SurfReg n m → ℂ) (y : Y) :
    P.ideal (a • ψ) y = Complex.normSq a * P.ideal ψ y := by
  induction P generalizing ψ with
  | output z => simp [ideal, mass_smul, mul_ite]
  | merge c g next ih =>
    simp only [ideal, Matrix.mulVec_smul, ih, Finset.mul_sum]

theorem ideal_nonneg (P : Program n s Y k) (ψ : SurfReg n m → ℂ) (y : Y) :
    0 ≤ P.ideal ψ y := by
  induction P generalizing ψ with
  | output z =>
    rw [ideal]
    split_ifs
    · exact mass_nonneg _
    · exact le_rfl
  | merge c g next ih => rw [ideal]; exact sum_nonneg fun b _ => ih b _

theorem run_nonneg (P : Program n s Y k) (D : Layout Ω m k s)
    (h : List (Record m m)) (ω : Ω) (ψ : SurfReg n m → ℂ) (y : Y) :
    0 ≤ P.run D h ω ψ y := by
  induction P generalizing h ψ with
  | output z =>
    rw [run]
    split_ifs
    · exact mass_nonneg _
    · exact le_rfl
  | merge c g next ih => rw [run]; exact sum_nonneg fun r _ => ih r.bit _ _ _

variable [Fintype Y]

theorem sum_ideal (P : Program n s Y k) (ψ : SurfReg n m → ℂ) :
    ∑ y, P.ideal ψ y = mass ψ := by
  induction P generalizing ψ with
  | output z => simp [ideal]
  | merge c g next ih =>
    simp only [ideal]
    rw [sum_comm]
    exact (sum_congr rfl fun b _ => ih b _).trans (mass_tp (g.tp_ideal m) ψ)

theorem sum_run (P : Program n s Y k) (D : Layout Ω m k s)
    (h : List (Record m m)) (ω : Ω) (ψ : SurfReg n m → ℂ) :
    ∑ y, P.run D h ω ψ y = mass ψ := by
  induction P generalizing h ψ with
  | output z => simp [run]
  | merge c g next ih =>
    simp only [run]
    rw [sum_comm]
    exact (sum_congr rfl fun r _ => ih r.bit _ _ _).trans (mass_tp (g.tp_actual _) ψ)

omit [Fintype Y] in
/-- On a good global support, every previous transcript leads to the
same output law as in the ideal computation. -/
theorem run_eq_ideal (P : Program n s Y k) (D : Layout Ω m k s)
    (h : List (Record m m)) (ω : Ω) (good : ¬ Unsafe D ω)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    P.run D h ω ψ = P.ideal ψ := by
  induction P generalizing h ψ with
  | output z => funext y; rw [run, ideal]
  | merge c g next ih =>
    let f := (D 0 c).faults h ω
    have ok : ¬ f.Fails := fun bad => good ⟨0, c, f, (D 0 c).onPath h ω, bad⟩
    have right := g.resolves f ok
    have tail : ¬ Unsafe (fun i => D i.succ) ω := by
      rintro ⟨i, c, bad⟩
      exact good ⟨i.succ, c, bad⟩
    funext y
    rw [run, ideal]
    refine Eq.trans (sum_congr rfl fun r _ => ?_)
      (right.continuation (fun b φ => (next b).ideal φ y)
        (fun b a φ => (next b).ideal_smul a φ y) enc)
    have mem : g.actual f r *ᵥ ψ ∈ surfRegCode n m := by
      obtain ⟨a, law⟩ := right.branch r
      rw [law ψ enc]
      exact Submodule.smul_mem _ _ (g.maps _ enc)
    exact congrFun (ih r.bit _ (r :: h) tail mem) y

theorem ideal_dist (P : Program n s Y k) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) :
    IsProbDist (P.ideal ψ) :=
  ⟨P.ideal_nonneg ψ, (P.sum_ideal ψ).trans unit⟩

theorem run_dist (P : Program n s Y k) (D : Layout Ω m k s) (ω : Ω)
    {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) : IsProbDist (P.run D [] ω ψ) :=
  ⟨P.run_nonneg D [] ω ψ, (P.sum_run D [] ω ψ).trans unit⟩

variable [Fintype Ω]

/-- The unconditioned physical output law, including failed histories. -/
noncomputable def physical (P : Program n s Y k) (D : Layout Ω m k s) (μ : Ω → ℝ)
    (ψ : SurfReg n m → ℂ) (y : Y) : ℝ := ∑ ω, μ ω * P.run D [] ω ψ y

theorem physical_dist (P : Program n s Y k) (D : Layout Ω m k s)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1) :
    IsProbDist (P.physical D μ ψ) := by
  refine ⟨fun y => sum_nonneg fun ω _ =>
    mul_nonneg (hμ.nonneg ω) (P.run_nonneg D [] ω ψ y), ?_⟩
  unfold physical
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, sum_run, unit, mul_one]
  exact hμ.sum_eq_one

open scoped Classical in
theorem statDist_le (P : Program n s Y k) (D : Layout Ω m k s)
    {μ : Ω → ℝ} (hμ : IsProbDist μ) {ψ : SurfReg n m → ℂ} (unit : mass ψ = 1)
    (enc : ψ ∈ surfRegCode n m) :
    statDist (P.physical D μ ψ) (P.ideal ψ) ≤ ∑ ω with Unsafe D ω, μ ω :=
  statDist_mixture_le hμ.nonneg hμ.sum_eq_one (fun ω => P.run_dist D ω unit)
    (P.ideal_dist unit) (Unsafe D) (fun ω h => P.run_eq_ideal D [] ω h enc)

end Program

end LatticeSurgery.Seam.Parallel
