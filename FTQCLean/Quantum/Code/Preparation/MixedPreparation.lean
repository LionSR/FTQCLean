/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.SpreadOverlap
import FTQCLean.Quantum.Register.DataState
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# Mixed-state preparation with bounded spread

Classical randomization can choose both the product basis input and
the circuit. The output is the data state with the workspace discarded.
A common acceptance test works for all randomized outputs and their
limits.
-/

open Matrix
open scoped ComplexOrder MatrixOrder

namespace QCode

variable {ι η X : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype X] [DecidableEq X] {s t : ℕ}
    {U : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ} {σ : Matrix (ι → X) (ι → X) ℂ}

/-- The closed convex hull of the data outputs of spread-`(s, t)` preparations. -/
noncomputable def spreadStates (ι η X : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype η] [DecidableEq η] [Fintype X] [DecidableEq X] (s t : ℕ) :
    Set (Matrix (ι → X) (ι → X) ℂ) :=
  closure (convexHull ℝ {ρ | ∃ U : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ,
    Spread U s t ∧ ∃ x, ρ = dataState (prepared U x)})

theorem Spread.dataState_mem (h : Spread U s t) (x : ι ⊕ η → X) :
    dataState (prepared U x) ∈ spreadStates ι η X s t :=
  subset_closure (subset_convexHull ℝ _ ⟨U, h, x, rfl⟩)

/-- A single observable giving an upper bound for every pure preparation
also bounds the mixed data state, including arbitrary classical mixtures. -/
theorem trace_test_spreadStates {B : Matrix (ι → X) (ι → X) ℂ} {a : ℝ}
    (hσ : σ ∈ spreadStates ι η X s t)
    (h : ∀ U : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ, Spread U s t →
      ∀ x, (B * dataState (prepared U x)).trace.re ≤ a) :
    σ.PosSemidef ∧ σ.trace = 1 ∧ (B * σ).trace.re ≤ a := by
  let T := {ρ : Matrix (ι → X) (ι → X) ℂ | ρ.PosSemidef ∧ ρ.trace = 1 ∧ (B * ρ).trace.re ≤ a}
  have hc : IsClosed T := by
    have h₁ : IsClosed {ρ : Matrix (ι → X) (ι → X) ℂ | ρ.PosSemidef} :=
      isClosed_setOfPred_posSemidef
    have h₂ : IsClosed {ρ : Matrix (ι → X) (ι → X) ℂ | ρ.trace = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h₃ : IsClosed {ρ | (B * ρ).trace.re ≤ a} := isClosed_le (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  have hv : Convex ℝ T := by
    rintro ρ ⟨hp, ht, he⟩ τ ⟨hq, hu, hf⟩ u v hu' hv' huv
    refine ⟨(hp.smul hu').add (hq.smul hv'), ?_, ?_⟩
    · rw [trace_add, trace_smul, trace_smul, ht, hu, ← add_smul, huv, one_smul]
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left he hu')
      (mul_le_mul_of_nonneg_left hf hv')).trans_eq (by rw [← add_mul, huv, one_mul])
  refine closure_minimal (convexHull_min ?_ hv) hc hσ
  rintro _ ⟨U, hU, x, rfl⟩
  exact ⟨dataState_posSemidef _, by rw [trace_dataState, norm_prepared hU.unitary]; simp, h U hU x⟩

end QCode
