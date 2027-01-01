/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.Classical.Algebraic.SubfieldSubcode

/-!
# Trace orthogonality of linear codes

The generators `(0 | γ)` and `(η | 0)` of a CSS code over `𝔽_q`, `q = p^m`, commute as soon as `tr
(γ · η) = 0`, which for one pair of vectors is weaker than `γ · η = 0`. For *linear* codes over
`𝔽_q` nothing is gained: if the trace of `γ · η` vanishes for all `γ ∈ C₁` and `η ∈ C₂`, then so
does `γ · η`, since `C₁` contains the multiples `c γ` and the trace form is nondegenerate. Hence the
condition `C₁^⊥ ⊆ C₂` on the codes of a CSS code over `𝔽_q` is necessary as well.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 8.2.4, the remark after the construction of CSS codes over `GF(q)`.

## Main statements

* `LinearCode.forall_trace_dotProduct_eq_zero_iff`.
* `LinearCode.forall_trace_dotProduct_dual_iff`: trace orthogonality of `C₁^⊥` and `C₂^⊥` is
  `C₁^⊥ ⊆ C₂`.
-/

namespace LinearCode

variable (K : Type*) {L ι : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Fintype ι]

/-- For linear codes over the large field, all products have trace zero exactly when all products
are zero. -/
theorem forall_trace_dotProduct_eq_zero_iff (C₁ C₂ : LinearCode L ι) :
    (∀ γ ∈ C₁, ∀ η ∈ C₂, Algebra.trace K L (γ ⬝ᵥ η) = 0) ↔ ∀ γ ∈ C₁, ∀ η ∈ C₂, γ ⬝ᵥ η = 0 := by
  constructor
  · intro h γ hγ η hη
    refine (traceForm_nondegenerate K L).1 _ fun c => ?_
    have h1 := h (c • γ) (C₁.smul_mem c hγ) η hη
    rwa [smul_dotProduct, smul_eq_mul, mul_comm] at h1
  · intro h γ hγ η hη
    rw [h γ hγ η hη, map_zero]

/-- **The CSS condition over `GF(q)` cannot be weakened by the trace** (Gottesman, Section 8.2.4):
the `Z` checks from `C₁^⊥` and the `X` checks from `C₂^⊥` satisfy `tr (γ · η) = 0` for all pairs
exactly when `C₁^⊥ ⊆ C₂`. -/
theorem forall_trace_dotProduct_dual_iff (C₁ C₂ : LinearCode L ι) :
    (∀ γ ∈ C₁.dual, ∀ η ∈ C₂.dual, Algebra.trace K L (γ ⬝ᵥ η) = 0) ↔ C₁.dual ≤ C₂ := by
  rw [forall_trace_dotProduct_eq_zero_iff]
  constructor
  · intro h γ hγ
    rw [← dual_dual C₂]
    exact mem_dual.2 fun η hη => by
      rw [dotProduct_comm]
      exact h γ hγ η hη
  · intro h γ hγ η hη
    have h1 := h hγ
    rw [← dual_dual C₂] at h1
    rw [dotProduct_comm]
    exact mem_dual.1 h1 η hη

end LinearCode
