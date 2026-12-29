/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Analysis.TraceNorm.TraceDistance

/-!
# One measurement against a class of preparations

Keep the two error probabilities separate. In a protocol with
classical or quantum feedback, only the false acceptance probability
of a preparation can be multiplied by the number of responses.
-/

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]
    {ρ σ : Matrix A A ℂ} {C : Set (Matrix A A ℂ)} {ε q ε' q' : ℝ}

/-- A common binary test accepting the target except with error
at most `ε` and accepting every state from `C` with probability
at most `q`. Includes state normalization on both sides. -/
def TestAgainst (ρ : Matrix A A ℂ) (C : Set (Matrix A A ℂ)) (ε q : ℝ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∃ P : Matrix A A ℂ, 0 ≤ P ∧ P ≤ 1 ∧
    1 - ε ≤ (P * ρ).trace.re ∧
    ∀ σ ∈ C, σ.PosSemidef ∧ σ.trace = 1 ∧ (P * σ).trace.re ≤ q

theorem TestAgainst.mono (h : TestAgainst ρ C ε q) (hε : ε ≤ ε') (hq : q ≤ q') :
    TestAgainst ρ C ε' q' := by
  obtain ⟨hp, ht, P, hn, ho, hr, ha⟩ := h
  refine ⟨hp, ht, P, hn, ho, (sub_le_sub_left hε _).trans hr, fun σ hσ => ?_⟩
  obtain ⟨hs, ht', hb⟩ := ha σ hσ
  exact ⟨hs, ht', hb.trans hq⟩

theorem TestAgainst.traceDistance (h : TestAgainst ρ C ε q) (hσ : σ ∈ C) :
    1 - ε - q ≤ Matrix.traceDistance ρ σ := by
  obtain ⟨hp, ht, P, hn, ho, hr, ha⟩ := h
  obtain ⟨hs, ht', hb⟩ := ha σ hσ
  exact (sub_le_sub hr hb).trans (re_trace_mul_sub_le_traceDistance hp.isHermitian
    hs.isHermitian (ht.trans ht'.symm) hn ho)

end Matrix
