/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# Smoothing with a spectral cap

For a state `ρ`, the excess mass above a feasible spectral cap
`c I` is **exactly** its minimum trace distance from a normalized
state below this cap. Clip the high eigenvalues and fill the
vacant space in proportion to the remaining capacity.
-/

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]
    {ρ σ ω : Matrix A A ℂ} {c : ℝ}

/-- Excess spectral weight above `c`, that is `∑ (λᵢ - c)₊`. -/
noncomputable def overflow (ρ : Matrix A A ℂ) (c : ℝ) : ℝ :=
  (ρ - c • (1 : Matrix A A ℂ))⁺.trace.re

/-- A cap forces the indicated error, even for an approximant
that does not commute with the target. -/
theorem overflow_le_traceDistance (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) (hc : σ ≤ c • (1 : Matrix A A ℂ)) :
    overflow ρ c ≤ traceDistance ρ σ := by
  have h := hρ.sub (isHermitian_one.smul (k := c) (by simp [IsSelfAdjoint]))
  have hp := h.posPartSupportProj_posSemidef
  rw [overflow, ← h.posPartSupportProj_mul_self, Matrix.mul_sub, trace_sub, Complex.sub_re]
  exact (sub_le_sub_left (hp.re_trace_mul_le_re_trace_mul hc) _).trans
    (re_trace_mul_sub_le_traceDistance hρ hσ ht hp.nonneg h.posPartSupportProj_le_one)

/-- It suffices to bound the signed discrepancy of every binary
effect. This is the dual form convenient for one-sided estimates. -/
theorem traceDistance_le_iff_effects (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) {δ : ℝ} :
    traceDistance ρ σ ≤ δ ↔ ∀ P : Matrix A A ℂ, 0 ≤ P → P ≤ 1 →
      (P * ρ).trace.re - (P * σ).trace.re ≤ δ := by
  refine ⟨fun h _ hp hu => (re_trace_mul_sub_le_traceDistance hρ hσ ht hp hu).trans h, ?_⟩
  intro h
  have hx := hρ.sub hσ
  rw [← (re_trace_posPart_eq_traceDistance hρ hσ ht).1, ← hx.posPartSupportProj_mul_self,
    Matrix.mul_sub, trace_sub, Complex.sub_re]
  exact h _ hx.posPartSupportProj_posSemidef.nonneg hx.posPartSupportProj_le_one

/-- A one-sided perturbation bound for a common substate `ω`.
It is useful when only the removed mass is known. -/
theorem traceDistance_le_of_substate (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (ht : ρ.trace = σ.trace) (hl : ω ≤ ρ) (hu : ω ≤ σ) :
    traceDistance ρ σ ≤ (ρ - ω).trace.re := by
  apply (traceDistance_le_iff_effects hρ hσ ht).mpr
  intro P hp hu'
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact ((nonneg_iff_posSemidef.mp hp).re_trace_mul_le_re_trace_mul
    (sub_le_sub_left hu ρ)).trans ((Matrix.le_iff.mp hl).re_trace_mul_le_of_le_one hu')

/-- Clipping to a nonnegative threshold preserves positivity. -/
theorem PosSemidef.clip (hρ : ρ.PosSemidef) (hc : 0 ≤ c) :
    0 ≤ ρ - (ρ - c • (1 : Matrix A A ℂ))⁺ := by
  have h := hρ.isHermitian.sub (PosSemidef.one.smul hc).isHermitian
  let P := h.posPartSupportProj
  have he : P * (ρ - c • (1 : Matrix A A ℂ)) = (ρ - c • (1 : Matrix A A ℂ))⁺ :=
    h.posPartSupportProj_mul_self
  have hp : P.PosSemidef := h.posPartSupportProj_posSemidef
  have hm : Commute P ρ := by
    have hh := congrArg Matrix.conjTranspose he
    rw [conjTranspose_mul, h.eq, hp.isHermitian.eq,
      (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).isHermitian.eq, ← he,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at hh
    exact (sub_left_inj.mp hh).symm
  have hq := ((Commute.one_left ρ).sub_left hm).mul_nonneg
    (sub_nonneg.mpr h.posPartSupportProj_le_one) hρ.nonneg
  rw [← he, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_sub_eq_add_sub,
    add_sub_right_comm]
  rw [Matrix.sub_mul, Matrix.one_mul] at hq
  exact add_nonneg hq (smul_nonneg hc hp.nonneg)

omit [DecidableEq A] in
private theorem fill (hω : 0 ≤ ω) (hu : ω ≤ σ) (hl : ω.trace.re ≤ 1)
    (hh : 1 ≤ σ.trace.re) :
    ∃ τ, ω ≤ τ ∧ τ ≤ σ ∧ τ.trace = 1 := by
  classical
  by_cases he : ω.trace.re = 1
  · exact ⟨ω, le_rfl, hu, Complex.ext he
      (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp hω).trace_nonneg).2.symm⟩
  have hd : 0 < σ.trace.re - ω.trace.re := sub_pos.mpr ((hl.lt_of_ne he).trans_le hh)
  let r := (1 - ω.trace.re) / (σ.trace.re - ω.trace.re)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hr' : r ≤ 1 := (div_le_one hd).mpr (sub_le_sub hh le_rfl)
  have hp : ω ≤ ω + r • (σ - ω) := le_add_of_nonneg_right (smul_nonneg hr (sub_nonneg.mpr hu))
  refine ⟨_, hp, ?_, Complex.ext ?_
    (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (hω.trans hp)).trace_nonneg).2.symm⟩
  · rw [add_comm, ← le_sub_iff_add_le]
    exact smul_le_of_le_one_left (sub_nonneg.mpr hu) hr'
  · rw [trace_add, Complex.add_re, trace_smul, Complex.smul_re, smul_eq_mul,
      trace_sub, Complex.sub_re]
    unfold r
    rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel, Complex.one_re]

/-- **Optimal spectral smoothing.** A feasible scalar cap can be
imposed at trace distance exactly equal to the overflow. -/
theorem exists_le_cap (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hc : 0 ≤ c) (hD : 1 ≤ c * Fintype.card A) :
    ∃ σ : Matrix A A ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ σ ≤ c • (1 : Matrix A A ℂ) ∧
      traceDistance ρ σ = overflow ρ c := by
  have h := hρ.isHermitian.sub (PosSemidef.one.smul hc).isHermitian
  have hu := sub_le_comm.mp (CFC.le_posPart h.isSelfAdjoint)
  have hl := sub_le_self ρ (CFC.posPart_nonneg (ρ - c • (1 : Matrix A A ℂ)))
  have hp := hρ.clip hc
  have hm : (ρ - (ρ - c • (1 : Matrix A A ℂ))⁺).trace.re ≤ 1 := by
    rw [trace_sub, ht, Complex.sub_re, Complex.one_re]
    exact sub_le_self _ (Complex.nonneg_iff.mp
      (nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)).trace_nonneg).1
  obtain ⟨σ, ha, hb, hs⟩ := fill hp hu hm (by
    rw [trace_smul, trace_one, Complex.smul_re, smul_eq_mul, Complex.natCast_re]
    exact hD)
  have hσ := nonneg_iff_posSemidef.mp (hp.trans ha)
  have he := ht.trans hs.symm
  refine ⟨σ, hσ, hs, hb, le_antisymm ?_
    (overflow_le_traceDistance hρ.isHermitian hσ.isHermitian he hb)⟩
  have hf := traceDistance_le_of_substate hρ.isHermitian hσ.isHermitian he hl ha
  rwa [sub_sub_cancel] at hf

end Matrix
