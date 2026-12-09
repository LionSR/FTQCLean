/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.MatrixIsometry
import FTQCLean.Circuit.QuantumRecordInstrument

/-!
# Gram preservation at a recorded boundary

The next operation can be an adjoint of an encoder, which need not be
trace preserving away from its codespace. Equal Gram matrices of the
actual composed Kraus operators suffice for exact preservation of each
true report's Born mass, without asserting a global channel property
of the adjoint itself.
-/

open Matrix Finset

namespace FTQCLean.CircuitGram

variable {A B C S : Type}

/-- An isometry preserves the mixed inner product of two independently
chosen input columns. This is stronger than preserving squared norms. -/
theorem dot_isometry_mulVec [Fintype A] [Fintype B] [DecidableEq A]
    {V : Matrix B A ℂ} (hV : Vᴴ * V = 1) (u v : A → ℂ) :
    star (V *ᵥ u) ⬝ᵥ (V *ᵥ v) = star u ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
    Matrix.vecMul_one]

/-- Fixed-codeword embedding on a single tensor factor preserves the
inner product of arbitrary coefficients stored in the remaining factors. -/
theorem dot_fixedKet [Fintype A] [Fintype S] (v : A → ℂ)
    (hv : (∑ a, star (v a) * v a) = 1) (u w : S → ℂ) :
    (∑ t : A × S, star (v t.1 * u t.2) * (v t.1 * w t.2)) =
      ∑ s, star (u s) * w s := by
  rw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro s _
  calc
    _ = ∑ a, (star (v a) * v a) * (star (u s) * w s) := by
      apply sum_congr rfl
      intro a _
      simp only [star_mul]
      ring
    _ = _ := by rw [← sum_mul, hv, one_mul]

end FTQCLean.CircuitGram

namespace FTQCLean.RecordedKraus

variable {A B C F : Type} [Fintype A] [Fintype B] [Fintype C]

/-- Replace operators but preserve their actual common record type and
hidden alternatives, rather than relabeling the outcome after decoding. -/
abbrev replaceOps (K : KrausFamily A B) (L : K.Index → Matrix C A ℂ) :
    KrausFamily A C := ⟨K.Index, L⟩

omit [Fintype A] in
theorem replaceOps_effect (K : KrausFamily A B) (L : K.Index → Matrix C A ℂ)
    (hL : ∀ i, (L i)ᴴ * L i = (K.op i)ᴴ * K.op i) :
    (replaceOps K L).effect = K.effect :=
  sum_congr rfl fun i _ => hL i

omit [Fintype A] in
theorem replaceOps_isTP [DecidableEq A] (K : KrausFamily A B)
    (L : K.Index → Matrix C A ℂ)
    (hL : ∀ i, (L i)ᴴ * L i = (K.op i)ᴴ * K.op i) (hK : K.IsTP) :
    (replaceOps K L).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, replaceOps_effect K L hL]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hK

/-- Equality of conditional effects implies equality of the trace for
any input operator, including matrix units of an untouched reference. -/
theorem trace_branch_of_gram (K : KrausFamily A B) (L : K.Index → Matrix C A ℂ)
    (i : K.Index) (hi : (L i)ᴴ * L i = (K.op i)ᴴ * K.op i) (ρ : Matrix A A ℂ) :
    (branch (replaceOps K L) ρ i).trace = (branch K ρ i).trace := by
  unfold branch
  change (L i * ρ * (L i)ᴴ).trace = (K.op i * ρ * (K.op i)ᴴ).trace
  rw [Matrix.trace_mul_comm (L i * ρ), ← Matrix.mul_assoc, hi,
    Matrix.mul_assoc, Matrix.trace_mul_comm ((K.op i)ᴴ)]

/-- The sub-effect belonging to a single actual report. It is an
operator on the original input, not a renormalized output state. -/
noncomputable def reportEffect [DecidableEq F] (K : KrausFamily A B)
    (report : K.Index → F) (f : F) : Matrix A A ℂ :=
  ∑ i with report i = f, (K.op i)ᴴ * K.op i

/-- Each report weight is given by the corresponding effect, including
if the input operator is an off-diagonal matrix unit. -/
theorem trace_outcome_eq_trace_effect [DecidableEq F] (K : KrausFamily A B)
    (report : K.Index → F) (ρ : Matrix A A ℂ) (f : F) :
    (outcome K report ρ f).trace = (reportEffect K report f * ρ).trace := by
  simp only [outcome, reportEffect, Matrix.sum_mul, Matrix.trace_sum]
  apply sum_congr rfl
  intro i _
  unfold branch
  rw [Matrix.trace_mul_comm (K.op i * ρ), Matrix.mul_assoc]

omit [Fintype A] in
/-- Pointwise Gram preservation on the indicated fiber fixes its
effect; no condition on preparations for other reports is needed. -/
theorem reportEffect_of_gram [DecidableEq F] (K : KrausFamily A B)
    (L : K.Index → Matrix C A ℂ) (report : K.Index → F) (f : F)
    (hL : ∀ i, report i = f → (L i)ᴴ * L i = (K.op i)ᴴ * K.op i) :
    reportEffect (replaceOps K L) report f = reportEffect K report f :=
  sum_congr rfl fun i hi => hL i (mem_filter.mp hi).2

theorem trace_outcome_of_gram [DecidableEq F] (K : KrausFamily A B)
    (L : K.Index → Matrix C A ℂ) (report : K.Index → F) (ρ : Matrix A A ℂ) (f : F)
    (hL : ∀ i, report i = f → (L i)ᴴ * L i = (K.op i)ᴴ * K.op i) :
    (outcome (replaceOps K L) report ρ f).trace = (outcome K report ρ f).trace := by
  rw [trace_outcome_eq_trace_effect, trace_outcome_eq_trace_effect,
    reportEffect_of_gram K L report f hL]

end FTQCLean.RecordedKraus
