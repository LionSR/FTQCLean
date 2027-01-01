/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.KrausRecordDeviation

/-! # Regression checks for aligned recorded deviations -/

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace FTQCLean.KrausRecordTraceNorm.Tests

/-- A zero amplitude budget distinguishes the actual operators, not just their channels. -/
example {O : Type} [Fintype O] {m n : ℕ} (K L : O → Matrix (Fin m) (Fin n) ℂ)
    (hD : ∑ o, (K o - L o)ᴴ * (K o - L o) ≤ 0) (o : O) : K o = L o :=
  congrFun (eq_of_gram_le_zero K L hD) o

private def record (b : Bool) (x : Bool) : Matrix (Fin 1) (Fin 1) ℂ :=
  if x = b then 1 else 0

private theorem record_complete (b : Bool) : ∑ x, (record b x)ᴴ * record b x = 1 := by
  cases b <;> simp [record]

private theorem record_gram :
    ∑ x, (record false x - record true x)ᴴ * (record false x - record true x) =
      (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [record, two_smul]

/-- Equal reduced channels are not interchangeable as recorded channels:
the two matched classical blocks are individually nonzero. -/
example (X : Matrix (Fin 1) (Fin 1) ℂ) :
    (record false false * X * (record false false)ᴴ -
      record true false * X * (record true false)ᴴ) = X ∧
    (record false true * X * (record false true)ᴴ -
      record true true * X * (record true true)ᴴ) = -X := by
  simp [record]

/-- Both swapped record columns meet the physical norm bound jointly. -/
example (X : Matrix (Fin 1) (Fin 1) ℂ) (hX : X.IsHermitian) :
    ∑ x, traceNorm (record false x * X * (record false x)ᴴ -
      record true x * X * (record true x)ᴴ) ≤ 2 * Real.sqrt 2 * traceNorm X := by
  apply sum_outcome_traceNorm_deviation_le _ _ (record_complete false) (record_complete true)
    (Real.sqrt_nonneg 2) _ X hX
  rw [Real.sq_sqrt (by norm_num), record_gram]
  norm_num

/-- Tensor lift checks the Gram bound on the physical subsystem only. -/
example (e : Fin 2 ≃ Fin 2 × Fin 1) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) :
    (∑ x, let A := referenced e e (record false x)
          let B := referenced e e (record true x)
          traceNorm (A * X * Aᴴ - B * X * Bᴴ)) ≤ 2 * Real.sqrt 2 * traceNorm X := by
  apply referenced_sum_outcome_traceNorm_deviation_le _ _
    (record_complete false) (record_complete true) (Real.sqrt_nonneg 2) _ e e X hX
  rw [Real.sq_sqrt (by norm_num), record_gram]
  norm_num

end FTQCLean.KrausRecordTraceNorm.Tests

section AlignedInput

open FTQCLean.KrausRecordTraceNorm

/-- With the same instrument, the joint bound reduces to trace contraction
on the difference of two signed inputs. -/
example {O : Type} [Fintype O] {m n : ℕ} (K : O → Matrix (Fin m) (Fin n) ℂ)
    (hK : ∑ o, (K o)ᴴ * K o = 1) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    ∑ o, traceNorm (K o * X * (K o)ᴴ - K o * Y * (K o)ᴴ) ≤ traceNorm (X - Y) := by
  simpa only [zero_mul, mul_zero, add_zero] using
    sum_outcome_traceNorm_input_and_deviation_le K K hK hK (δ := 0)
      (by norm_num) (by simp) X Y hX hY

end AlignedInput
