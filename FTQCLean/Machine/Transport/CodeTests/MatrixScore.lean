/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutScore
import FTQCLean.Machine.Transport.CodeTests.RankScore

/-!
# Rank bounds for a test on a joint system and reference

A single condition covers a framed Choi test of syndrome extraction
and subspace tests on the data with any reference. A discount `x`
accounts for tolerated errors. All masses here are unnormalized.
-/

open Finset Matrix ManyBody Pauli Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport

variable {δ I J : Type} [Fintype δ] [DecidableEq δ] [Fintype I]
  {C : StabCode δ} {G : J → Pauli δ} {η x : ℝ}
  {T : Matrix (δ → F2) I ℂ → ℝ}

/-- A nonnegative test on the amplitude matrix of a joint pure state.
The same rank cap must hold on all columns. -/
structure MatrixScore (C : StabCode δ) (η x : ℝ)
    (T : Matrix (δ → F2) I ℂ → ℝ) : Prop where
  positive : 0 < x
  nonneg : ∀ Y, 0 ≤ T Y
  cut (Y : Matrix (δ → F2) I ℂ) (D : Finset δ) (m : ℕ)
    (h : ∀ i, cutRank D (Y.col i) ≤ 2 ^ m) :
    exp (C.cutEbits D * η) * (x * T Y) ≤ 2 ^ m * ‖Y‖ ^ 2

namespace MatrixScore

theorem zero (h : MatrixScore C η x T) : T 0 = 0 := by
  have he := h.cut 0 ∅ 0 fun i => by
    rw [pow_zero]
    exact cutRank_empty_le_one _
  rw [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right he (exp_pos _)) h.positive) (h.nonneg _)

/-- Rejection on a classical condition carries no cost. -/
theorem accept (h : MatrixScore C η x T) (p : Prop) [Decidable p] :
    MatrixScore C η x (fun Y => if p then T Y else 0) := by
  by_cases hp : p
  · simpa only [hp, ↓reduceIte] using h
  refine ⟨h.positive, by simp [hp], ?_⟩
  intro Y D m _
  simp only [hp, ↓reduceIte, mul_zero]
  positivity

/-- Pauli-frame extraction on a normalized Bell input has no discount.
The input and output both have one qubit per data label. -/
theorem frame (hG : C.IsGeneratedBy G) (s : J → F2) (F : Pauli δ) :
    MatrixScore C (log 2) 1 (lineWeight (frameLine G s F)) := by
  refine ⟨zero_lt_one, fun Y => lineWeight_nonneg .., fun Y D m h => ?_⟩
  rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2), one_mul]
  exact hG.frameLine_cut_bound D s F Y h

private theorem unnormalize {Q : QCode (δ → F2)} {z : (δ → F2) → ℂ}
    (h : RankScore C z η (x * projectionScore Q z)) (D : Finset δ) :
    let φ : EuclideanSpace ℂ (δ → F2) := WithLp.toLp 2 z
    exp (C.cutEbits D * η) * (x * ‖toEuclideanLin Q.projMatrix φ‖ ^ 2) ≤
      cutRank D z * ‖φ‖ ^ 2 := by
  intro φ
  have he := h.cut D
  dsimp only [projectionScore] at he
  by_cases hz : φ = 0
  · simp [hz]
  rw [← mul_div_assoc, ← mul_div_assoc] at he
  exact (div_le_iff₀ (by positivity : 0 < ‖φ‖ ^ 2)).mp he

/-- Discarding a reference adds no dimension factor to a data test. -/
theorem project {Q : QCode (δ → F2)} (hx : 0 < x)
    (h : ∀ z, RankScore C z η (x * projectionScore Q z)) :
    MatrixScore C η x (fun Y : Matrix (δ → F2) I ℂ => ‖Q.projMatrix * Y‖ ^ 2) := by
  refine ⟨hx, fun _ => sq_nonneg _, fun Y D m hm => ?_⟩
  rw [frobenius_sq_cols, frobenius_sq_cols, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [col_mul_eq_mulVec_col]
  exact (unnormalize (h (Y.col i)) D).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm i) (sq_nonneg _))

end MatrixScore

end AtomArray.Transport
