/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.QuantumRecordInstrument

/-!
# A fixed logical output with a live quantum spectator

The input can be mixed, with off-diagonal entries. Kraus alternatives
may leave different spectator states. The theorem factors the pure
logical label from each recorded output without discarding the spectator.
-/

open Finset Matrix
open scoped Matrix ComplexOrder Kronecker

namespace FTQCLean.RecordedKraus

variable {A L P F : Type} [Fintype A] [DecidableEq L]

/-- The Kraus row at a fixed logical output label, keeping the entire
other quantum factor in the output. No normalization is imposed here. -/
abbrev restrictLabel (K : KrausFamily A (L × P)) (target : L) : KrausFamily A P :=
  ⟨K.Index, fun i => (K.op i).submatrix (target, ·) id⟩

omit [Fintype A] [DecidableEq L] in
theorem restrictLabel_entry (K : KrausFamily A (L × P)) (target : L)
    (i : (restrictLabel K target).Index) (r : P) (a : A) :
    (restrictLabel K target).op i r a = K.op i (target, r) a := rfl

/-- A column condition implies a block statement for arbitrary input
operators. Rows whose logical label is not the target stay zero. -/
theorem fixedLabel_branch (K : KrausFamily A (L × P)) (target : L)
    (i : K.Index) (h : ∀ b a, b.1 ≠ target → K.op i b a = 0)
    (ρ : Matrix A A ℂ) (l l' : L) (r r' : P) :
    branch K ρ i (l, r) (l', r') =
      if l = target ∧ l' = target then branch (restrictLabel K target) ρ i r r' else 0 := by
  by_cases hl : l = target
  · subst l
    by_cases hl' : l' = target
    · subst l'
      simp only [true_and, ite_true, branch, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.submatrix_apply, id_eq]
    · simp only [hl', and_false, ite_false, branch, Matrix.mul_apply, Matrix.conjTranspose_apply,
        h (l', r') _ hl', star_zero, mul_zero, Finset.sum_const_zero]
  · simp only [hl, false_and, ite_false, branch, Matrix.mul_apply,
      h (l, r) _ hl, zero_mul, Finset.sum_const_zero]

variable [Fintype L] [Fintype P] [DecidableEq F]

omit [Fintype L] [Fintype P] in
/-- A recorded branch with a fixed logical output factors as its
logical projector tensored with its unnormalized quantum spectator. -/
theorem fixedLabel_outcome (K : KrausFamily A (L × P)) (target : L)
    (report : K.Index → F) (ρ : Matrix A A ℂ) (f : F)
    (h : ∀ k, report k = f → ∀ b a, b.1 ≠ target → K.op k b a = 0) :
    outcome K report ρ f =
      (Matrix.single target target (1 : ℂ)) ⊗ₖ outcome (restrictLabel K target) report ρ f := by
  classical
  ext ⟨l, r⟩ ⟨l', r'⟩
  rw [Matrix.kronecker_apply, Matrix.single_apply, outcome_entry, outcome_entry]
  have eqCond : (target = l ∧ target = l') ↔ (l = target ∧ l' = target) := by
    rw [eq_comm (a := target) (b := l), eq_comm (a := target) (b := l')]
  simp only [eqCond]
  by_cases ht : l = target ∧ l' = target
  · rw [ite_eq_left ht, one_mul]
    exact sum_congr rfl fun k hk => by
      rw [fixedLabel_branch K target k (h k (mem_filter.mp hk).2), ite_eq_left ht]
  · rw [ite_eq_right ht, zero_mul]
    exact sum_eq_zero fun k hk => by
      rw [fixedLabel_branch K target k (h k (mem_filter.mp hk).2), ite_eq_right ht]

omit [Fintype A] [DecidableEq L] [DecidableEq F] in
/-- Restricting the logical rows does not change total mass when all
other rows vanish. The marginal remains genuinely quantum. -/
theorem restrictLabel_isTP [DecidableEq A] (K : KrausFamily A (L × P)) (target : L)
    (hK : K.IsTP) (h : ∀ k b a, b.1 ≠ target → K.op k b a = 0) :
    (restrictLabel K target).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one] at hK ⊢
  convert hK using 1
  ext a a'
  simp only [KrausFamily.effect, Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq,
    Fintype.sum_prod_type]
  symm
  refine sum_eq_single target (fun l _ hl => ?_) (fun ht => (ht (mem_univ _)).elim)
  apply sum_eq_zero
  intro r _
  rw [h k (l, r) a hl, star_zero, zero_mul]

end FTQCLean.RecordedKraus
