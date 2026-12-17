/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Softmax

/-!
# Soft-target cross-entropy and label smoothing

For a target distribution `q` over `K` classes and logits `z`, the cross-entropy is
`CE(q, z) = -∑ᵢ qᵢ log softmax(z)ᵢ = lse(z) - ⟨q, z⟩`.

* `LabelSmoothing.softCE_eq` (**decomposition**): `CE(q, z) = H(q) + KL(q ‖ softmax z)`.
* `LabelSmoothing.softCE_ge`: `CE(q, z) ≥ H(q)`, with equality at the logits `z = log q` when
  `q > 0` (`LabelSmoothing.softCE_log`).
* `LabelSmoothing.ce_pos`, `LabelSmoothing.ce_scale` (**hard labels have no minimizer**): with
  a one-hot target the loss is always positive, while `CE(e_y, t e_y) = log(1 + (K - 1) e^{-t})`
  tends to `0`: the logits are pushed to infinity.
* `LabelSmoothing.smooth`, `LabelSmoothing.logit_gap` (**label smoothing**): the smoothed target
  `(1 - α) e_y + α / K` is attained at finite logits whose gap between the true class and any
  other class is exactly `log(1 + K (1 - α) / α)`.

## References

* C. Szegedy, V. Vanhoucke, S. Ioffe, J. Shlens, Z. Wojna, *Rethinking the Inception
  architecture for computer vision*, CVPR (2016), §7.
* R. Müller, S. Kornblith, G. Hinton, *When does label smoothing help?*, NeurIPS 32 (2019).
-/

open Finset Real Softmax DiscreteEntropy

namespace LabelSmoothing

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The cross-entropy of logits `z` against a soft target `q`. -/
noncomputable def softCE (q z : X → ℝ) : ℝ := lse z - ∑ i, q i * z i

/-- **Cross-entropy = entropy + KL divergence.** -/
theorem softCE_eq (q z : X → ℝ) (hq1 : ∑ i, q i = 1) :
    softCE q z = H q + ∑ i, q i * log (q i / softmax z i) := by
  rw [H, ← sum_add_distrib]
  have : ∀ i, negMulLog (q i) + q i * log (q i / softmax z i) = q i * (lse z - z i) := by
    intro i
    rcases eq_or_ne (q i) 0 with h | h
    · simp [h]
    rw [negMulLog, log_div h (softmax_pos z i).ne', log_softmax]
    ring
  simp only [this, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul, softCE]

/-- **The entropy lower bound.** -/
theorem softCE_ge {q : X → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (z : X → ℝ) :
    H q ≤ softCE q z := by
  have := lse_variational z hq0 hq1
  rw [softCE]
  linarith

omit [Nonempty X] in
theorem softmax_log {q : X → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    softmax (fun i => log (q i)) = q := by
  funext i
  simp only [softmax_apply, exp_log (hq0 _), hq1, div_one]

/-- **The bound is attained at `z = log q`.** -/
theorem softCE_log {q : X → ℝ} (hq0 : ∀ i, 0 < q i) (hq1 : ∑ i, q i = 1) :
    softCE q (fun i => log (q i)) = H q := by
  rw [softCE_eq _ _ hq1, softmax_log hq0 hq1]
  simp [div_self (hq0 _).ne']

/-- **With a one-hot target the loss is never zero** (when there are at least two classes). -/
theorem ce_pos (z : X → ℝ) {y y' : X} (hy : y' ≠ y) : 0 < ce z y := by
  classical
  rw [ce_eq]
  have h1 := softmax_le_one z y
  have : softmax z y < 1 := by
    have hs := sum_softmax z
    rw [← add_sum_erase _ _ (mem_univ y)] at hs
    have : 0 < ∑ i ∈ univ.erase y, softmax z i :=
      sum_pos (fun i _ => softmax_pos z i) ⟨y', mem_erase.2 ⟨hy, mem_univ _⟩⟩
    linarith
  have := log_neg (softmax_pos z y) this
  linarith

/-- **The loss along the ray `t e_y`** is `log(1 + (K - 1) e^{-t})`, which tends to `0`. -/
theorem ce_scale [DecidableEq X] (y : X) (t : ℝ) :
    ce (fun i => if i = y then t else 0) y = log (1 + (Fintype.card X - 1) * exp (-t)) := by
  rw [ce, lse, ← sum_erase_add _ _ (mem_univ y)]
  simp only [ite_true]
  have hrest : ∑ i ∈ univ.erase y, exp (if i = y then t else 0) = Fintype.card X - 1 := by
    rw [sum_congr rfl fun i hi => show exp (if i = y then t else 0) = 1 by
      simp [ne_of_mem_erase hi], sum_const,
      card_erase_of_mem (mem_univ y), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos]
    simp
  rw [hrest]
  have : (Fintype.card X : ℝ) - 1 + exp t = exp t * (1 + (Fintype.card X - 1) * exp (-t)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (exp t), mul_assoc, ← exp_add, add_neg_cancel,
      exp_zero, mul_one, add_comm]
  have hK1 : (0 : ℝ) ≤ Fintype.card X - 1 := by
    have : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
    linarith
  rw [this, log_mul (exp_pos t).ne'
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hK1 (exp_pos _).le)).ne', log_exp]
  ring

/-- The label-smoothed target `(1 - α) e_y + α / K`. -/
noncomputable def smooth [DecidableEq X] (α : ℝ) (y i : X) : ℝ :=
  (if i = y then 1 - α else 0) + α / Fintype.card X

theorem smooth_pos [DecidableEq X] {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (y i : X) :
    0 < smooth α y i := by
  have : 0 < α / Fintype.card X := div_pos h0 (Nat.cast_pos.2 Fintype.card_pos)
  unfold smooth
  split_ifs <;> linarith

theorem sum_smooth [DecidableEq X] (α : ℝ) (y : X) : ∑ i, smooth α y i = 1 := by
  have hK : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [smooth, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- **Label smoothing keeps the optimal logits finite**: at the optimum `z = log q_α`, the gap
between the true class and any other class is `log(1 + K (1 - α) / α)`. -/
theorem logit_gap [DecidableEq X] {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (y i : X) (hi : i ≠ y) :
    log (smooth α y y) - log (smooth α y i) = log (1 + Fintype.card X * (1 - α) / α) := by
  have hK : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hpos : 0 < α / Fintype.card X := div_pos h0 hK
  have hy : 0 < 1 - α + α / Fintype.card X := by linarith
  simp only [smooth, ite_true, hi, ite_false, zero_add]
  rw [← log_div hy.ne' hpos.ne']
  congr 1
  field_simp
  ring

end LabelSmoothing
