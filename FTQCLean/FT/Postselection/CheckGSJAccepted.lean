/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckGSJBound

/-!
# The accepted magic amplitude of the GSJ check with coherent faults

`accepted_close`: with `c ∅ = 1`, the accepted output's component along `m̄` is within
`e (606 q) ‖m̄‖²` of `‖m̄‖²`, so it is at least `(1 - e · 606 q) ‖m̄‖²`. Together with
`CheckGSJBound.gsj_bound`, the wrong component relative to the accepted magic component is
`O(q²)` for `606 q` small.
-/

open Matrix Finset CheckCircuit CheckGSJBound

namespace CheckGSJAccepted

theorem tail_one {q : ℝ} (hq0 : 0 ≤ q) (hq : 606 * q ≤ 1) :
    ∑ S : Finset (Fin N), (if 1 ≤ S.card then q ^ S.card else 0) ≤ Real.exp 1 * (606 * q) := by
  have hs := Finset.sum_pow_mul_eq_add_pow (1 / 606 : ℝ) 1 (univ : Finset (Fin N))
  simp only [one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at hs
  have he : (1 / 606 + 1 : ℝ) ^ 606 ≤ Real.exp 1 := by
    calc (1 / 606 + 1 : ℝ) ^ 606 ≤ Real.exp (1 / 606) ^ 606 :=
          pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
  calc _ ≤ ∑ S : Finset (Fin N), (606 * q) * (1 / 606) ^ S.card := sum_le_sum fun S _ => by
        split_ifs with h
        · rw [show q ^ S.card = (606 * q) ^ S.card * (1 / 606) ^ S.card by
            rw [← mul_pow, show 606 * q * (1 / 606) = q by ring]]
          exact mul_le_mul_of_nonneg_right
            ((pow_le_pow_of_le_one (by positivity) hq h).trans_eq (pow_one _))
            (by positivity)
        · positivity
    _ ≤ _ := by rw [← mul_sum, hs, mul_comm]; gcongr

/-- **The accepted magic component** is within `e (606 q) ‖m̄‖²` of `‖m̄‖²`. -/
theorem accepted_close (c : Finset (Fin N) → ℂ) (hc0 : c ∅ = 1) {q : ℝ}
    (hc : ∀ S, ‖c S‖ ≤ q ^ S.card) (hq0 : 0 ≤ q) (hq : 606 * q ≤ 1) :
    ‖star mag ⬝ᵥ ∑ S, c S • out S - star mag ⬝ᵥ mag‖ ≤
      Real.exp 1 * (606 * q) * CheckGSJBound.sq mag := by
  have hm : 0 ≤ CheckGSJBound.sq mag := sum_nonneg fun _ _ => by positivity
  rw [dotProduct_sum, ← add_sum_erase _ _ (mem_univ ∅), hc0, out_empty, one_smul,
    add_sub_cancel_left]
  calc _ ≤ ∑ S ∈ univ.erase ∅, ‖star mag ⬝ᵥ (c S • out S)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ univ.erase ∅, (if 1 ≤ S.card then q ^ S.card else 0) * CheckGSJBound.sq mag :=
        sum_le_sum fun S hS => by
          have h1 : 1 ≤ S.card :=
            card_pos.2 (Finset.ne_empty_iff_nonempty.mp (ne_of_mem_erase hS))
          rw [dotProduct_smul, smul_eq_mul, norm_mul, ite_eq_left_iff.2 fun h => absurd h1 h]
          refine mul_le_mul (hc S) ((norm_dot_le _ _).trans ?_) (norm_nonneg _) (pow_nonneg hq0 _)
          exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sq_out_le S) hm)).trans
            (Real.sqrt_mul_self hm).le
    _ = ∑ S : Finset (Fin N), (if 1 ≤ S.card then q ^ S.card else 0) * CheckGSJBound.sq mag := by
        rw [← add_sum_erase _ _ (mem_univ ∅)]; simp
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (tail_one hq0 hq) hm

end CheckGSJAccepted
