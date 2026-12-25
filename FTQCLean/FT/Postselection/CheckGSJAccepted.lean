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

/-- **The accepted magic component, for any expansion**: `M` fault terms, outputs `out S` of
norm at most `‖m̄‖` with `out ∅ = m̄`, and `‖c S‖ ≤ q ^ #S`, `c ∅ = 1`. -/
theorem accepted_close_of {M : ℕ} (hM : 0 < M) (out : Finset (Fin M) → (Fin 7 → F2) → ℂ)
    (h0 : out ∅ = mag) (hle : ∀ S, CheckGSJBound.sq (out S) ≤ CheckGSJBound.sq mag)
    (c : Finset (Fin M) → ℂ) (hc0 : c ∅ = 1) {q : ℝ} (hc : ∀ S, ‖c S‖ ≤ q ^ S.card)
    (hq0 : 0 ≤ q) (hq : M * q ≤ 1) :
    ‖star mag ⬝ᵥ ∑ S, c S • out S - star mag ⬝ᵥ mag‖ ≤
      Real.exp 1 * (M * q) * CheckGSJBound.sq mag := by
  have hm : 0 ≤ CheckGSJBound.sq mag := sum_nonneg fun _ _ => by positivity
  have ht := tail_sum 1 hM hq0 hq
  rw [pow_one] at ht
  rw [dotProduct_sum, ← add_sum_erase _ _ (mem_univ ∅), hc0, h0, one_smul, add_sub_cancel_left]
  calc _ ≤ ∑ S ∈ univ.erase ∅, ‖star mag ⬝ᵥ (c S • out S)‖ := norm_sum_le _ _
    _ ≤ ∑ S ∈ univ.erase ∅, (if 1 ≤ S.card then q ^ S.card else 0) * CheckGSJBound.sq mag :=
        sum_le_sum fun S hS => by
          have h1 : 1 ≤ S.card :=
            card_pos.2 (Finset.ne_empty_iff_nonempty.mp (ne_of_mem_erase hS))
          rw [dotProduct_smul, smul_eq_mul, norm_mul, ite_eq_left_iff.2 fun h => absurd h1 h]
          refine mul_le_mul (hc S) ((norm_dot_le _ _).trans ?_) (norm_nonneg _) (pow_nonneg hq0 _)
          exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hle S) hm)).trans
            (Real.sqrt_mul_self hm).le
    _ = ∑ S : Finset (Fin M), (if 1 ≤ S.card then q ^ S.card else 0) * CheckGSJBound.sq mag := by
        rw [← add_sum_erase _ _ (mem_univ ∅)]; simp
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right ht hm

/-- **The accepted magic component** is within `e (606 q) ‖m̄‖²` of `‖m̄‖²`. -/
theorem accepted_close (c : Finset (Fin N) → ℂ) (hc0 : c ∅ = 1) {q : ℝ}
    (hc : ∀ S, ‖c S‖ ≤ q ^ S.card) (hq0 : 0 ≤ q) (hq : 606 * q ≤ 1) :
    ‖star mag ⬝ᵥ ∑ S, c S • out S - star mag ⬝ᵥ mag‖ ≤
      Real.exp 1 * (606 * q) * CheckGSJBound.sq mag := by
  have h := accepted_close_of (M := N) (by norm_num) out out_empty sq_out_le c hc0 hc hq0
    (by simpa [N] using hq)
  simpa [N] using h

end CheckGSJAccepted
