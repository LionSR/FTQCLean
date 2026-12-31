/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageEntropyPrice

/-!
# An unconditional fixed-noise logarithmic bound for the static frame problem

See `docs/new-results/bgh-log-clifford.tex`, Problem `prob:static`
and Theorem `thm:cond`. This is a fixed-noise variant of the problem.
We lose a factor `log(1/(2p))` when `p` tends to zero. Blocks may
contain dependent columns, and only membership of the shift in
their spans is required. The entropy is that of the final sign law.
-/

open Real Finset

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V] [Module F2 V]
  {P : V → ℝ} {p q x η m : ℝ} {t : V} {T n : ℕ}

private theorem price_at_rank (hq : 0 < q) (hq' : q < 1) (hx : 0 < x) (r : ℕ) :
    let c := q * log 2 / (-log q)
    c * (1 + log x) ≤ q * r * log 2 + q ^ r * (c * x) := by
  let c := q * log 2 / (-log q)
  have hl := neg_pos.mpr (log_neg hq hq')
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * (-log q) = q * log 2 := div_mul_cancel₀ _ hl.ne'
  have hu := log_le_sub_one_of_pos (show 0 < q ^ r * x by positivity)
  rw [log_mul (by positivity) hx.ne', log_pow] at hu
  change c * _ ≤ _ + _ * (c * x)
  linarith only [mul_le_mul_of_nonneg_left hu hc, congrArg (fun y : ℝ => r * y) he]

/-- **Static frame bound.** A shift distinguishable with total
variation at least `η` after `m` blocks containing it forces
`H ≥ 2p log(2) m η log(mη/(1-η)) / log(1/(2p))`. No single-step
entropy-damage conjecture is assumed. -/
theorem entropy_of_visibility (hp : 0 < p) (hp' : 2 * p < 1)
    (M : Fin T → Fin n → V) (D : Finset (Fin T))
    (hD : ∀ i ∈ D, ∃ a : Fin n → F2, ∑ j, a j • M i j = t)
    (hm₀ : 0 ≤ m) (hm : m ≤ D.card) (hP : FrameLaw P) (hη : 0 < η) (hη' : η < 1)
    (ht : η ≤ tv t (runSteps p T M P)) :
    2 * p * log 2 * (m * η) * log (m * η / (1 - η)) ≤
      -log (2 * p) * DiscreteEntropy.H (runSteps p T M P) := by
  let x := m * η / (1 - η)
  let c := 2 * p * log 2 / (-log (2 * p))
  have hl := neg_pos.mpr (log_neg (by positivity) hp')
  have h2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hc : 0 < c := by unfold c; positivity
  rcases le_or_gt x 1 with hx | hx
  · have h := entropy_price hp.le hp'.le M D hD hP (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
      (fun _ => by positivity)
    simp only [mul_zero, add_zero, zero_mul] at h
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (log_nonpos (div_nonneg (by positivity) (sub_nonneg.mpr hη'.le)) hx)).trans
      (mul_nonneg hl.le h)
  have hx' := zero_lt_one.trans hx
  have hp₀ : 0 ≤ c * (1 + log x) := mul_nonneg hc.le (add_nonneg zero_le_one
    (log_nonneg hx.le))
  have hL : 0 ≤ c * x := by positivity
  have h := entropy_price hp.le hp'.le M D hD hP hL hp₀
    (price_at_rank (by positivity) hp' hx')
  have hm' := (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hm hp₀) le_rfl)
    ht hη.le (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hp₀) hL)).trans h
  have he : x * (1 - η) = m * η := div_mul_cancel₀ _ (sub_pos.mpr hη').ne'
  have hr : c * (m * η) * log x ≤ DiscreteEntropy.H (runSteps p T M P) := by
    linarith only [hm', congrArg (fun y : ℝ => c * y) he]
  rw [show c * (m * η) * log x =
    (2 * p * log 2 * (m * η) * log x) / (-log (2 * p)) by unfold c; ring] at hr
  exact (div_le_iff₀' hl).mp hr

end DephasingStorageClifford
