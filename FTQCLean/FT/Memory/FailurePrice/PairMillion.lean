/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.PairScaling
import FTQCLean.FT.Memory.CheckBudget.CliqueTrade
import FTQCLean.FT.Memory.CheckBudget.Labeled
import FTQCLean.Stabilizer.CheckCost.Priority.Million

/-!
# The partial-pair transition on one million sites

All examples hold throughout `0 < p ≤ 10⁻⁸`. Deduct `b p²` from
the cost of losing every pair. The upper bounds use one protected
region, while the lower bounds cover all mandatory-answer
decoders, including ones that intentionally fail on some single
faults. The uniform rate range allows nearly five thousand
such singletons at its upper endpoint.
-/

open StabCode.MillionPriority

namespace StabCode.Memory.MillionPairs

variable {a b c lo hi split k : ℕ} {p : ℝ}

/-- An interval of optimal ranks, uniformly over the stated rates. -/
def Band (b lo hi : ℕ) : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 / 100000000 →
    lo ≤ answerRank 1000000 p (pairTarget 1000000 p b) ∧
    answerRank 1000000 p (pairTarget 1000000 p b) ≤ hi

theorem pairs : (1000000 : ℕ).choose 2 = 499999500000 := by
  rw [Nat.choose_two_right]

private theorem rates (hp : 0 < p) (hs : p ≤ 1 / 100000000) (hb : b ≤ 499999500000) :
    let δ := pairTarget 1000000 p b
    0 ≤ δ ∧ δ < 1 ∧ 1000000 * p ≤ 1 ∧ δ < 5000 * p ∧
    δ + b * p ^ 2 < ((1000000 : ℕ).choose 2 + 1) * p ^ 2 := by
  have hw : (b : ℝ) ≤ 499999500000 := by exact_mod_cast hb
  have hh : pairTarget 1000000 p b < 5000 * p := by
    rw [pairTarget, pairs, Nat.cast_ofNat, sq, ← mul_assoc]
    apply (mul_lt_mul_of_pos_right _ hp)
    linarith [show 0 ≤ (b : ℝ) * p by positivity]
  refine ⟨?_, by linarith, by linarith, hh, ?_⟩
  · rw [pairTarget, pairs, Nat.cast_ofNat]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [pairTarget]
  linarith [sq_pos_of_pos hp]

/-- Arithmetic interface. Large demands pay all labels. In the
sparser cases `k` is a cutoff on the rank of short checks. -/
theorem certify (h : Profile a c lo hi split) (hb : b ≤ 499999500000)
    (hc : c ≤ 499999500000)
    (ht : a * (a - 1) * (a - 2) + 600000000 * b ≤ 600000000 * c)
    (hl : 0 < lo) (hv :
      (28000000 ≤ b ∧ 2 ^ (lo - 1) < 3000001 + 9 * b) ∨
      (4999 + 4 * (k + 1) + 10 ≤ 1000000 ∧
        2 ^ (lo - 1) + k * 5999996 < 3000001 + 9 * b ∧
        2 ^ (lo - 1) < 2 ^ (k + 1) * (1 + 3 * (995001 - 4 * (k + 1))))) :
    Band b lo hi := by
  intro p hp hs
  obtain ⟨h₀, he, hn, ha, hu⟩ := rates hp hs hb
  have hb' : b ≤ (1000000 : ℕ).choose 2 := by rwa [pairs]
  have hn' : ((1000000 : ℕ) : ℝ) * p ≤ 1 := by simpa
  constructor
  · by_contra! hh
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show answerRank 1000000 p (pairTarget 1000000 p b) ≤ lo - 1 by omega)
    rcases hv with ⟨hd, hw⟩ | ⟨hd, hw, hq⟩
    · have := answerRank_dense hp.le h₀ he hn' hb' hd hu (by decide)
      omega
    have hy := answerRank_pivot (a := 4999) (k := k) hp.le h₀ he hn' hb' hu
      (by norm_num; exact ha) hd
    rcases hy with hy | hy
    · change _ ≤ _ + k * 5999996 at hy
      omega
    rw [show 1000000 - 4999 = 995001 by rfl] at hy
    omega
  have h₃ : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
    rw [show 6 = Nat.factorial 3 by rfl, ← Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero]
    ring
  have hx : (a.choose 3 : ℝ) + 100000000 * b ≤ 100000000 * c := by
    exact_mod_cast (show a.choose 3 + 100000000 * b ≤ 100000000 * c by omega)
  apply le_trans _ h.2.2.2.1
  apply answerRank_of_cap (m := a) (by rwa [pairs]) hp.le h.1.ge
  rw [pairTarget, show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl]
  have hw := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (a.choose 3))
  have hj : a.choose 3 * p + b ≤ (c : ℝ) := by linarith only [hw, hx]
  linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg p)]

theorem ninety : Band 4004 22 22 := by
  apply certify (k := 0) MillionPriority.ninety <;> decide +kernel

theorem small : Band 157640 23 24 := by
  apply certify (k := 0) MillionPriority.small <;> decide +kernel

theorem medium : Band 3280613 25 28 := by
  apply certify (k := 2) MillionPriority.medium <;> decide +kernel

theorem large : Band 57216212 29 32 := by
  apply certify (k := 0) MillionPriority.large <;> decide +kernel

theorem larger : Band 941708847 33 36 := by
  apply certify (k := 0) MillionPriority.larger <;> decide +kernel

theorem largest : Band 15199100717 37 40 := by
  apply certify (k := 0) MillionPriority.largest <;> decide +kernel

end StabCode.Memory.MillionPairs
