/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ColdPreparation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Thermal preparation at positive protected rate

At symmetric spread a protected dimension `2^k` gives a gap at least
`k / (2 log (3 + 6 n/k))`, for any workspace size. This makes the gap
linear for positive protected rate, including when the confinement
radius is itself linear.
-/

open Matrix Finset Pauli Real

/-- The larger of the one-pair gap and the gap from the protected rate. -/
noncomputable def QCode.rateGap (n k : ℕ) : ℝ :=
  max 1 (k / (2 * log (3 + 6 * n / (k : ℝ))))

/-- **Rate-dependent gap without any workspace penalty.** -/
theorem QCode.VolumeGap.of_rate (ι η : Type*) [Fintype ι] [Fintype η] (s : ℕ)
    {k : ℕ} (hk : 0 < k) :
    VolumeGap ι η F2 s s (2 ^ k) (rateGap (Fintype.card ι) k) := by
  unfold rateGap
  rcases max_choice (1 : ℝ) ((k : ℝ) / (2 * log (3 + 6 * Fintype.card ι / k))) with he | he
  · rw [he]
    have h : hammingBallCard (Fintype.card F2) (activeWidth ι η s) 0 < 2 ^ k := by
      rw [hammingBallCard_zero]
      exact Nat.le_self_pow hk.ne' _
    simpa using (VolumeGap.ball (s := s) (X := F2) h)
  rw [he]
  let n := Fintype.card ι
  let B : ℝ := 3 + 6 * n / k
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb : 0 < B := by unfold B; positivity
  have hμ : 1 ≤ log B := by
    rw [Real.le_log_iff_exp_le hb]
    have h : 0 ≤ 6 * (n : ℝ) / k := by positivity
    unfold B
    linarith only [h, exp_one_lt_d9]
  have hp : 0 < log B := zero_lt_one.trans_le hμ
  refine .weighted (μ := log B) (div_pos hk' (mul_pos (by norm_num) hp)) hμ ?_
  have hs : s * n / (s : ℝ) ≤ n := by
    by_cases h : s = 0
    · simp [h]
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast h)]
  have he : exp (-log B) * (s * n / (s : ℝ)) ≤ k / 6 := by
    rw [Real.exp_neg, Real.exp_log hb, inv_mul_le_iff₀ hb]
    refine hs.trans ?_
    unfold B
    field_simp
    linarith
  have ht : log B * ((k : ℝ) / (2 * log B)) = k / 2 := by field_simp
  rw [show Fintype.card F2 = 2 by simp [F2, ZMod.card]]
  push_cast
  have h₂ : (2 : ℝ) ^ k = exp (k * log 2) := by
    rw [exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul, h₂, Real.exp_le_exp]
  change log B * ((k : ℝ) / (2 * log B)) + exp (-log B) * (s * n / (s : ℝ)) ≤ _
  linarith only [he, ht, mul_lt_mul_of_pos_left log_two_gt_d9 hk', hk']

namespace StabCode

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype η] [DecidableEq η] {G : κ → Pauli ι} {S : StabCode ι}
    {σ : Matrix (ι → F2) (ι → F2) ℂ} {J : κ → ℝ}
    {s w δ r m j : ℕ} {α β C d : ℝ}

/-- **Thermal strong converse at symmetric spread.** At fixed positive
protected rate and fixed sparsity, one can take constant `C` and
`d = 2`. At sublinear radius one can instead raise `d` in proportion
to `n/(r+1)` and keep `C` constant. -/
theorem IsGeneratedBy.traceDistance_cold_rate (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).weight ≤ w) (hδ : ∀ i, #{k | i ∈ (G k).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 < α)
    (hJ : ∀ i, 1 ≤ J i) (hβ : 0 ≤ β)
    (hc : 2 * exp 1 * ↑(max 1 (δ * (w - 1))) * 2 ^ δ ≤ exp (β * (α / 16)))
    (hm : 4 * m ≤ r) (hk : 0 < S.distanceQubits r)
    (hd : 0 < d) (hC : 0 < C)
    (he : d * δ * w * α * (r + 1) ≤
      8 * QCode.rateGap (Fintype.card ι) (S.distanceQubits r) * C ^ 2)
    (hs₀ : 0 < s) (hs : 4 * s ≤ r) (hσ : σ ∈ QCode.spreadStates ι η F2 s s)
    (hj : 16 * j * s * (C + δ) ≤ α * (r + 1)) :
    1 - Fintype.card ι / (2 : ℝ) ^ r - 1 / d ^ j ≤
      traceDistance ((checkHamiltonian G J).gibbsState β) σ := by
  have hv := QCode.VolumeGap.of_rate ι η s hk
  refine hG.traceDistance_cold hw hδ h hα hJ hβ hc (by omega) hs hv hσ hd
    (R := s * C) (by positivity) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (s : ℝ))]
  · linarith only [hj]

end StabCode
