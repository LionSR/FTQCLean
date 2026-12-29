/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotFamily
import FTQCLean.Stabilizer.SingleShotConfinement
import FTQCLean.Stabilizer.Hilbert.ThermalRate

/-!
# Gibbs preparation for the single-shot quantum memory families

This applies to every `SingleShotCSSFamily`, in particular both
the Gallager and the lift families already used for the threshold
theorems. No additional expansion, independence or confinement
assumption is needed. A syndrome test separates shallow preparations
from the entire Gibbs state. The two errors decay exponentially in
the single-shot width and as an inverse power of it, respectively.
-/

open Matrix Pauli StabCode HGPSSF Real

/-- A lower bound on the effective Hamming radius at protected rate
at least `R`. The factor multiplying the gap is independent of length. -/
theorem QCode.le_rateGap_mul {n k : ℕ} {R : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hr : R * n ≤ k) :
    (n : ℝ) ≤ 2 * rateGap n k * (log (3 + 6 / R) / R) := by
  let a := 3 + (6 : ℝ) * n / k
  have ha : 1 < a := by
    have h : 0 ≤ (6 : ℝ) * n / k := by positivity
    unfold a
    linarith
  have hl : log a ≤ log (3 + 6 / R) := by
    apply log_le_log (zero_lt_one.trans ha)
    refine add_le_add le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) hR]
    linarith
  have hp := log_pos ha
  have hg : 0 < rateGap n k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht : (k : ℝ) ≤ rateGap n k * (2 * log a) :=
    (div_le_iff₀ (by positivity)).1 (le_max_right _ _)
  rw [← mul_div_assoc, le_div_iff₀ hR, mul_comm _ R]
  exact hr.trans <| ht.trans <| by
    rw [← mul_assoc, mul_comm (rateGap n k)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)

namespace SingleShotCSSFamily

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
    [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}
    {η : Type*} [Fintype η] [DecidableEq η]

/-- If `thermalScale D R * j * s ≤ W`, the preparation error term
in the strong converse is at most `1 / W^j`. -/
noncomputable def thermalScale (D : ℕ) (R : ℝ) : ℝ :=
  100 * D * (Real.sqrt (log (3 + 6 / R) / R) + 2)

/-- A sufficient fixed inverse temperature in units of the smallest check coupling. -/
noncomputable def coldThreshold (D : ℕ) : ℝ :=
  100 * log (2 * exp 1 * (max 1 (2 * D * (2 * D - 1)) : ℕ) * 2 ^ (2 * D))

theorem thermalScale_ge (hD : 1 ≤ D) (R : ℝ) : 200 ≤ thermalScale D R := by
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  unfold thermalScale
  nlinarith [mul_nonneg (Nat.cast_nonneg D) (Real.sqrt_nonneg (log (3 + 6 / R) / R))]

theorem coldThreshold_nonneg (D : ℕ) : 0 ≤ coldThreshold D := by
  unfold coldThreshold
  have he := one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
  have hf : (1 : ℝ) ≤ (max 1 (2 * D * (2 * D - 1)) : ℕ) := by
    exact_mod_cast le_max_left _ _
  refine mul_nonneg (by norm_num) (log_nonneg ?_)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) he) hf) (one_le_pow₀ (by norm_num))

theorem width_pos (F : SingleShotCSSFamily κ ι D R) (m : ℕ) : 0 < F.width m :=
  lt_of_lt_of_le (by positivity) (F.width_ge m)

theorem sq_width_le_card (F : SingleShotCSSFamily κ ι D R) (m : ℕ) :
    F.width m ^ 2 ≤ Fintype.card (Qb (κ m) (ι m)) :=
  sq_le_card_of_zDistGE (F.zDistGE m) ((F.k_pos m).trans_le (F.k_le_numLogical m))


private theorem width_cost {W n k : ℕ} (hR : 0 < R) (hk : 0 < k) (hr : R * n ≤ k)
    (hW : W ^ 2 ≤ n) (D : ℕ) :
    (W : ℝ) * ↑(2 * D) * ↑(2 * D) * (4 / 25) * W ≤
      8 * QCode.rateGap n k * (D * Real.sqrt (log (3 + 6 / R) / R)) ^ 2 := by
  have hw : (W : ℝ) ^ 2 ≤ n := by exact_mod_cast hW
  have hl : 0 ≤ log (3 + 6 / R) / R := by
    apply div_nonneg _ hR.le
    exact log_nonneg (by linarith [show 0 ≤ (6 : ℝ) / R by positivity])
  rw [mul_pow, Real.sq_sqrt hl]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (hw.trans (QCode.le_rateGap_mul hR hk hr))
    (sq_nonneg (D : ℝ)), sq_nonneg ((W : ℝ) * D)]

/-- **Finite thermal converse for the single-shot families.** If
`j` whole steps of length `thermalScale D R * s` fit inside the
width, the Gibbs state is separated in trace distance from every
mixture of spread-`s` preparations, uniformly in the workspace. -/
theorem traceDistance_gibbs (F : SingleShotCSSFamily κ ι D R) (m : ℕ)
    {J : (κ m × ι m) ⊕ (ι m × κ m) → ℝ} {β : ℝ}
    (hJ : ∀ i, 1 ≤ J i) (hβ : coldThreshold D ≤ β)
    {j s : ℕ} (hj : 0 < j) (hs : 0 < s) (hl : thermalScale D R * j * s ≤ F.width m)
    {σ : Matrix (Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) → F2) ℂ}
    (hσ : σ ∈ QCode.spreadStates (Qb (κ m) (ι m)) η F2 s s) :
    1 - Fintype.card (Qb (κ m) (ι m)) / (2 : ℝ) ^ (F.width m - 1) -
      1 / (F.width m : ℝ) ^ j ≤
      traceDistance ((checkHamiltonian (checks (F.H m)) J).gibbsState β) σ := by
  let S := (CSSCode.hgp (F.H m) (F.H m)).toStabCode
  let r := F.width m - 1
  have hw := F.width_pos m
  have he : r + 1 = F.width m := Nat.sub_add_cancel hw
  have hw' : (r : ℝ) + 1 = F.width m := by exact_mod_cast he
  have hD := F.one_le_deg
  have hr := F.rate_pos
  have hG : S.IsGeneratedBy (checks (F.H m)) :=
    CSSCode.ofCheck_isGeneratedBy _ _ (hgpHX_mul_hgpHZ_transpose _ _)
  have hd : S.DistGE (r+1) := by
    rw [he]
    exact CSSCode.distGE_toStabCode_iff.2
      ⟨(CSSCode.zDistGE_hgp_iff _ _ _).1 (F.zDistGE m), F.zDistGE m⟩
  have hk := (F.k_le_numLogical m).trans_eq (distanceQubits_eq_iff.2 hd).symm
  have hk' := (F.k_pos m).trans_le hk
  have hu := width_cost hr hk' ((F.rate_le m).trans (Nat.cast_le.2 hk)) (F.sq_width_le_card m) D
  have hc : ConfinesComponents (checks (F.H m)) r 0 (4/25) := by
    rw [show (25 : ℝ) = 5 * (5 : ℕ) by norm_num]
    exact confine_of_key (F.key m) (by decide) (show r < F.width m by omega)
  obtain ⟨hwt, hdeg⟩ := checks_sparse (F.card_cn_le m) (F.card_rn_le m)
  rw [max_self] at hdeg
  have hwt' : ∀ i, (checks (F.H m) i).weight ≤ 2 * D := by rwa [two_mul]
  have hμ : 0 < log (3 + 6 / R) := log_pos (by linarith [show 0 < (6 : ℝ) / R by positivity])
  have hs' : 4 * s ≤ r := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have ht := mul_le_mul (thermalScale_ge hD R) hj' zero_le_one
      ((by norm_num : (0 : ℝ) ≤ 200).trans (thermalScale_ge hD R))
    have : 4 * (s : ℝ) < F.width m := by
      linarith only [hl, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg s),
        show (0 : ℝ) < s by positivity]
    have : 4 * s < F.width m := by exact_mod_cast this
    omega
  refine hG.traceDistance_cold_rate hwt' hdeg hc (by norm_num) hJ
    ((coldThreshold_nonneg D).trans hβ) ?_ (by simp) hk' (by positivity)
    (C := D * Real.sqrt (log (3 + 6 / R) / R)) (by positivity) ?_ hs hs' hσ ?_
  · rw [← log_le_iff_le_exp (by positivity)]
    unfold coldThreshold at hβ
    linarith
  · rw [hw']
    exact hu
  · rw [hw']
    push_cast
    unfold thermalScale at hl
    linarith only [hl]

end SingleShotCSSFamily
