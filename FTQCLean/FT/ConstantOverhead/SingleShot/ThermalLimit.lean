/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.Thermal
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.PolylogBlocks
import FTQCLean.Quantum.Channel.Control.FeedbackOutput

/-!
# A positive-rate single-shot family requiring square-root spread

Uniformly over the size of the discarded register, the output
mixture and all couplings at least one, trace error bounded away
from one forces spread at least a constant times the square root
of the data size. The existence statement uses the Gallager
construction underlying the single-shot protocol theorems.
-/

open Matrix Pauli HGPSSF Real Filter Topology

namespace SingleShotCSSFamily

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
    [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

private theorem index_le (F : SingleShotCSSFamily κ ι D R) (m : ℕ) : m + 1 ≤ F.width m :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (F.width_ge m)

private theorem eventually_separated (F : SingleShotCSSFamily κ ι D R) {ε : ℝ} (hε : ε < 1) :
    ∀ᶠ m in atTop, ε < 1 - Fintype.card (Qb (κ m) (ι m)) / (2 : ℝ) ^ (F.width m - 1) -
      1 / (F.width m : ℝ) := by
  have hw : Tendsto F.width atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.le_succ m).trans (index_le F m)) tendsto_id
  have hp := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (by norm_num : (1 : ℝ) < 2)).const_mul (2 * (F.sizeConst : ℝ))
  have hf : Tendsto (fun W : ℕ =>
      1 - 2 * F.sizeConst * ((W : ℝ) ^ 2 / 2 ^ W) - 1 / W) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hw.eventually (hf.eventually_const_lt hε)] with m hm
  refine lt_of_lt_of_le hm (sub_le_sub (sub_le_sub le_rfl ?_) le_rfl)
  have hN := (F.card_le m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (index_le F m) 2))
  have hc : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ F.sizeConst * (F.width m : ℝ) ^ 2 := by
    exact_mod_cast hN
  have he : (2 : ℝ) ^ F.width m = 2 ^ (F.width m - 1) * 2 :=
    by rw [← pow_succ, Nat.sub_add_cancel (F.width_pos m)]
  rw [he, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (2 : ℝ) ^ (F.width m - 1) by positivity)]

/-- Below a fixed temperature, eventually every preparation with
trace error at most `ε < 1` needs spread of order at least `√N`.
The block cutoff is uniform over all finite workspaces. -/
def RequiresSqrtSpread (F : SingleShotCSSFamily κ ι D R) : Prop :=
  ∀ ε : ℝ, ε < 1 → ∀ᶠ m in atTop,
  ∀ {η : Type*} [Fintype η] [DecidableEq η] {s : ℕ}
    {J : (κ m × ι m) ⊕ (ι m × κ m) → ℝ} {β : ℝ}
    {σ : Matrix (Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) → F2) ℂ},
    (∀ i, 1 ≤ J i) → coldThreshold D ≤ β → 0 < s →
    σ ∈ QCode.spreadStates (Qb (κ m) (ι m)) η F2 s s →
    traceDistance ((checkHamiltonian (checks (F.H m)) J).gibbsState β) σ ≤ ε →
      (11 + 10 * (D : ℝ)) * Real.sqrt (Fintype.card (Qb (κ m) (ι m))) <
        Real.sqrt F.sizeConst * thermalScale D R * s

/-- **Asymptotic strong converse for every single-shot family.** -/
theorem requiresSqrtSpread (F : SingleShotCSSFamily κ ι D R) : F.RequiresSqrtSpread := by
  intro ε hε
  filter_upwards [eventually_separated F hε] with m hm
  intro η _ _ s J β σ hJ hβ hs hσ ht
  have hu : (F.width m : ℝ) < thermalScale D R * s := by
    by_contra! hl
    have hp := (F.test_gibbs (η := η) m hJ hβ (j := 1) one_pos hs
      (by simpa using hl)).traceDistance hσ
    apply hm.not_ge
    simpa using hp.trans ht
  have hW : (11 + 10 * (D : ℝ)) * (m + 1) ≤ F.width m := by exact_mod_cast F.width_ge m
  have hc : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ F.sizeConst * ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast F.card_le m
  have hN := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hN
  have hC := F.sizeConst_pos
  have hp := mul_lt_mul_of_pos_left (hW.trans_lt hu) (show 0 < Real.sqrt F.sizeConst by positivity)
  linarith only [hp, mul_le_mul_of_nonneg_left hN (show 0 ≤ 11 + 10 * (D : ℝ) by positivity)]

/-- **Feedback versus spread at fixed temperature.** For any fixed
trace error `ε` and positive margin `μ < 1 - ε`, the successful
responses pay on the scale `(W / (Ls) - 1) log W` up to the success
penalty `log (a μ)`, in nats. Here `W` grows as the square root of
the number of data qubits and `L` depends only on degree and rate. -/
theorem feedback_gibbs (F : SingleShotCSSFamily κ ι D R)
    {ε μ : ℝ} (hε : 0 ≤ ε) (hμ : 0 < μ) (he : ε + μ < 1) :
    ∀ᶠ m in atTop,
    ∀ {η Ω : Type*} [Fintype η] [DecidableEq η] [Fintype Ω] {s : ℕ}
      {J : (κ m × ι m) ⊕ (ι m × κ m) → ℝ} {β a : ℝ} {d : Ω → ℕ}
      {σ : Matrix (Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) → F2) ℂ}
      {τ : Ω → Matrix (Qb (κ m) (ι m) → F2) (Qb (κ m) (ι m) → F2) ℂ},
      (∀ i, 1 ≤ J i) → coldThreshold D ≤ β → 0 < s →
      FeedbackOutput σ (QCode.spreadStates (Qb (κ m) (ι m)) η F2 s s) τ d a →
      traceDistance ((checkHamiltonian (checks (F.H m)) J).gibbsState β) σ ≤ ε →
        μ * (log (a * μ) + ((F.width m : ℝ) / (thermalScale D R * s) - 1) * log (F.width m)) ≤
          DiscreteEntropy.H (responseProb τ a) +
            2 * ∑ i, responseProb τ a i * log (d i) := by
  filter_upwards [eventually_separated F he] with m hm
  intro η Ω _ _ _ s J β a d σ τ hJ hβ hs out ht
  have hW : (1 : ℝ) ≤ F.width m := by exact_mod_cast F.width_pos m
  have hw : 0 < (F.width m : ℝ) := zero_lt_one.trans_le hW
  have hL := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 200) (thermalScale_ge F.one_le_deg R)
  let j := ⌊(F.width m : ℝ) / (thermalScale D R * s)⌋₊
  have hj : (F.width m : ℝ) / (thermalScale D R * s) - 1 ≤ j :=
    sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hj (log_nonneg hW)) _) hμ.le) ?_
  have ha := out.success
  by_cases hj' : 0 < j
  · have hl : thermalScale D R * j * s ≤ F.width m := by
      rw [mul_right_comm]
      exact (le_div_iff₀' (by positivity)).mp (Nat.floor_le (by positivity))
    have h := (F.test_gibbs (η := η) m hJ hβ hj' hs hl).feedback_entropy out hμ.le
      (by linarith only [hm, ht, one_div_pos.mpr hw]) (by positivity)
    rwa [one_div, div_inv_eq_mul, log_mul (by positivity) (by positivity), log_pow] at h
  · have h₀ := DiscreteEntropy.H_nonneg out.prob_nonneg out.sum_prob
    have h₁ : 0 ≤ ∑ i, responseProb τ a i * log (d i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (out.prob_nonneg i)
        (log_nonneg (by exact_mod_cast (out.pos i).1))
    rw [Nat.eq_zero_of_not_pos hj', Nat.cast_zero, zero_mul, add_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hμ.le
      (log_nonpos (by positivity) ((mul_le_of_le_one_left hμ.le out.le_one).trans (by linarith))))
      (add_nonneg h₀ (by positivity))

/-- **Existence without assuming an expander.** For any `121 ≤ c < r`
the very same family meets the single-shot memory interface and
requires square-root spread for the full low-temperature Gibbs state. -/
theorem exists_gallager_requiresSqrtSpread {c r : ℕ} (hc : 121 ≤ c) (hr : c < r) :
    ∃ F : SingleShotCSSFamily (fun m => Fin c × Fin (famB r m)) (fun m => Fin (famB r m) × Fin r)
      r (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)), F.RequiresSqrtSpread := by
  obtain ⟨H, hdeg, hk, hd, hu⟩ := SingleShotCSS.exists_gallager_ss hc hr
  exact ⟨SingleShotCSS.gallagerSSFamily hr H hdeg hk (fun m => (hd m).2) hu,
    requiresSqrtSpread _⟩

end SingleShotCSSFamily
