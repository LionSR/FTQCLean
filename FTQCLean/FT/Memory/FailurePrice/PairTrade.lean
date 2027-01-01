/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.LayerTrade
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairSpace

/-!
# Uniform memory prices from one to two errors

At rate `np ≤ 1` and a target that can pay for all triples,
the relevant count is the number of pair probabilities *missing*
from the budget, rounded up. The minimax redundancy is the binary
logarithm of one plus the block size plus this count, up to an
absolute additive constant. This estimate is uniform in the
deficit, including when it is very small. No distance, purity or
prescribed subset of pairs is assumed for the lower bound.
-/

namespace StabCode.Memory

variable {n b : ℕ} {p δ : ℝ}

/-- Cover at most three pairs per two missing pair probabilities.
The surplus pays for the entire remainder of the failure event. -/
noncomputable def pairReserve (n : ℕ) (p δ : ℝ) :=
  min (n.choose 2) ((3 * pairDemand n p δ + 1) / 2)

theorem pairReserve_le (n : ℕ) (p δ : ℝ) :
    pairReserve n p δ ≤ n.choose 2 ∧ pairReserve n p δ ≤ 2 * pairDemand n p δ := by
  unfold pairReserve
  omega

theorem answerRank_of_pairs (hp : 0 < p) (hn : n * p ≤ 1)
    (hb : b ≤ n.choose 2) (hr : 3 * pairDemand n p δ ≤ 2 * b) :
    answerRank n p δ ≤ layerRank n 1 b := by
  have hd : n.choose 2 * p ^ 2 ≤ pairDemand n p δ * p ^ 2 + δ :=
    (pairDemand_le_iff hp).mp le_rfl
  have hm : ((n - 2 : ℕ) : ℝ) * p ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hp.le).trans hn
  have ha : (3 : ℝ) * pairDemand n p δ ≤ 2 * b := by exact_mod_cast hr
  apply answerRank_of_fraction hb hp.le
  norm_num
  linarith only [hd, mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (b : ℝ) * p ^ 2),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ p ^ 2)]

theorem answerRank_reserve (hp : 0 < p) (hn : n * p ≤ 1) (hl : n.choose 3 * p ^ 3 ≤ δ) :
    answerRank n p δ ≤ layerRank n 1 (pairReserve n p δ) := by
  unfold pairReserve
  rcases le_total (n.choose 2) ((3 * pairDemand n p δ + 1) / 2) with he | he
  · rw [min_eq_left he]
    apply answerRank_of_layer le_rfl hp.le
    simpa only [add_comm δ] using add_le_add (le_refl ((n.choose 2 : ℝ) * p ^ 2)) hl
  rw [min_eq_right he]
  exact answerRank_of_pairs hp hn he (by omega)

theorem answerRank_pair_upper (hn : 8192 ≤ n) (hp : 0 < p) (hs : n * p ≤ 1)
    (hl : n.choose 3 * p ^ 3 ≤ δ) :
    answerRank n p δ ≤ Nat.clog 2 (1 + n + pairDemand n p δ) + 11 + n % 2 := by
  obtain ⟨hb, hr⟩ := pairReserve_le n p δ
  have hu := (answerRank_reserve hp hs hl).trans (layerRank_pairs hn hb).2
  have hh : Nat.clog 2 (1 + n + pairReserve n p δ) ≤
      Nat.clog 2 (1 + n + pairDemand n p δ) + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (1 + n + pairDemand n p δ)
    omega
  omega

/-- The full transition, with an explicit finite error in bits.
`answerRank_iff` applies this to any nonempty joint schedule
with allowance `δ` per stage. -/
theorem answerRank_transition (hn : 8192 ≤ n) (hp : 0 < p) (hs : n * p ≤ 1)
    (hl : n.choose 3 * p ^ 3 ≤ δ) (hu : δ ≤ n * p / 2) :
    Nat.clog 2 (1 + n + pairDemand n p δ) ≤ answerRank n p δ + 1 ∧
      answerRank n p δ ≤ Nat.clog 2 (1 + n + pairDemand n p δ) + 11 + n % 2 := by
  have hδ : 0 ≤ δ := le_trans (by positivity) hl
  exact ⟨(Nat.clog_le_iff_le_pow (by decide)).mpr (answerRank_demand hp hs hδ hu),
    answerRank_pair_upper hn hp hs hl⟩

/-- No one-bit discount on the lower bound inside the pair layer. -/
theorem answerRank_pair_band (hn : 8192 ≤ n) (hp : 0 < p) (hs : n * p ≤ 1)
    (he : δ < 1) (hl : n.choose 3 * p ^ 3 ≤ δ) (hu : δ ≤ n.choose 2 * p ^ 2) :
    Nat.clog 2 (1 + n + pairDemand n p δ) ≤ answerRank n p δ ∧
      answerRank n p δ ≤ Nat.clog 2 (1 + n + pairDemand n p δ) + 11 + n % 2 := by
  have hδ : 0 ≤ δ := le_trans (by positivity) hl
  exact ⟨(Nat.clog_le_iff_le_pow (by decide)).mpr (answerRank_pairs hp hs hδ he hu),
    answerRank_pair_upper hn hp hs hl⟩

end StabCode.Memory
