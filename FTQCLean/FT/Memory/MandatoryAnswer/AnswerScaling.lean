/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.AnswerRank
import FTQCLean.FT.Memory.MandatoryAnswer.PowerPacking
import FTQCLean.Quantum.Code.Qudit.TwoErrorScaling

/-!
# Two checks per address bit when an answer is required

A per-stage allowance that can pay for triples, but at most a
small fraction of all pairs, has an exact asymptotic price. The
upper bound uses a distance-five stabilizer. The lower bound
optimizes over all decoders, allowing even some pairs to be lost.
-/

open Filter Real IsLocalStochastic.Count
open scoped Topology

namespace StabCode.Memory

variable {n : ℕ} {p δ : ℝ}

/-- A band covering the minimax cost, even when the budget permits
an arbitrary set of pairs to be lost. -/
theorem answerRank_band (hn : 8192 ≤ n) (hp : 0 < p) (hs : (n : ℝ) * p ≤ 1)
    (he : δ < 1) (hl : n.choose 3 * p ^ 3 ≤ δ) (hu : δ ≤ (n : ℝ) ^ 2 * p ^ 2 / 16) :
    n ^ 2 ≤ 2 ^ answerRank n p δ ∧ answerRank n p δ ≤ leastRank n 5 ∧
    leastRank n 5 ≤ 2 * Nat.clog 2 n + 7 := by
  have hp' : p ≤ 1 := (le_mul_of_one_le_left hp.le
    (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))).trans hs
  have hδ : 0 ≤ δ := le_trans (by positivity) hl
  refine ⟨?_, answerRank_upper hp.le hp' (t := 2) (by omega) he
    ((sharp_le_choose (by omega) hp.le hp').trans hl), leastRank_five_linear hn⟩
  obtain ⟨S, M, hr, hm, hh⟩ := answerRank_single n p hδ
  have hr' : Reliable S M (id : Unit → Unit) p δ := by simpa using hh.repeat (id : Unit → Unit)
  have ht := hr'.two_addresses hm.isGeneratedBy (by rw [Fintype.card_fin]; omega) hp
    (by rwa [Fintype.card_fin]) he hδ (by
      rw [Fintype.card_fin, Fintype.card_unit, Nat.cast_one, one_mul, mul_comm]
      exact hu)
  rwa [Fintype.card_fin, hr] at ht

/-- **Exact leading price of a mandatory answer.** Applies to
varying rates and targets, allowing correlated faults and joint
processing of the entire syndrome record. Use `answerRank_iff`
to translate a schedule of size `m` at total risk `ε` via `δ=ε/m`. -/
theorem answerRank_limit {P D : ℕ → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, 0 < P n ∧ (n : ℝ) * P n ≤ 1 ∧ D n < 1 ∧
      n.choose 3 * P n ^ 3 ≤ D n ∧ D n ≤ (n : ℝ) ^ 2 * P n ^ 2 / 16) :
    Tendsto (fun n : ℕ => (answerRank n (P n) (D n) : ℝ) / logb 2 n) atTop (𝓝 2) := by
  apply QCode.Redundancy.two_limit_of
  filter_upwards [eventually_ge_atTop 8192, h] with n hn h'
  obtain ⟨hp, hs, he, hl, hu⟩ := h'
  obtain ⟨h₁, h₂, h₃⟩ := answerRank_band hn hp hs he hl hu
  exact ⟨h₁, h₂.trans h₃⟩

end StabCode.Memory
