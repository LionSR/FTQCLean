/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.AnswerRank
import FTQCLean.FT.Noise.Risk.BallRisk
import FTQCLean.Stabilizer.CheckCost.Priority.JointSupports
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A support-reporting converse for mandatory answers

New reduction. Any reliable stabilizer decoder, even degenerate,
certifies the existence of a fixed-length report code using just
one bit per independent check. This does not claim that measuring
the checks identifies the support. The report encoder has the
support as its input, and uses only the cardinality bound.

In particular the entire ball must fit, apart from at most
`δ/p^t` supports up through weight `t` when `np ≤ 1`.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {M : κ → Pauli ι}
  {n t b : ℕ} {P : Finset ι → Prop} {p δ : ℝ}

/-- A report code over the same law class and failure budget. -/
theorem ObstructionCover.reports (h : ObstructionCover S P) (hc : EventBudget P p δ) :
    ∃ C : SparseReports.Code ι S.rank, C.Reliable p δ := by
  classical
  apply SparseReports.of_event hc
  have ht : S.CorrectsFamily (univ.filter fun U => ¬P U) :=
    fun U hu V hv => h U V (mem_filter.mp hu).2 (mem_filter.mp hv).2
  exact ht.packing

theorem SingleStage.reports (h : SingleStage S M p δ) (hm : S.IsGeneratedBy M) :
    ∃ C : SparseReports.Code ι S.rank, C.Reliable p δ := by
  obtain ⟨P, hp, he⟩ := (singleStage_iff_cover hm).mp h
  exact hp.reports he

theorem answerRank_reports (n : ℕ) (p : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : SparseReports.Code (Fin n) (answerRank n p δ), C.Reliable p δ := by
  obtain ⟨S, hs, P, hh, he⟩ := answerRank_attained n p hδ
  rw [← hs]
  exact hh.reports he

/-- All rates, testing a single layer at its sharp probability. -/
theorem answerRank_layer (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (ht : t ≤ n) :
    (sharp n t p - δ) * n.choose t ≤ sharp n t p * (2 : ℝ) ^ answerRank n p δ := by
  obtain ⟨C, hc⟩ := answerRank_reports n p hδ
  simpa using hc.necessary (t := t) (by simpa) hp hp'

/-- Count *all* supports up through `t`. -/
theorem answerRank_ball (hp : 0 ≤ p) (hn : n * p ≤ 1) (hδ : 0 ≤ δ) (he : δ < 1)
    (t : ℕ) :
    hammingBallCard 2 n t * p ^ t ≤ (2 : ℝ) ^ answerRank n p δ * p ^ t + δ := by
  obtain ⟨C, hc⟩ := answerRank_reports n p hδ
  simpa using hc.ball hp he (by simpa) t

/-- Number of pairs left after spending the entire risk budget
on unhandled pairs at price `p²`. -/
noncomputable def pairDemand (n : ℕ) (p δ : ℝ) :=
  ⌈(n.choose 2 : ℝ) - δ / p ^ 2⌉₊

theorem pairDemand_le_iff (hp : 0 < p) :
    pairDemand n p δ ≤ b ↔ n.choose 2 * p ^ 2 ≤ b * p ^ 2 + δ := by
  rw [pairDemand, Nat.ceil_le, sub_le_comm, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem pairDemand_le (hp : 0 < p) (hδ : 0 ≤ δ) :
    pairDemand n p δ ≤ n.choose 2 :=
  (pairDemand_le_iff hp).mpr (le_add_of_nonneg_right hδ)

/-- Every bit charged exactly in the transition between one and
two faults. The decoder may trade away singles or even the
distance-three guarantee. -/
theorem answerRank_pairs (hp : 0 < p) (hn : n * p ≤ 1) (hδ : 0 ≤ δ) (he : δ < 1)
    (hd : δ ≤ n.choose 2 * p ^ 2) :
    1 + n + pairDemand n p δ ≤ 2 ^ answerRank n p δ := by
  have h := answerRank_ball hp.le hn hδ he 2
  rw [show hammingBallCard 2 n 2 = 1 + n + n.choose 2 by
    simp [hammingBallCard_succ], Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  have hl : 1 + n ≤ 2 ^ answerRank n p δ := by
    have : 1 + (n : ℝ) ≤ 2 ^ answerRank n p δ := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < p ^ 2)
      linarith
    exact_mod_cast this
  rw [add_comm, ← Nat.le_sub_iff_add_le hl, pairDemand_le_iff hp,
    Nat.cast_sub hl, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- Extra slack of one bit when all pairs can be sacrificed but
at least half the singleton mass must be saved. -/
theorem answerRank_demand (hp : 0 < p) (hn : n * p ≤ 1) (hδ : 0 ≤ δ)
    (hd : δ ≤ n * p / 2) :
    1 + n + pairDemand n p δ ≤ 2 ^ (answerRank n p δ + 1) := by
  have he : δ < 1 := by linarith
  rcases le_total δ (n.choose 2 * p ^ 2) with h | h
  · exact (answerRank_pairs hp hn hδ he h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hz : pairDemand n p δ ≤ 0 := (pairDemand_le_iff hp).mpr (by simpa)
  have hh := answerRank_ball hp.le hn hδ he 1
  rw [show hammingBallCard 2 n 1 = 1 + n by simp [hammingBallCard_succ],
    Nat.cast_add, Nat.cast_one, pow_one] at hh
  rw [Nat.eq_zero_of_le_zero hz, add_zero, pow_succ]
  have : 1 + (n : ℝ) ≤ 2 ^ answerRank n p δ * 2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith
  exact_mod_cast this

end StabCode.Memory
