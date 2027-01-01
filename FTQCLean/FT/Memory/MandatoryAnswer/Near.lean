/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Padding
import FTQCLean.FT.Memory.FailurePrice.PairGraph
import FTQCLean.FT.Noise.Risk.PairRisk
import FTQCLean.Stabilizer.CheckCost.Redundancy.SevenHoles
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleExact

/-!
# Exact memory price with seven unused addresses

At `2^r = 3n+8` there are seven spare syndromes, but these do
not improve optimal mandatory-answer risk at *any* physical rate.
The result holds over all stabilizer codes at or below the check
budget, or equivalently over all lengths up to `n` at the target
payload. The same proof covers perfect lengths.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {P : Finset ι → Prop}
  {n r k : ℕ} {p δ ε : ℝ} {block : J → B}

/-- The price of the pair event, allowing arbitrary sacrifices
by the decoder, even on single faults. -/
theorem ObstructionCover.near_lower (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : δ < 1) (hn : 40 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank ≤ 3 * Fintype.card ι + 8)
    (hx : 2 ^ S.rank ≠ 3 * Fintype.card ι + 7) : pairPrice (Fintype.card ι) p ≤ δ := by
  classical
  let D := univ.filter fun i => P {i}
  have hh := h.good_pairs (by
    intro hbad
    have := hc.point he hp hp' hbad
    rw [card_empty, pow_zero] at this
    exact he.not_ge this)
  have ht := hh.seven_trade (filter_subset _ _) hn hr hx
  apply hc.trade (B := D) he hp (by omega) (fun _ hi => (mem_filter.mp hi).2)
  rw [mul_comm _ 2]
  simpa only [D, card_compl, Nat.sub_sub_self (card_le_univ _)] using ht

/-- Even below the proposed rank the exceptional one-site
sacrifice cannot leave exactly zero addresses. -/
private theorem near_power {s : ℕ} (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8)
    (hs : s ≤ r) : 2 ^ s ≤ 3 * n + 8 ∧ 2 ^ s ≠ 3 * n + 7 := by
  rcases hs.eq_or_lt with rfl | ht
  · omega
  have hx := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  rw [pow_succ] at hx
  omega

theorem answerRank_near_iff (hn : 40 ≤ n) (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (he : δ < 1) :
    answerRank n p δ ≤ r ↔ pairPrice n p ≤ δ := by
  constructor
  · intro hh
    obtain ⟨T, ht, P, hc, hw⟩ := answerRank_attained n p hδ
    obtain ⟨ha, hb⟩ := near_power hr (ht.trans_le hh)
    simpa using hc.near_lower hw hp hp' he (by simpa) (by simpa) (by simpa)
  intro hh
  have hf : SingleFits n r := hr.imp_right Or.inl
  exact (answerRank_upper (t := 1) hp hp' (by omega) he
    ((sharp_two_le (by omega) hp hp').trans hh)).trans
      ((leastRank_three_iff (by omega)).mpr hf)

/-- **Exact schedule price over all codes.** Schedules may reuse
the same block and syndrome records may be processed jointly. -/
theorem near_schedule_iff [Nonempty J] (block : J → B) (hn : 40 ≤ n)
    (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h₀ : 0 ≤ ε) :
    (∃ (T : StabCode (Fin n)) (N : Fin T.rank → Pauli (Fin n)),
      T.rank ≤ r ∧ T.IsBasis N ∧ Reliable T N block p ε) ↔
      min 1 (Fintype.card J * pairPrice n p) ≤ ε := by
  rcases lt_or_ge ε 1 with he | he
  · have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    rw [← answerRank_iff block h₀ he, answerRank_near_iff hn hr hp hp' (by positivity)
      ((div_lt_one (by positivity)).mpr (he.trans_le ha)), le_div_iff₀' (by positivity),
      min_le_iff, or_iff_right he.not_ge]
  refine iff_of_true ?_ ((min_le_left _ _).trans he)
  obtain ⟨N, hm⟩ := (⊥ : StabCode (Fin n)).exists_isBasis
  have ht := (⊥ : StabCode (Fin n)).rank_add_numLogical
  have hk : (⊥ : StabCode (Fin n)).numLogical = n := by simp [numLogical]
  rw [hk, Fintype.card_fin] at ht
  refine ⟨⊥, N, by omega, hm, fun _ _ => 0, ?_⟩
  intro w hw _ _
  exact (sum_le_univ_sum_of_nonneg hw.nonneg).trans (hw.sum_eq_one.le.trans he)

/-- **Joint optimization of the length, code and decoder.** Any
smaller register is admissible at the same required payload. -/
theorem within_near_iff [Nonempty J] (hn : 40 ≤ n)
    (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8) (hk : k + r = n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h₀ : 0 ≤ ε) :
    (∃ m ≤ n, Stores m k block p ε) ↔ min 1 (Fintype.card J * pairPrice n p) ≤ ε := by
  rw [stores_cap_iff, ← near_schedule_iff block hn hr hp hp' h₀]
  have ht (T : StabCode (Fin n)) : k ≤ T.numLogical ↔ T.rank ≤ r := by
    have := T.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  simp only [Stores, ht, and_left_comm]

end StabCode.Memory
