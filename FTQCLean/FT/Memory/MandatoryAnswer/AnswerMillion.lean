/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.SilentMillion
import FTQCLean.FT.Memory.MandatoryAnswer.AnswerScaling

/-!
# The mandatory-answer budget at one million sites

At the same site rate and error target as the 24-check flagged
memory of `MemorySilentMillion`, an unflagged memory needs between
42 and 46 checks. Both comparisons concern one million block-rounds
with ideal syndrome measurement and local-stochastic Pauli faults.
-/

namespace StabCode.Memory.Million

/-- The same block corrects arbitrary pairs at every stage, and
all triples together fit the run budget. -/
theorem answer_achieve {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
    (block : J → B) (hj : Fintype.card J = 1000000) :
    ∃ (S : StabCode (Fin 1000000)) (M : Fin S.rank → Pauli (Fin 1000000)),
      S.rank ≤ 46 ∧ 999954 ≤ S.numLogical ∧ S.IsBasis M ∧ S.DistGE 5 ∧
        Reliable S M block siteRate target := by
  have hr := leastRank_five_circle (m := 23) (n := 1000000) (by decide)
    (by decide) (by decide)
  obtain ⟨S, hs, hd⟩ := leastRank_attained 1000000 5
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have hh := S.rank_add_numLogical
  rw [Fintype.card_fin] at hh
  have hs' : S.rank ≤ 46 := hs.trans_le hr
  refine ⟨S, M, hs', by omega, hm, hd, ?_⟩
  have hp : 0 ≤ siteRate := by norm_num [siteRate]
  have hp' : siteRate ≤ 1 := by norm_num [siteRate]
  refine (reliable_of_distance hm.isGeneratedBy block hp hp' (t := 3)
    (by simp) hd).mono ?_
  rw [hj, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left
    (IsLocalStochastic.Count.sharp_le_choose (by decide) hp hp') (by positivity)).trans ?_
  have hc : (1000000 : ℕ).choose 3 = 166666166667000000 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos 3)
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    decide +kernel
  rw [hc]
  norm_num [siteRate, target]

/-- Exact flagged cost alongside the mandatory-answer interval. -/
theorem comparison :
    protectedRank 1000000 siteRate (target / 1000000) = 24 ∧
    42 ≤ answerRank 1000000 siteRate (target / 1000000) ∧
    answerRank 1000000 siteRate (target / 1000000) ≤ 46 := by
  refine ⟨exact_rank, ?_⟩
  have he₀ : 0 ≤ target := by norm_num [target]
  have he : target < 1 := by norm_num [target]
  let block := id (α := Fin 1000000)
  have hj : Fintype.card (Fin 1000000) = 1000000 := Fintype.card_fin _
  have hh := answerRank_iff (p := siteRate) (n := 1000000)
    (r := answerRank 1000000 siteRate (target / 1000000)) block he₀ he
  rw [hj, Nat.cast_ofNat] at hh
  obtain ⟨S, M, hs, hm, hr⟩ := hh.mp le_rfl
  refine ⟨(always_answer hj hm.isGeneratedBy hr).trans hs, ?_⟩
  obtain ⟨T, N, ht, _, hN, _, ht'⟩ := answer_achieve block hj
  have := ht'.rank hN.isGeneratedBy he
  rw [hj, Nat.cast_ofNat] at this
  exact this.trans ht

end StabCode.Memory.Million
