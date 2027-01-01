/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.SilentRisk
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Rank

/-!
# Minimum independent checks at a silent-risk target

For perfect syndrome observations, minimum rank at a prescribed
silent-failure probability reduces to a single scalar budget per
stage. We bracket this optimum by two purely combinatorial pair
problems. The gap in the pair allowance is at most `choose n 3 * p`
before rounding, independent of the number of stages.
-/

open Finset IsLocalStochastic

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {n b r : ℕ} {S : StabCode ι} {M : κ → Pauli ι} {p ε δ : ℝ}
  {block : J → B}

/-- The objective is the number of independent checks. The
argument `δ` is an unconditional silent risk budget per stage. -/
noncomputable def protectedRank (n : ℕ) (p δ : ℝ) :=
  sInf {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧ EventBudget (Forced S 1) p δ}

/-- At nonnegative budgets the optimum is attained. -/
theorem protectedRank_attained (n : ℕ) (p : ℝ) (hδ : 0 ≤ δ) :
    ∃ S : StabCode (Fin n), S.rank = protectedRank n p δ ∧ S.DistGE 3 ∧
      EventBudget (Forced S 1) p δ := by
  obtain ⟨S, _, hd⟩ := leastRank_attained n (n + 3)
  refine Nat.sInf_mem (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧
    EventBudget (Forced S 1) p δ}) ⟨S.rank, S, rfl, distGE_iff_symp.mpr
      (fun v hv hw => distGE_iff_symp.mp hd _ hv (by omega)), ?_⟩
  intro w _
  have h (U : Finset (Fin n)) : ¬Forced S 1 U := by
    intro he
    have := he.size hd
    have hu := card_le_univ U
    rw [Fintype.card_fin] at hu
    omega
  simpa [h] using hδ

theorem protectedRank_le {S : StabCode (Fin n)} (hd : S.DistGE 3)
    (he : EventBudget (Forced S 1) p δ) : protectedRank n p δ ≤ S.rank :=
  Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧
    EventBudget (Forced S 1) p δ}) ⟨S, rfl, hd, he⟩

/-- A converse for a given generating family, possibly redundant. -/
theorem Protected.rank [Nonempty J] {S : StabCode (Fin n)} {M : κ → Pauli (Fin n)}
    (h : Protected S M block 1 p ε) (hm : S.IsGeneratedBy M) (he : ε < 1) :
    protectedRank n p (ε / Fintype.card J) ≤ S.rank := by
  obtain ⟨hd, ht⟩ := (protected_iff hm he).mp h
  exact protectedRank_le hd ht

/-- Operational meaning. The independent checks can themselves
be used as the measured family. -/
theorem protectedRank_iff [Nonempty J] (block : J → B) (he₀ : 0 ≤ ε) (he : ε < 1) :
    protectedRank n p (ε / Fintype.card J) ≤ r ↔
      ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
        S.rank ≤ r ∧ S.IsBasis M ∧ Protected S M block 1 p ε := by
  constructor
  · intro hr
    obtain ⟨S, hs, hd, ht⟩ := protectedRank_attained n p
      (show 0 ≤ ε / Fintype.card J by positivity)
    obtain ⟨M, hm⟩ := S.exists_isBasis
    exact ⟨S, M, hs.trans_le hr, hm, (protected_iff hm.isGeneratedBy he).mpr ⟨hd, ht⟩⟩
  rintro ⟨S, M, hs, hm, hh⟩
  exact (hh.rank hm.isGeneratedBy he).trans hs

/-- Enough risk for the prescribed pair budget plus all triples. -/
theorem protectedRank_upper
    (h : b * p ^ 2 + (n.choose 3 : ℝ) * p ^ 3 ≤ δ) :
    protectedRank n p δ ≤ silentRank n b := by
  obtain ⟨S, hs, hd, hb⟩ := silentRank_attained n b
  refine (protectedRank_le hd ?_).trans_eq hs
  intro w hw
  refine (forced_upper hd p w hw).trans (le_trans ?_ h)
  rw [Fintype.card_fin]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (sq_nonneg p)) _

/-- The pair allowance cannot exceed the risk divided by `p²`,
even with arbitrary joint processing across all stages. -/
theorem protectedRank_lower (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1)
    (hn : ((n - 1 : ℕ) : ℝ) * p ≤ 1) (hb : δ < (b + 1 : ℝ) * p ^ 2) :
    silentRank n b ≤ protectedRank n p δ := by
  obtain ⟨S, hs, hd, ht⟩ := protectedRank_attained n p hδ
  have hc := (eventBudget_iff_small hp he (by simpa only [Fintype.card_fin] using hn :
    ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * p ≤ 1)).mp ht
  refine (silentRank_le hd ?_).trans_eq hs
  by_contra! hh
  apply hb.not_ge
  have h₁ : (b : ℝ) + 1 ≤ #S.silentPairs := by exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg p)).trans (le_trans ?_ hc)
  rw [← cost_layer silentPairs_card]
  exact sum_le_sum_of_subset_of_nonneg (silent_subset_seeds hd) fun _ _ _ => by positivity

/-- If the pair allowance is an integer and the remainder fits
before the next pair, the reduction gives an exact equality. -/
theorem protectedRank_eq (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1)
    (hn : ((n - 1 : ℕ) : ℝ) * p ≤ 1)
    (hl : b * p ^ 2 + (n.choose 3 : ℝ) * p ^ 3 ≤ δ)
    (hu : δ < (b + 1 : ℝ) * p ^ 2) :
    protectedRank n p δ = silentRank n b :=
  le_antisymm (protectedRank_upper hl) (protectedRank_lower hp hδ he hn hu)

end StabCode.Memory
