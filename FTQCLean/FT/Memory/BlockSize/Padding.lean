/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.AnswerRank
import FTQCLean.FT.Noise.Risk.SharpAlternatives
import FTQCLean.Stabilizer.CheckCost.PairLayer.StarLayer

/-!
# Embedding a general reliable memory into a larger one

Adding fixed sites preserves payload and failure budget, even if
the original guarantee was attained by a joint decoder with no
distance requirement. This turns a fixed-length exclusion into a
converse for all shorter memories at the same payload.
-/

open Finset Symp IsLocalStochastic IsLocalStochastic.Count

namespace IsLocalStochastic

theorem EventBudget.slice {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    [DecidableEq τ] {P : Finset ι → Prop} {p δ : ℝ} (h : EventBudget P p δ)
    {f : ι → τ} (hf : Function.Injective f) :
    EventBudget (P ∘ Fintype.preimage f) p δ := by
  classical
  intro w hw
  have ht := h _ (slice_local hw f hf)
  rw [sum_fiberWeight_filter] at ht
  exact ht

end IsLocalStochastic

namespace StabCode.Memory

variable {m n k : ℕ} {S : StabCode (Fin m)} {P : Finset (Fin m) → Prop}
  {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] {block : J → B} {p δ ε : ℝ}

theorem ObstructionCover.pad (h : ObstructionCover S P) (hn : m ≤ n) :
    ∃ (T : StabCode (Fin n)) (f : Fin m ↪ Fin n),
      T.rank ≤ S.rank + (n - m) ∧ ObstructionCover T (P ∘ Fintype.preimage f) := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  let f : Fin m ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  obtain ⟨A, _, ha⟩ := leastRank_attained (n - m) (n - m + 1)
  refine ⟨(S.directSum A).reindex e, f, ?_, ?_⟩
  · rw [rank_reindex, rank, hat_directSum, finrank_sumHat]
    have hh := A.rank_add_numLogical
    rw [Fintype.card_fin] at hh
    exact Nat.add_le_add_left (show A.rank ≤ n - m by omega) _
  intro U V hu hv
  rw [correctsErasure_iff_symp]
  intro v hmem
  obtain ⟨w, rfl⟩ := (Symp.reindex (K := F2) e).surjective v
  have hg : w ∈ Symp.dual (S.directSum A).hat := mem_dual.mpr fun z hz =>
    (form_reindex e z w).symm.trans (mem_dual.mp hmem.1 _ ((mem_hat_reindex e).mpr hz))
  apply (mem_hat_reindex e).mpr
  rw [hat_directSum] at hg ⊢
  refine mem_sumHat.mpr ⟨?_, distGE_iff_symp.mp ha _ (snd_mem_dual hg) ?_⟩
  · apply correctsErasure_iff_symp.mp (h (Fintype.preimage f U) (Fintype.preimage f V) hu hv)
    refine ⟨fst_mem_dual hg, mem_supported_iff.mpr (coe_subset.mpr ?_)⟩
    intro i hi
    have hi' : e (.inl i) ∈ (Symp.reindex e w).support := by simpa [fst] using hi
    have hj := coe_subset.mp (mem_supported_iff.mp hmem.2) hi'
    simp only [mem_union, Fintype.preimage, mem_filter, mem_univ, true_and]
    exact mem_union.mp hj
  simpa using Nat.lt_succ_of_le (weight_le_card (snd w))

theorem answerRank_pad (hn : m ≤ n) (hδ : 0 ≤ δ) :
    answerRank n p δ ≤ answerRank m p δ + (n - m) := by
  obtain ⟨S, hs, P, h, hc⟩ := answerRank_attained m p hδ
  obtain ⟨T, f, ht, hu⟩ := h.pad hn
  rw [← hs]
  exact le_trans (Nat.sInf_le (s := {r | ∃ T : StabCode (Fin n), T.rank = r ∧
    ∃ Q, ObstructionCover T Q ∧ EventBudget Q p δ})
    ⟨T, rfl, _, hu, hc.slice f.injective⟩) ht

/-- Physical padding works without any lower bound on the
requested error budget, or any assumption on single-error success. -/
theorem Stores.pad [Nonempty J] (h : Stores m k block p ε) (hn : m ≤ n) :
    Stores n k block p ε := by
  obtain ⟨S, M, hm, hk, hr⟩ := h
  have hs := S.rank_add_numLogical
  rw [Fintype.card_fin] at hs
  rcases lt_or_ge ε 1 with he | he
  · obtain ⟨P, hP, hc⟩ := (reliable_iff_cover hm.isGeneratedBy he).mp hr
    obtain ⟨T, f, ht, hu⟩ := hP.pad hn
    have ha := T.rank_add_numLogical
    rw [Fintype.card_fin] at ha
    obtain ⟨N, hN⟩ := T.exists_isBasis
    exact ⟨T, N, hN, by omega, (reliable_iff_cover hN.isGeneratedBy he).mpr
      ⟨_, hu, hc.slice f.injective⟩⟩
  have ht : (⊥ : StabCode (Fin n)).numLogical = n := by simp [numLogical]
  obtain ⟨N, hN⟩ := (⊥ : StabCode (Fin n)).exists_isBasis
  refine ⟨⊥, N, hN, by omega, fun _ _ => 0, ?_⟩
  intro w hw _ _
  exact (sum_le_univ_sum_of_nonneg hw.nonneg).trans (hw.sum_eq_one.le.trans he)

theorem stores_cap_iff [Nonempty J] :
    (∃ m ≤ n, Stores m k block p ε) ↔ Stores n k block p ε :=
  ⟨fun ⟨_, hm, h⟩ => h.pad hm, fun h => ⟨n, le_rfl, h⟩⟩

/-- Optimum check count and optimum payload are complements,
including optimization over smaller blocks. -/
theorem stores_answerRank_iff [Nonempty J] (h₀ : 0 ≤ ε) (he : ε < 1) :
    Stores n k block p ε ↔ answerRank n p (ε / Fintype.card J) + k ≤ n := by
  constructor
  · rintro ⟨T, M, hm, hk, hr⟩
    have ht := T.rank_add_numLogical
    rw [Fintype.card_fin] at ht
    have := hr.rank hm.isGeneratedBy he
    omega
  intro h
  obtain ⟨T, M, ht, hm, hr⟩ :=
    (answerRank_iff block h₀ he).mp (show answerRank n p (ε / Fintype.card J) ≤ n - k by omega)
  have ha := T.rank_add_numLogical
  rw [Fintype.card_fin] at ha
  exact ⟨T, M, hm, by omega, hr⟩

end StabCode.Memory
