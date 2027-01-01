/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.FaultHistories
import FTQCLean.Quantum.Code.Rains.Final

/-!
# The cost of waiting between faults

Without intermediate controls the span of the histories is the full
space of errors of weight at most the sum of the budgets. Freezing the
input gauge then gives an ordinary code. Rains' Theorem 15 bounds
the total budget by ⌊(n+1)/6⌋. With unitary control the same restriction
applies to each individual budget.
-/

open Matrix OperatorQEC
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  {g t b : ℕ} {ts : List ℕ}

/-- Passive storage has exactly the same criterion for successful
decoding as `Reliable`, with all controls set to the identity. -/
def Passive (A ι : Type) [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]
    (g : ℕ) (ts : List ℕ) : Prop :=
  0 < g ∧ ∃ W : Matrix (Word ι) (A × Fin g) ℂ, DecodesHistories W (wait ι ts)

/-- All weights up to the total budget occur when there are no controls. -/
theorem span_wait (ι : Type) [Fintype ι] [DecidableEq ι] (ts : List ℕ) :
    Submodule.span ℂ (histories (wait ι ts)) = siteErrors (fun _ : ι ↦ F2) ts.sum := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ ↦ waiting)) ?_
  induction ts with
  | nil =>
    refine iSup_le fun S E hE ↦ ?_
    have he : E.IsSupportedOn S.val := hE
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero S.property)] at he
    obtain ⟨c, rfl⟩ := he.exists_eq_smul_one_of_empty
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  | cons t ts ih =>
    rw [List.sum_cons, Nat.add_comm]
    refine (siteErrors_add_le_span_mul _ _).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨F, hF, E, hE, rfl⟩
    have hh := ih (conjTranspose_mem_siteErrors hF)
    generalize Fᴴ = B at hh ⊢
    induction hh using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span ⟨E, hE, B, hB, by rw [Matrix.one_mul]⟩
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hl hr => rw [Matrix.add_mul]; exact Submodule.add_mem _ hl hr
    | smul a _ _ hl => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hl

/-- A single test channel suffices for passive storage. -/
theorem passive_iff [Nonempty A] :
    Passive A ι g ts ↔ 0 < g ∧ ∃ W : Matrix (Word ι) (A × Fin g) ℂ,
      Wᴴ * W = 1 ∧ Correctable (test ι ts.sum) W := by
  constructor
  · rintro ⟨hg, W, D, hw, hd, he⟩
    refine ⟨hg, W, hw, D, hd, he _ (tp ι ts.sum) ?_⟩
    rw [span_wait]
    exact test_mem _ _
  rintro ⟨hg, W, hw, hc⟩
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  obtain ⟨D, hd⟩ := ((correctable_iff_oqec hw (tp ι ts.sum)).mp hc).isSubsystemQECC hw
  refine ⟨hg, W, D, hw, hd.1, fun _ hn hm ↦ hd.map_map_eq_traceGauge hw hn ?_⟩
  rw [span_test]
  simpa only [span_wait] using hm

variable [Nontrivial A]

/-- Freeze one gauge vector and apply Rains' Theorem 15
(arXiv:quant-ph/9611001) to the resulting subspace code. -/
theorem burst_bound (hg : 0 < g) {W : Matrix (Word ι) (A × Fin g) ℂ}
    (hw : Wᴴ * W = 1) (hc : Correctable (test ι t) W) :
    6 * t ≤ Fintype.card ι + 1 := by
  rcases t.eq_zero_or_pos with rfl | ht
  · simp
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  let e : Unit ↪ Fin g := ⟨fun _ ↦ ⟨0, hg⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let U := W * ((1 : Matrix A A ℂ) ⊗ₖ basisInclusion e)
  have hu : Uᴴ * U = 1 := IsIsometry.mul _ _ hw
    (IsIsometry.kronecker _ _ (by simp [IsIsometry]) (basisInclusion_isIsometry e))
  have ho : OQECCondition U (Set.range (test ι t).op) :=
    ((correctable_iff_oqec hw (tp ι t)).mp hc).restrict _
  have he := (QCode.corrects_range_iff hu).mpr (oqecCondition_unit_iff.mp ho)
  let Q : QCode (ι → F2) := LinearMap.range U.mulVecLin
  have hd : Q.DistGE (2 * t + 1) :=
    QCode.distGE_iff_corrects_siteErrors.mpr (he.of_subset_span (by rw [span_test]))
  have hk : 2 ≤ Module.finrank ℂ Q := by
    unfold Q
    rw [finrank_range_mulVecLin, IsIsometry.rank_eq_card U hu, Fintype.card_prod,
      Fintype.card_unit, Nat.mul_one]
    exact Fintype.one_lt_card
  have hh := Q.six_mul_sub_one_le_card_of_distGE t ht hk hd
  omega

/-- An unrestricted final decoder alone has to pay six sites per
unknown single-site error, up to the endpoint correction. -/
theorem Passive.six_mul_le (h : Passive A ι g ts) :
    6 * ts.sum ≤ Fintype.card ι + 1 := by
  obtain ⟨hg, W, hw, hc⟩ := passive_iff.mp h
  exact burst_bound hg hw hc

private theorem each_bound (h : Stores A g (ts.map (round ι)) b) (ht : t ∈ ts) :
    6 * t ≤ Fintype.card ι + 1 := by
  induction ts generalizing g with
  | nil => simp at ht
  | cons u ts ih =>
    obtain ⟨_, hs, hr⟩ := stores_cons.mp h
    rcases List.mem_cons.mp ht with rfl | hm
    · obtain ⟨hg, _, _, W, hw, hc, _⟩ := hs
      exact burst_bound hg hw hc
    exact ih hr hm

/-- With intervening unitaries, the same obstruction remains in force
within each burst. -/
theorem Reliable.burst (h : Reliable A ι g ts) (ht : t ∈ ts) :
    6 * t ≤ Fintype.card ι + 1 :=
  each_bound (protects_iff.mp h.protects) ht

end Reliability.ExactMemory.LocalFaults
