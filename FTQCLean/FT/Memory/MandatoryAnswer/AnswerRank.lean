/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.Supports
import FTQCLean.FT.Memory.BlockSize.Provision
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum

/-!
# Minimum checks when the decoder must always answer

Optimize over binary stabilizers and over all support covers,
using the decoder-free criterion of `MemorySupports`. The result
applies to any nonempty schedule and joint decoding under the
local-stochastic model. No distance requirement is imposed.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace StabCode.Memory

variable {J B κ : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] [Nonempty J]
  {n r t : ℕ} {p δ ε : ℝ} {S : StabCode (Fin n)} {M : κ → Pauli (Fin n)}
  {block : J → B}

/-- Minimum number of independent checks at per-stage risk `δ`.
Always returning a decoded answer is mandatory. -/
noncomputable def answerRank (n : ℕ) (p δ : ℝ) :=
  sInf {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ}

theorem answerRank_attained (n : ℕ) (p : ℝ) (hδ : 0 ≤ δ) :
    ∃ S : StabCode (Fin n), S.rank = answerRank n p δ ∧
      ∃ P, ObstructionCover S P ∧ EventBudget P p δ := by
  obtain ⟨S, _, hd⟩ := leastRank_attained n (n + 1)
  refine Nat.sInf_mem (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ})
    ⟨S.rank, S, rfl, fun _ => False, ?_, ?_⟩
  · intro U V _ _
    apply correctsErasure_of_card_lt hd
    exact lt_of_le_of_lt (card_le_univ _) (by simp)
  intro w _
  simpa using hδ

theorem answerRank_le (hm : S.IsGeneratedBy M) (h : SingleStage S M p δ) :
    answerRank n p δ ≤ S.rank :=
  Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ}) ⟨S, rfl, (singleStage_iff_cover hm).mp h⟩

/-- A converse covering redundant generators and joint schedules. -/
theorem Reliable.rank (h : Reliable S M block p ε) (hm : S.IsGeneratedBy M) (he : ε < 1) :
    answerRank n p (ε / Fintype.card J) ≤ S.rank :=
  answerRank_le hm (h.singleStage he)

/-- The optimum is attained by a basis for every schedule, including
schedules reusing the same block. -/
theorem answerRank_iff (block : J → B) (he₀ : 0 ≤ ε) (he : ε < 1) :
    answerRank n p (ε / Fintype.card J) ≤ r ↔
      ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
        S.rank ≤ r ∧ S.IsBasis M ∧ Reliable S M block p ε := by
  constructor
  · intro hr
    obtain ⟨S, hs, h⟩ := answerRank_attained n p
      (show 0 ≤ ε / Fintype.card J by positivity)
    obtain ⟨M, hm⟩ := S.exists_isBasis
    exact ⟨S, M, hs.trans_le hr, hm, (reliable_iff_cover hm.isGeneratedBy he).mpr h⟩
  rintro ⟨S, M, hs, hm, hr⟩
  exact (hr.rank hm.isGeneratedBy he).trans hs

theorem answerRank_single (n : ℕ) (p : ℝ) (hδ : 0 ≤ δ) :
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
      S.rank = answerRank n p δ ∧ S.IsBasis M ∧ SingleStage S M p δ := by
  obtain ⟨S, hs, hh⟩ := answerRank_attained n p hδ
  obtain ⟨M, hm⟩ := S.exists_isBasis
  exact ⟨S, M, hs, hm, (singleStage_iff_cover hm.isGeneratedBy).mpr hh⟩

/-- Achievability from the sharp local-stochastic tail. -/
theorem answerRank_upper (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : t < n) (he : δ < 1)
    (hu : sharp n (t + 1) p ≤ δ) : answerRank n p δ ≤ leastRank n (2 * t + 1) := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n (2 * t + 1)
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have h : Reliable S M (id : Unit → Unit) p δ := by
    refine (reliable_of_distance hm.isGeneratedBy id hp hp' (t := t + 1)
      (by simpa) (by rwa [show 2 * (t + 1) - 1 = 2 * t + 1 by omega])).mono ?_
    simpa using hu
  rw [← hs]
  simpa using h.rank hm.isGeneratedBy he

/-- Below the mass of any single pattern, the distance price
is necessary. -/
theorem answerRank_lower (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (hl : δ < p ^ t) :
    leastRank n (2 * t + 1) ≤ answerRank n p δ := by
  obtain ⟨S, M, hs, hm, hh⟩ := answerRank_single n p hδ
  exact (leastRank_le (hh.distance hm.isGeneratedBy hp hp' hl)).trans_eq hs

/-- Exact identification in the interval where the tail after
radius `t` fits but no single support of size `t` can be lost. -/
theorem answerRank_eq (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (ht : t < n)
    (hl : δ < p ^ t) (hu : sharp n (t + 1) p ≤ δ) :
    answerRank n p δ = leastRank n (2 * t + 1) :=
  le_antisymm (answerRank_upper hp hp' ht (hl.trans_le (pow_le_one₀ hp hp')) hu)
    (answerRank_lower hp hp' hδ hl)

end StabCode.Memory
