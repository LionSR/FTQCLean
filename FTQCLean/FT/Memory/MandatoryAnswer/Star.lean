/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.StarLower
import FTQCLean.FT.Memory.MandatoryAnswer.Perfect

/-!
# Exact minimax memory risk one site above a perfect length

For `3m+1 = 4^r`, `r ≥ 5`, optimize over *all* binary stabilizers
on `m+1` sites with at most `2r+1` independent checks. The exact
one-stage price before clipping is `min(choose m 2 · p², m p / 2)`.
The upper bound adds one fixed site to the perfect code. There
is no extra logical qubit. The converse does not assume a fixed
site, a distance, a specific decoder, or even a single-stage
schedule.
-/

open Finset IsLocalStochastic IsLocalStochastic.Count

namespace IsLocalStochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} {t : ℕ}

/-- The optimized count tail on all sites except one. -/
theorem EventBudget.erase_tail (i : ι) (ht : t ≤ Fintype.card ι - 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    EventBudget (fun U : Finset ι => t ≤ #(U.erase i)) p (sharp (Fintype.card ι - 1) t p) := by
  intro w hw
  let R := (univ : Finset ι).erase i
  have hs (U : Finset ι) : U ∩ R = U.erase i := by ext; simp [R, and_comm]
  have hr : #R = Fintype.card ι - 1 := by
    unfold R
    rw [card_erase_of_mem (mem_univ _), card_univ]
  let j := order (Fintype.card ι - 1) t p
  have hj : j ≤ t := order_le ht hp hp'
  have hh := count_inter_tail_mul R hw t j
  simp only [hs, hr] at hh
  rw [sharp, bound, le_div_iff₀' (by exact_mod_cast Nat.choose_pos hj :
    (0 : ℝ) < t.choose j)]
  convert hh using 2
  congr 1
  ext U; simp

end IsLocalStochastic

namespace StabCode.Memory

variable {ι J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {n r t : ℕ} {p δ ε : ℝ}

theorem cover_star {i : ι} (h : S.CoversStar i t) :
    ObstructionCover S (fun U => t + 1 ≤ #(U.erase i)) :=
  fun _ _ hu hv => h.union (by omega) (by omega)

/-- Extra protection of all `(t+1)`-sets touching a center
removes that site from the sharp count price. -/
theorem answerRank_star_upper (n : ℕ) (ht : t < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : sharp n (t + 1) p ≤ δ) :
    answerRank (n + 1) p δ ≤ leastRank n (2 * t + 1) + 1 := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n (2 * t + 1)
  obtain ⟨T, i, hr, he⟩ := add_star hd
  have hh := EventBudget.erase_tail i (t := t + 1) (by simp [ht]) hp hp'
  rw [Fintype.card_fin, Nat.add_sub_cancel] at hh
  refine le_trans (Nat.sInf_le (s := {r | ∃ S : StabCode (Fin (n + 1)), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ})
      ⟨T, rfl, _, cover_star he, fun w hw => (hh w hw).trans hu⟩) ?_
  rwa [← hs]

/-- The sharp risk at the check count for one frozen site,
including arbitrary degenerate competitors without a frozen site. -/
theorem answerRank_star_iff (hr : 5 ≤ r) (hn : 3 * n + 1 = 4 ^ r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ) (he : δ < 1) :
    answerRank (n + 1) p δ ≤ 2 * r + 1 ↔ pairPrice n p ≤ δ := by
  have hl : 1024 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide : 0 < 4) hr
  constructor
  · intro hh
    have hv := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by rfl] at hv
    simpa using answerRank_star_all hp hp' hδ he (by omega : 128 ≤ n + 1) (by omega)
  intro hh
  obtain ⟨S, hk, hs⟩ := perfect_family (by omega : 2 ≤ r) hn
  have hS := S.rank_add_numLogical
  rw [Fintype.card_fin] at hS
  refine (answerRank_star_upper n (t := 1) (by omega) hp hp'
    ((sharp_two_le (by omega) hp hp').trans hh)).trans ?_
  have := leastRank_le hs.distance
  change leastRank n 3 + 1 ≤ _
  omega

/-- **All-rate optimal risk for a joint schedule.** The total
failure price is clipped at one. The quantified decoder must
return an answer and may process all the syndrome records. -/
theorem star_schedule_iff [Nonempty J] (block : J → B) (hr : 5 ≤ r)
    (hn : 3 * n + 1 = 4 ^ r) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    (∃ (S : StabCode (Fin (n + 1))) (M : Fin S.rank → Pauli (Fin (n + 1))),
      S.rank ≤ 2 * r + 1 ∧ S.IsBasis M ∧ Reliable S M block p ε) ↔
      min 1 (Fintype.card J * pairPrice n p) ≤ ε := by
  by_cases h : ε < 1
  · have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
    rw [← answerRank_iff block he h, answerRank_star_iff hr hn hp hp' (by positivity)
      ((div_lt_one (by positivity)).mpr (h.trans_le ha)), le_div_iff₀' (by positivity),
      min_le_iff, or_iff_right h.not_ge]
  have h₁ : 1 ≤ ε := le_of_not_gt h
  refine iff_of_true ?_ ((min_le_left _ _).trans h₁)
  obtain ⟨S, hk, hs⟩ := perfect_family (by omega : 2 ≤ r) hn
  obtain ⟨T, _, ht, _⟩ := add_star (t := 1) hs.distance
  obtain ⟨M, hm⟩ := T.exists_isBasis
  have hS := S.rank_add_numLogical
  rw [Fintype.card_fin] at hS
  refine ⟨T, M, by omega, hm, fun _ _ => 0, ?_⟩
  intro w hw _ _
  exact (sum_le_univ_sum_of_nonneg hw.nonneg).trans (hw.sum_eq_one.le.trans h₁)

variable {κ : Type*} {M : κ → Pauli ι} {block : J → B}

/-- A schedule attaining the optimum below saturation necessarily
has a fixed site. Redundant syndrome generators are permitted. -/
theorem Reliable.star_fixed [Nonempty J] (h : Reliable S M block p ε)
    (hm : S.IsGeneratedBy M) (hp : 0 < p) (hp' : p ≤ 1) (he : ε < 1)
    (hn : 128 ≤ Fintype.card ι) (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι)
    (ht : ε ≤ Fintype.card J * pairPrice (Fintype.card ι - 1) p) :
    ∃ z ∈ S.hat, Symp.weight z = 1 := by
  obtain ⟨P, hP, hc⟩ := (reliable_iff_cover hm he).mp h
  have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  exact hP.fixed hc hp hp' ((div_lt_one (by positivity)).mpr (he.trans_le ha)) hn hr
    ((div_le_iff₀' (by positivity)).mpr ht)

/-- The cost of excluding a fixed site survives arbitrary
joint processing, multiplied by the number of block-rounds. -/
theorem Reliable.star_unfixed [Nonempty J] (h : Reliable S M block p ε)
    (hm : S.IsGeneratedBy M) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1)
    (hn : 128 ≤ Fintype.card ι) (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι)
    (hf : ∀ z ∈ S.hat, Symp.weight z ≠ 1) :
    Fintype.card J * (pairPrice (Fintype.card ι - 1) p +
      (((Fintype.card ι - 2) / 8 : ℕ) : ℝ) * pairShare (Fintype.card ι - 1) p) ≤ ε := by
  obtain ⟨P, hP, hc⟩ := (reliable_iff_cover hm he).mp h
  have ha : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  exact (le_div_iff₀' (by positivity)).mp
    (hP.unfixed hc hp hp' ((div_lt_one (by positivity)).mpr (he.trans_le ha)) hn hr hf)

end StabCode.Memory
