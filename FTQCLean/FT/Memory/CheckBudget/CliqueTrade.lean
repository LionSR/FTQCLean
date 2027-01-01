/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.LayerTrade
import FTQCLean.ForMathlib.Combinatorics.ColexClique

/-!
# Memory risk from the number of protected sets alone

Apply Kruskal–Katona to the minimal failures of size `t+2`.
In particular, choosing *any* `choose m 2` pairs costs no more
in residual triple risk than protecting the complete graph on
`m` sites. This reduces the worst-case remainder from cubic in
the block size to order `b^(3/2)` in the pair count `b`.
-/

open Finset
open scoped FinsetFamily

namespace IsLocalStochastic

variable {k m n : ℕ} {A : Finset (Finset (Fin n))}

theorem shadow_nextCliques (A : Finset (Finset (Fin n))) (k : ℕ) :
    ∂ (nextCliques A k) ⊆ A := by
  intro U hu
  obtain ⟨V, hv, hs, he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hu
  obtain ⟨hc, ha⟩ := mem_nextCliques.mp hv
  exact ha (mem_powersetCard.mpr ⟨hs, by omega⟩)

theorem nextCliques_cap (hk : 0 < k) (ha : #A ≤ m.choose k) :
    #(nextCliques A k) ≤ m.choose (k + 1) :=
  card_le_choose_of_shadow_le hk (fun _ hu => (mem_nextCliques.mp hu).1)
    ((card_le_card (shadow_nextCliques A k)).trans ha)

/-- At a binomial budget the upper bound is attained. -/
theorem nextCliques_max (X : Finset (Fin n)) (hk : 0 < k) (ha : #A ≤ (#X).choose k) :
    #(nextCliques A k) ≤ #(nextCliques (X.powersetCard k) k) := by
  rw [nextCliques_layer X hk, card_powersetCard]
  exact nextCliques_cap hk ha

end IsLocalStochastic

namespace StabCode.Memory

open IsLocalStochastic

variable {t b m n : ℕ} {p δ : ℝ}

/-- A smaller, shape-independent upper bound for sparse requests. -/
theorem answerRank_of_cap (hb : b ≤ n.choose (t + 1)) (hp : 0 ≤ p)
    (hm : b ≤ m.choose (t + 1))
    (hu : n.choose (t + 1) * p ^ (t + 1) + m.choose (t + 2) * p ^ (t + 2) ≤
      δ + b * p ^ (t + 1)) :
    answerRank n p δ ≤ layerRank n t b := by
  obtain ⟨S, hs, ht⟩ := layerRank_attained hb
  refine Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ}) ⟨S, hs, cover_of_cliques ht ?_⟩
  intro A _ he
  rw [Fintype.card_fin]
  have hc := nextCliques_cap (Nat.succ_pos t) (he.trans_le hm)
  exact le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))) hu

/-- Exact equality of the minimax memory price and the
partial-layer price in each of the indicated intervals.
Only a region-sized residual term needs to fit in the slack.
Neither optimization restricts where the extra supports lie. -/
theorem answerRank_eq_cap (hb : b ≤ n.choose (t + 1)) (hp : 0 ≤ p)
    (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1) (hl : δ < p ^ t)
    (hm : b ≤ m.choose (t + 1))
    (hu : n.choose (t + 1) * p ^ (t + 1) + m.choose (t + 2) * p ^ (t + 2) ≤
      δ + b * p ^ (t + 1))
    (hc : δ + b * p ^ (t + 1) < (n.choose (t + 1) + 1) * p ^ (t + 1)) :
    answerRank n p δ = layerRank n t b :=
  le_antisymm (answerRank_of_cap hb hp hm hu) (layerRank_of_answer hp hδ he hn hl hc)

end StabCode.Memory
