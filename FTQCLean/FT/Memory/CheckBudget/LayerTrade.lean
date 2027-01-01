/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.CheckBudget.SupportPacking
import FTQCLean.FT.Noise.TailBounds.LayerRemainder
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerRank

/-!
# Converting a partially covered layer into minimax risk

Two new comparisons for a mandatory-answer decoder. If the target
is below `p^t` then every support up to `t` is mandatory. When
`np ≤ 1` the next layer can lose at most `δ/p^(t+1)` supports.
Conversely the omitted part of the layer and the entire next
tail suffice. In the gap between adjacent whole-support prices
these comparisons can identify the optimum exactly.
-/

open Finset IsLocalStochastic

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {P : Finset X → Prop} {p δ : ℝ} {t : ℕ}

theorem EventBudget.forces (h : EventBudget P p δ) (hp : 0 ≤ p) (he : δ < 1)
    (hn : Fintype.card X * p ≤ 1) (hl : δ < p ^ t) {U : Finset X} (hu : #U ≤ t) : ¬P U := by
  classical
  intro hU
  have hh := h.ball hp he hn t
  have hv : U ∈ (univ.filter fun A : Finset X => #A ≤ t).filter P := by simp [hu, hU]
  have hx : (1 : ℝ) ≤ #((univ.filter fun A : Finset X => #A ≤ t).filter P) :=
    by exact_mod_cast (card_pos.mpr ⟨_, hv⟩)
  exact hl.not_ge ((le_mul_of_one_le_left (by positivity) hx).trans hh)

theorem EventBudget.layer_mass [DecidablePred P] (h : EventBudget P p δ)
    (hp : 0 ≤ p) (he : δ < 1) (hn : Fintype.card X * p ≤ 1) (t : ℕ) :
    (#(((univ : Finset X).powersetCard t).filter P) : ℝ) * p ^ t ≤ δ := by
  apply le_trans _ (h.ball hp he hn t)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  apply filter_subset_filter
  intro U hu
  exact mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp hu).2.le⟩

end IsLocalStochastic

namespace StabCode.Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  {S : StabCode ι} {t n b : ℕ} {p δ : ℝ}

/-- A decoder under a uniform risk bound necessarily provides
a partial-layer promise, even if no distance was prescribed. -/
theorem ObstructionCover.layerBudget (h : ObstructionCover S P) (hc : EventBudget P p δ)
    (hp : 0 ≤ p) (he : δ < 1) (hn : Fintype.card ι * p ≤ 1) (hl : δ < p ^ t)
    (hb : δ + b * p ^ (t + 1) < ((Fintype.card ι).choose (t + 1) + 1) * p ^ (t + 1)) :
    S.LayerBudget t b := by
  classical
  let A := (univ : Finset ι).powersetCard (t + 1)
  let H := A.filter fun U => ¬P U
  refine ⟨H, filter_subset _ _, ?_, ?_⟩
  · by_contra! hh
    have hx := card_filter_add_card_filter_not (s := A) P
    have ha : #A = (Fintype.card ι).choose (t + 1) := by simp [A]
    have hw : ((Fintype.card ι).choose (t + 1) : ℝ) + 1 ≤ #(A.filter P) + (b : ℝ) := by
      exact_mod_cast (show (Fintype.card ι).choose (t + 1) + 1 ≤ #(A.filter P) + b by
        unfold H at hh; omega)
    have hv : (#(A.filter P) : ℝ) * p ^ (t + 1) ≤ δ := hc.layer_mass hp he hn _
    linarith only [hb, hv, mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ p ^ (t + 1))]
  have hw (U : Finset ι) (hu : U ∈ univ.supportBall t ∪ H) : ¬P U := by
    rcases mem_union.mp hu with hU | hU
    · exact hc.forces hp he hn hl (mem_supportBall.mp hU).2
    exact (mem_filter.mp hU).2
  exact fun U hu V hv => h _ _ (hw U hu) (hw V hv)

/-- Count only the next layer's complete extensions. -/
theorem cover_of_cliques (h : S.LayerBudget t b)
    (hu : ∀ A ⊆ (univ : Finset ι).powersetCard (t + 1), #A = b →
      (Fintype.card ι).choose (t + 1) * p ^ (t + 1) +
        #(nextCliques A (t + 1)) * p ^ (t + 2) ≤ δ + b * p ^ (t + 1)) :
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ := by
  obtain ⟨A, ha, hb, hg⟩ := h
  obtain ⟨B, hs, he⟩ := exists_subset_card_eq hb
  have hi := hs.trans ha
  refine ⟨fun U => U ∉ univ.supportBall t ∪ B, ?_, EventBudget.partial_layer hi (by
    rw [he]; exact hu _ hi he)⟩
  have hh : univ.supportBall t ∪ B ⊆ univ.supportBall t ∪ A := union_subset_union Subset.rfl hs
  exact fun U V hU hV => hg U (hh (not_not.mp hU)) V (hh (not_not.mp hV))

/-- Pay for the missing supports and one full layer above them.
No independence or small-rate condition enters this direction. -/
theorem cover_of_layer (h : S.LayerBudget t b) (hp : 0 ≤ p)
    (hu : (Fintype.card ι).choose (t + 1) * p ^ (t + 1) +
      (Fintype.card ι).choose (t + 2) * p ^ (t + 2) ≤ δ + b * p ^ (t + 1)) :
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ := by
  apply cover_of_cliques h
  intro A _ _
  have hh : nextCliques A (t + 1) ⊆ (univ : Finset ι).powersetCard (t + 2) :=
    filter_subset _ _
  have hx := card_le_card hh
  rw [card_powersetCard, card_univ] at hx
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx)
    (by positivity))) hu

theorem answerRank_of_layer (hb : b ≤ n.choose (t + 1)) (hp : 0 ≤ p)
    (hu : n.choose (t + 1) * p ^ (t + 1) + n.choose (t + 2) * p ^ (t + 2) ≤
      δ + b * p ^ (t + 1)) :
    answerRank n p δ ≤ layerRank n t b := by
  obtain ⟨S, hs, ht⟩ := layerRank_attained hb
  exact Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ}) ⟨S, hs, cover_of_layer ht hp (by simpa)⟩

/-- The correction of `b` supports only incurs a fraction
`b / choose n (t+1)` of the full next-layer remainder. -/
theorem answerRank_of_fraction (hb : b ≤ n.choose (t + 1)) (hp : 0 ≤ p)
    (hu : (t + 2 : ℝ) * (n.choose (t + 1) * p ^ (t + 1)) +
      b * (((n - (t + 1) : ℕ) : ℝ) * p ^ (t + 2)) ≤
        (t + 2) * (δ + b * p ^ (t + 1))) :
    answerRank n p δ ≤ layerRank n t b := by
  obtain ⟨S, hs, ht⟩ := layerRank_attained hb
  refine Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ}) ⟨S, hs, cover_of_cliques ht ?_⟩
  intro A ha he
  have hx := nextCliques_bound ha
  rw [he, Fintype.card_fin] at hx
  have hc : (#(nextCliques A (t + 1)) : ℝ) * (t + 2) ≤ b * ((n - (t + 1) : ℕ) : ℝ) := by
    norm_cast
  rw [Fintype.card_fin]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (t : ℝ) + 2)
  linarith only [hu, mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ p ^ (t + 2))]

/-- A priority region of size `x` incurs only `choose x 3`
additional triple events. The rate can be arbitrary. -/
theorem answerRank_of_region {S : StabCode (Fin n)} {X : Finset (Fin n)}
    (h : S.Prioritizes X 2)
    (hu : n.choose 2 * p ^ 2 + (#X).choose 3 * p ^ 3 ≤ δ + (#X).choose 2 * p ^ 2) :
    answerRank n p δ ≤ S.rank := by
  refine Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧
    ∃ P, ObstructionCover S P ∧ EventBudget P p δ})
    ⟨S, rfl, fun U => U ∉ univ.supportBall 1 ∪ X.powersetCard 2, ?_,
      EventBudget.partial_layer (powersetCard_mono (subset_univ X)) ?_⟩
  · exact fun U V hU hV => h.family U (not_not.mp hU) V (not_not.mp hV)
  rw [Fintype.card_fin, nextCliques_layer X (by decide), card_powersetCard, card_powersetCard]
  exact hu

theorem layerRank_of_answer (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hl : δ < p ^ t)
    (hb : δ + b * p ^ (t + 1) < (n.choose (t + 1) + 1) * p ^ (t + 1)) :
    layerRank n t b ≤ answerRank n p δ := by
  obtain ⟨S, hs, P, h, hc⟩ := answerRank_attained n p hδ
  exact (layerRank_le (h.layerBudget hc hp he (by simpa) hl (by simpa using hb))).trans_eq hs

/-- Exact identification in each interval where the remainder
fits below the next whole-support price. -/
theorem answerRank_eq_layer (hb : b ≤ n.choose (t + 1)) (hp : 0 ≤ p)
    (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1) (hl : δ < p ^ t)
    (hu : n.choose (t + 1) * p ^ (t + 1) + n.choose (t + 2) * p ^ (t + 2) ≤
      δ + b * p ^ (t + 1))
    (hc : δ + b * p ^ (t + 1) < (n.choose (t + 1) + 1) * p ^ (t + 1)) :
    answerRank n p δ = layerRank n t b :=
  le_antisymm (answerRank_of_layer hb hp hu) (layerRank_of_answer hp hδ he hn hl hc)

end StabCode.Memory
