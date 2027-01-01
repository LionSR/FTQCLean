/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LocalMaskLoad
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Layer

/-!
# A finite interval for the leading HGP lower bound

At order `t` charge only masks of size `t-1` and `t` on a single
classical line or in a pair of the remaining ambiguities. The line
tables intersect on at most one site and the matching uses masks
outside those tables. This gives simultaneous finite-rate lower
bounds when `t ≥ 3`.
-/

open Finset Matrix CSSCode Edmonds FinitePacking

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d t : ℕ}
  {z : Finset ι → ℝ}

theorem price_nonneg (hz : ∀ A, 0 ≤ z A) (W : Finset ι) : 0 ≤ price z W := by
  rw [price_eq_sum]
  exact sum_nonneg fun A _ => hz A

/-- No nontrivial rival list on this ball can use a smaller error. -/
theorem critical_prices (hd : S.DistGE d) (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t)
    (hz : Covers (demand (S.Rivals id) (maskCharge GenPauli.support)) z) :
    S.ErrorPrices t (fun P => if t - 1 ≤ P.support.card then price z P.support else 0) := by
  have hn := price_nonneg hz.1
  refine ⟨fun _ => ite_nonneg (hn _) le_rfl, ?_, ?_⟩
  · intro P hp
    rw [hp, card_empty, ite_eq_right (by omega)]
  intro T hT hw
  rcases le_or_gt T.card 1 with h | h
  · exact le_trans (sub_nonpos.mpr (by exact_mod_cast h))
      (sum_nonneg fun _ _ => ite_nonneg (hn _) le_rfl)
  refine le_trans ((listCover_iff.mp hz).2 T hT h) (le_of_eq ?_)
  refine sum_congr rfl fun P hp => ?_
  obtain ⟨A, ha, B, hb, hne⟩ := one_lt_card.mp h
  have hh : ∃ Q ∈ T, P ≠ Q := by
    rcases eq_or_ne P A with rfl | he
    · exact ⟨B, hb, hne⟩
    · exact ⟨A, ha, he⟩
  obtain ⟨Q, hq, he⟩ := hh
  have hs : t - 1 ≤ P.support.card := by
    by_contra! he'
    have hu := (S.rivals_iff_union P.support Q.support).mpr
      ⟨P, Q, le_rfl, le_rfl, hT.sector _ hp _ hq, hT.distinct hp hq he⟩
    exact hu (QCode.detects_iff_avoiding.mp (distGE_codeSpace_iff.mpr hd _
      ((card_union_le ..).trans_lt (by have := hw Q hq; omega))))
  rw [ite_eq_left hs]
  rfl

end StabCode

namespace HGP

variable {R I S J : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ} {p : ℝ}

theorem price_lower (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 3 ≤ t)
    (D : BadFamily ((I × J) ⊕ (R × S))) (hk : ∀ X ∈ D, t - 1 ≤ X.card)
    (hl : ∀ i X, t - 1 ≤ X.card → X.card ≤ t → X ⊆ (tables H K t i).sites → X ∈ D)
    (hv : cover (bendGraph (hgp H K).toStabCode t) ⊆ D)
    {z : Finset ((I × J) ⊕ (R × S)) → ℝ}
    (hz : Covers (demand ((hgp H K).toStabCode.Rivals id) (maskCharge GenPauli.support)) z) :
    (hgp H K).toStabCode.leadingRisk t ≤ ∑ X ∈ D, price z X := by
  have hn := StabCode.price_nonneg hz.1
  have hw := StabCode.critical_prices hd ht (by omega : 2 ≤ t) hz
  rw [leadingRisk_eq hd ht (by omega), ← sum_tables]
  refine StabCode.SyndromeTable.sum_add_matching_le univ (tables H K t) D hk
    ?_ (bipartite_acrossGraph _ _) ?_ _ hn ?_ ?_
  · intro i _ j _ hne
    exact (overlap H K t hne).trans_lt (by omega)
  · intro X h
    exact ⟨hv h, fun i _ => offLine_not_subset H K t (mem_cover_acrossGraph h).2 i⟩
  · intro i _
    let T := tables H K t i
    refine T.paid D hw _ hn ?_
    intro j hj
    split
    · rename_i he
      rw [ite_eq_left (hl i _ he (T.size j hj) (T.inside j hj))]
    · exact ite_nonneg (hn _) le_rfl
  · exact fun _ _ h => BadFamily.price_add_of_union
      (StabCode.cutCover_of_listCover hz) (mem_bendGraph.mp h).2

/-- Only the size of the neighborhoods of the two kinds of critical
masks enters this finite-rate lower bound. -/
theorem lower_of_neighborhoods (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 3 ≤ t) (hp : 0 ≤ p)
    (hnp : Fintype.card ((I × J) ⊕ (R × S)) * p ≤ ((t - 1 : ℕ) : ℝ))
    (N : ((I × J) ⊕ (R × S)) → Finset ((I × J) ⊕ (R × S)))
    (hN : ∀ a, (N a).card * p ≤ 1)
    (hl : ∀ i, ∀ a ∈ (tables H K t i).sites, (tables H K t i).sites ⊆ N a)
    (hv : ∀ X ∈ cover (bendGraph (hgp H K).toStabCode t), ∀ a ∈ X, X ⊆ N a) :
    p ^ t * (hgp H K).toStabCode.leadingRisk t ≤ (hgp H K).toStabCode.localRisk p := by
  classical
  obtain ⟨z, hz, he⟩ := (StabCode.localRisk_le_iff (S := (hgp H K).toStabCode) hp).mp le_rfl
  let D := univ.filter fun X : Finset ((I × J) ⊕ (R × S)) =>
    (t - 1 ≤ X.card ∧ X.card ≤ t) ∧ ∀ a ∈ X, X ⊆ N a
  have hh := price_lower hd ht ht₀ D (fun _ h => (mem_filter.mp h).2.1.1)
    (fun i _ ha hb hc => mem_filter.mpr
      ⟨mem_univ _, ⟨ha, hb⟩, fun a h => hc.trans (hl i a (hc h))⟩)
    (fun X h => mem_filter.mpr ⟨mem_univ _, by rw [(mem_cover_acrossGraph h).1]; omega,
      hv X h⟩) hz
  have hc := BadFamily.local_price (F := D) (fun _ h => (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2) hp hN (by omega : 2 ≤ t) hnp hz.1
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hp _)).trans (hc.trans he)

end HGP
