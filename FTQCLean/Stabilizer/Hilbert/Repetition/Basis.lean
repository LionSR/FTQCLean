/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.LineLoss
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.RiskComparison

/-!
# Optimizing over check bases of the repetition product

A change of the classical check basis preserves block length and
distance of the quantum code. It can nevertheless change the optimal
logical loss at its first nonzero order. At odd distance, the obstruction
to attaining the universal straight-line count is exactly a row of
weight two in either check matrix.
-/

open Finset Matrix CSSCode

namespace HGP

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

/-- A basis of parity checks for a length-`m+1` repetition code. -/
def RepBasis (H : Matrix (Fin m) (Fin (m + 1)) F2) : Prop :=
  LinearCode.ofCheck H = LinearCode.ofCheck (openRepCheck m)

namespace RepBasis

theorem rank (h : RepBasis H) : H.rank = m := by
  have hh := LinearCode.finrank_ofCheck_add_rank H
  rw [h, finrank_ofCheck_openRepCheck, Fintype.card_fin] at hh
  omega

theorem dual (h : RepBasis H) : LinearCode.ofCheck Hᵀ = ⊥ := by
  have hh := LinearCode.finrank_ofCheck_add_rank Hᵀ
  rw [Matrix.rank_transpose, h.rank, Fintype.card_fin] at hh
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem numLogical (h : RepBasis H) (k : RepBasis K) :
    (hgp H K).toStabCode.numLogical = 1 := by
  rw [numLogical_hgp, h, k, finrank_ofCheck_openRepCheck, h.dual, k.dual, finrank_bot]

theorem distance (h : RepBasis H) (k : RepBasis K) :
    (hgp H K).toStabCode.distance = (m + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have hn : LinearCode.ofCheck H ≠ ⊥ := by
      intro h'
      have he := finrank_ofCheck_openRepCheck m
      rw [← h, h', finrank_bot] at he
      omega
    rw [distance_toStabCode]
    refine (min_le_left _ _).trans ((xDistance_hgp_le_right H K hn).trans ?_)
    rw [k, minDist_ofCheck_openRepCheck]
  · have hh := min_minDist_le_distance_hgp H K
    rw [h, k, h.dual, k.dual, minDist_ofCheck_openRepCheck, LinearCode.minDist_bot,
      min_self, min_self, min_top_right] at hh
    exact hh

theorem active (h : RepBasis H) : H.activeSites = univ :=
  activeSites_of_repetition (Eq.trans h (ofCheck_openRepCheck_eq_span m))

theorem inactive (h : RepBasis H) : Hᵀ.activeSites = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨u, hu, hn⟩ := mem_activeSites.mp hi
  rw [← LinearCode.mem_ofCheck, h.dual, Submodule.mem_bot] at hu
  exact hn (congrFun hu i)

theorem no_dual_bend (h : RepBasis H) : ¬ Nonempty (Bend Hᵀ Kᵀ d) := by
  rintro ⟨D⟩
  have ha : D.a ∈ Hᵀ.activeSites := mem_activeSites.mpr D.active
  rw [h.inactive] at ha
  exact notMem_empty _ ha

theorem has_bend_iff (h : RepBasis H) (k : RepBasis K) (hm : 0 < m) :
    Nonempty (Bend H K (m + 1)) ↔ ∃ r, hammingNorm (H.row r) = 2 := by
  constructor
  · exact fun ⟨D⟩ => ⟨D.r, D.two⟩
  · rintro ⟨r, hr⟩
    obtain ⟨a, b, hn, he⟩ := card_eq_two.mp hr
    let s : Fin m := ⟨0, hm⟩
    have hs : Function.Surjective K.mulVec :=
      mulVec_surjective_iff_rank_eq_card.mpr (by rw [k.rank, Fintype.card_fin])
    obtain ⟨x, hx⟩ := hs (Pi.single s 1)
    have hu : K *ᵥ 1 = 0 :=
      (repetition_kernel (Eq.trans k (ofCheck_openRepCheck_eq_span m)) _).mpr (.inr rfl)
    refine ⟨⟨a, b, r, s, x, 1 - x, hn, mem_activeSites.mp (by rw [h.active]; simp), ?_,
      hx, ?_, ?_, ?_⟩⟩
    · intro i
      have hi := Finset.ext_iff.mp he i
      rw [mem_filter, and_iff_right (mem_univ _), mem_insert, mem_singleton] at hi
      exact hi
    · rw [mulVec_sub, hu, hx, zero_sub]
      funext i
      rw [Pi.neg_apply, CharTwo.neg_eq]
    · intro j hj
      rw [Pi.sub_apply, Pi.one_apply, F2.eq_one_of_ne_zero hj, sub_self]
    · rw [add_sub_cancel]
      simp [hammingNorm]

theorem deficit (h : RepBasis H) (ht : 1 ≤ t) (hm : m + 1 = 2 * t - 1) :
    H.syndromeDeficit t = (m + 1).choose t := by
  have hn : 2 * t ≤ Fintype.card (Fin (m + 1)) + 1 := by rw [Fintype.card_fin]; omega
  rw [syndromeDeficit_repetition (Eq.trans h (ofCheck_openRepCheck_eq_span m)) ht hn,
    Fintype.card_fin, ite_eq_left (by omega), hm]

theorem straight (h : RepBasis H) (k : RepBasis K) (ht : 1 ≤ t) (hm : m + 1 = 2 * t - 1) :
    lineLoss H K t = 2 * (m + 1) * (m + 1).choose t := by
  rw [lineLoss, h.active, k.active, h.inactive, k.inactive, card_empty, card_univ,
    Fintype.card_fin, h.deficit ht hm, k.deficit ht hm]
  ring

theorem no_dual_link (h : RepBasis H) : links Hᵀ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨q, _, _, hq, _⟩ := mem_links.mp hp
  rw [h.inactive] at hq
  exact notMem_empty _ hq

theorem count (h : RepBasis H) (k : RepBasis K) (ht : 1 ≤ t) (hm : m + 1 = 2 * t - 1) :
    xCount H K (m + 1) t =
      (m + 1) * (m + 1).choose t + (links H).card * (splitMasks K (m + 1) t).card := by
  rw [xCount, xLineLoss, h.active, k.inactive, card_empty, card_univ, Fintype.card_fin,
    k.deficit ht hm, bendCount, bendCount, k.no_dual_link, card_empty, zero_mul, zero_mul,
    add_zero, add_zero]

/-- **Repetition-product converse.** Every basis pays for all straight
lines. No regularity or row-weight bound is required. -/
theorem lower (h : RepBasis H) (k : RepBasis K) (ht : 2 ≤ t) (hm : m + 1 = 2 * t - 1) :
    ((2 * (m + 1) * (m + 1).choose t : ℕ) : ℝ) ≤ (hgp H K).toStabCode.leadingRisk t := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  rw [leadingRisk_eq hd (by omega) ht, h.straight k (by omega) hm]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- **Optimal check bases at odd distance.** A single weight-two check
in either matrix suffices for strict excess. -/
theorem optimal_iff (h : RepBasis H) (k : RepBasis K) (ht : 2 ≤ t) (hm : m + 1 = 2 * t - 1) :
    (hgp H K).toStabCode.leadingRisk t = ((2 * (m + 1) * (m + 1).choose t : ℕ) : ℝ) ↔
      (∀ i, hammingNorm (H.row i) ≠ 2) ∧ (∀ i, hammingNorm (K.row i) ≠ 2) := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  have he : m + 1 + 1 = 2 * t := by omega
  rw [← h.straight k (by omega) hm, leadingRisk_eq_lineLoss_iff hd he.ge ht,
    and_iff_right he, HasBend, or_iff_left k.no_dual_bend, or_iff_left h.no_dual_bend,
    h.has_bend_iff k (by omega), k.has_bend_iff h (by omega), not_or]
  simp

end RepBasis

end HGP
