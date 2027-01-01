/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.OrderedHits
import FTQCLean.FT.Erasure.Pattern.SupportOdds
import FTQCLean.FT.Erasure.Line.Stationary

/-!
# A gap between single checks and overlapping checks

If the bulk loss probability is at most one half, complete loss is
less likely than complete survival on any prescribed support, up to
the sharp one-site odds. This excludes every one-check improvement,
for arbitrary length, spacing, Pauli labels and pulse width. Two
checks already give a strict gain before the half-loss point.
-/

open Finset PatternLoss OrderedHits

namespace HazardLoss

/-- Equal site survival probabilities on ordered trigger intervals
give a comparison for the complete erasure of an arbitrary support. -/
theorem supportOdds_of_ordered {ι β : Type*} [LinearOrder ι] [Fintype ι] [Fintype β]
    [DecidableEq β] {H : β → Finset ι} (h : Ordered (incident H)) {p : β → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) {q : ℝ} (hq : 1 / 2 ≤ q)
    (hm : ∀ i, miss p (incident H i) = q) : SupportOdds (lost H) (faultWeight p) q := by
  intro T ht
  have hh : (∑ A with T ⊆ lost H A, faultWeight p A) = hits p (incident H) T := by
    unfold hits
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ht' i hi => ?_, fun ha i hi => ?_⟩
    · obtain ⟨j, hj, hji⟩ := (mem_lost _).mp (ht' hi)
      exact not_disjoint_iff.mpr ⟨j, (mem_incident _).mpr hji, hj⟩
    obtain ⟨j, hj, hji⟩ := not_disjoint_iff.mp (ha i hi)
    exact (mem_lost _).mpr ⟨j, hji, (mem_incident _).mp hj⟩
  have hs : (univ.filter fun A => T ⊆ (lost H A)ᶜ) =
      univ.filter fun A => Disjoint T (lost H A) :=
    filter_congr fun _ _ => subset_compl_iff_disjoint_right
  rw [hh, hs, survival]
  exact h.odds hp hp' hq hm ht

namespace Line

variable {m w : ℕ} {p : ℝ}

theorem ordered_clipped (m w : ℕ) : Ordered (incident (clipped m w)) where
  nested := by
    intro i j k hij hjk z hz
    simp only [mem_inter, mem_incident, mem_clipped] at hz ⊢
    omega
  covered := by
    intro i j k hij hjk h z hz
    obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp h
    simp only [mem_union, mem_incident, mem_clipped] at hz hy hy' ⊢
    omega

/-- In a stationary section the odds constant is attained on any one site. -/
theorem clipped_odds (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 1 / 2 ≤ (1 - p) ^ w) :
    SupportOdds (lost (clipped m w)) (faultWeight fun _ => p) ((1 - p) ^ w) := by
  refine supportOdds_of_ordered (ordered_clipped m w) (fun _ => hp) (fun _ => hp') hq ?_
  intro i
  rw [miss, prod_const, card_incident_clipped]

/-- The open boundary cannot increase the odds of complete loss. -/
theorem window_odds (m : ℕ) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 1 / 2 ≤ (1 - p) ^ w) :
    SupportOdds (lost (window m w)) (faultWeight fun _ => p) ((1 - p) ^ w) :=
  (clipped_odds m hp hp' hq).of_order (by linarith only [hq])
    (pow_le_one₀ (sub_nonneg.mpr hp') (sub_le_self _ hp)) (open_le_clipped hw hp hp')

/-- Any finite open-line witness of improvement below half loss
must have at least two independent stabilizers. -/
theorem gain_needs_two (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 1 / 2 ≤ (1 - p) ^ w) {S : StabCode (Fin m)}
    (h : meanSurviving (lost (window m w)) S (faultWeight fun _ => p) <
      ∑ A, faultWeight (fun _ => p) A * S.stabilizerCount (lost (window m w) A)) :
    2 ≤ S.rank :=
  (window_odds m hw hp hp' hq).rank_of_gain hq
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) h

end Line

end HazardLoss
