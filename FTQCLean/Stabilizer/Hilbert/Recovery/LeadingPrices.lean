/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LeadingRisk

/-!
# Computing the leading error on the critical layer only

One price per size-`t` mask suffices. The constraints involve only
lists of errors of weight at most `t`. In particular every split of
a logical operator gives a constraint, even when its sides have
different sizes.
-/

open Finset FinitePacking

namespace StabCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d t : ℕ}
    {z : Finset ι → ℝ} {r : ℝ}

/-- The reduced dual, with a zero charge for all smaller supports. -/
structure LayerPrices (S : StabCode ι) (t : ℕ) (z : Finset ι → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ z A
  rivals : ∀ T, S.Rivals id T → (∀ P ∈ T, P.support.card ≤ t) →
    (T.card : ℝ) - 1 ≤ ∑ P ∈ T, layerCap t z P.support

private theorem layer_price (z : Finset ι → ℝ) {P : Pauli ι} (h : P.support.card ≤ t) :
    ∑ A, z A * tailCharge GenPauli.support t P A = layerCap t z P.support := by
  rw [sum_eq_single_of_mem P.support (mem_univ _)]
  · simp [tailCharge, maskCharge, layerCap, show t ≤ P.support.card ↔ P.support.card = t by omega]
  · intro A _ hn
    by_cases hs : A ⊆ P.support
    · have ha := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hn⟩)
      simp [tailCharge, show ¬ t ≤ A.card by omega]
    · simp [tailCharge, maskCharge, hs]

omit [DecidableEq ι] in
private theorem layer_cost (t : ℕ) (z : Finset ι → ℝ) :
    ∑ A, z A * layerCap t (fun _ => 1) A =
      ∑ A ∈ powersetCard t (univ : Finset ι), z A := by
  have he : powersetCard t (univ : Finset ι) = univ.filter (fun A => A.card = t) := by
    ext; simp
  rw [he, sum_filter]
  simp [layerCap]

private theorem layer_of_cover
    (hz : Covers (demand (S.Rivals id) (tailCharge GenPauli.support t)) z) :
    S.LayerPrices t z := by
  refine ⟨hz.1, fun T ht hw => ?_⟩
  by_cases hn : 2 ≤ T.card
  · refine ((listCover_iff.mp hz).2 T ht hn).trans_eq ?_
    exact sum_congr rfl fun P hp => layer_price z (hw P hp)
  · have h : (T.card : ℝ) ≤ 1 := by exact_mod_cast show T.card ≤ 1 by omega
    exact (sub_nonpos.mpr h).trans (sum_nonneg fun P _ => layerCap_nonneg hz.1 t _)

private theorem LayerPrices.extend (hz : S.LayerPrices t z) :
    Covers (demand (S.Rivals id) (tailCharge GenPauli.support t))
      (fun A => if t < A.card then 1 else z A) := by
  classical
  let f (A : Finset ι) := if t < A.card then 1 else z A
  let g (P : Pauli ι) := ∑ A, f A * tailCharge GenPauli.support t P A
  have hf (A) : 0 ≤ f A := ite_nonneg zero_le_one (hz.nonneg _)
  refine listCover_iff.mpr ⟨hf, fun T ht _ => ?_⟩
  let R := T.filter fun P => P.support.card ≤ t
  have hr : R ⊆ T := filter_subset ..
  have hu : ∀ P ∈ R, P.support.card ≤ t := fun _ h => (mem_filter.mp h).2
  have he : ∑ P ∈ R, layerCap t z P.support = ∑ P ∈ R, g P := by
    refine sum_congr rfl fun P hp => ?_
    unfold g
    rw [layer_price f (hu P hp)]
    simp [layerCap, f, not_lt.mpr (hu P hp)]
  have hh : ∑ _ ∈ T \ R, (1 : ℝ) ≤ ∑ P ∈ T \ R, g P := by
    refine sum_le_sum fun P hp => ?_
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    have hP : t < P.support.card :=
      lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hp, h⟩)
    refine le_trans ?_ (single_le_sum
      (f := fun A => f A * tailCharge GenPauli.support t P A)
      (fun A _ => mul_nonneg (hf A) (tailCharge_nonneg ..)) (mem_univ P.support))
    simp [f, hP, tailCharge, hP.le, maskCharge]
  have hl := hz.rivals R (ht.mono hr) hu
  rw [he] at hl
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hr,
    Nat.cast_sub (card_le_card hr)] at hh
  change (T.card : ℝ) - 1 ≤ ∑ P ∈ T, g P
  rw [← sum_sdiff hr]
  linarith

/-- **The leading coefficient is a minimum over one layer of masks.** -/
theorem leadingRisk_le_iff (h : S.DistGE d) (ht : 2 * t ≤ d + 1) :
    S.leadingRisk t ≤ r ↔ ∃ z, S.LayerPrices t z ∧
      ∑ A ∈ powersetCard t (univ : Finset ι), z A ≤ r := by
  classical
  obtain ⟨x, z, hx, hz, hx', hz'⟩ := layer_attainment (b := fun _ => 1) (fun _ => zero_le_one)
    (h.touches_layer ht)
  rw [layer_cost] at hz'
  constructor
  · intro hr
    exact ⟨z, layer_of_cover hz, hz'.le.trans hr⟩
  · rintro ⟨u, hu, hm⟩
    have hw := weak hx hu.extend
    rw [hx', layer_cost] at hw
    refine hw.trans (le_trans (le_of_eq (sum_congr rfl ?_)) hm)
    intro A ha
    rw [ite_eq_right (not_lt.mpr (mem_powersetCard.mp ha).2.le)]

/-- At a logical split each side can contribute the price of its
entire mask only if it reaches size `t`. -/
theorem LayerPrices.split (hz : S.LayerPrices t z) {X Y : Finset ι}
    (hx : X.card ≤ t) (hy : Y.card ≤ t) (h : ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y)) :
    1 ≤ layerCap t z X + layerCap t z Y := by
  have hm {A B : Finset ι} (hA : A ⊆ B) (hB : B.card ≤ t) :
      layerCap t z A ≤ layerCap t z B := by
    by_cases h : A.card = t
    · rw [eq_of_subset_of_card_le hA (h ▸ hB)]
    · rw [layerCap, ite_eq_right h]
      exact layerCap_nonneg hz.nonneg _ _
  obtain ⟨P, Q, hp, hq, hs, ha⟩ := (S.rivals_iff_union X Y).mp h
  have hn : P ≠ Q := fun h => ha (action_coset_iff.mp (congrArg (fun P : Pauli ι =>
    S.hat.mkQ P.toSymp) h))
  have he := hz.rivals _ (pair_rivals hs ha) (by
    intro R hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (card_le_card hp).trans hx
    · exact (card_le_card hq).trans hy)
  rw [card_pair hn, sum_pair hn] at he
  norm_num at he
  exact he.trans (add_le_add (hm hp hx) (hm hq hy))

end StabCode
