/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LeadingPrices

/-!
# From shortest logical supports to the sharp coefficient

A region supporting a logical action on `2t-1` or `2t` sites costs
at least `choose (2t-1) t` in the layer dual. For odd size all larger
halves are mandatory. For even size complementary halves share a
unit price. Overlap is charged only at size `t`, so regions can
share up to `t-1` sites without a loss in the count.
-/

open Finset FinitePacking

namespace StabCode

variable {ι : Type} {I : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d t : ℕ}
    {z : Finset ι → ℝ} {R : Finset ι} {s : Finset I} {A : I → Finset ι} {w : I → ℝ}

private theorem central_choose (ht : 1 ≤ t) :
    (2 * t).choose t = 2 * (2 * t - 1).choose t := by
  let m := 2 * t - 1
  have he : m.choose (t - 1) = m.choose t :=
    Nat.choose_symm_of_eq_add (by unfold m; omega)
  have hp := Nat.choose_succ_succ m (t - 1)
  rw [show (t - 1).succ = t by omega, he, ← two_mul,
    show m.succ = 2 * t by unfold m; omega] at hp
  exact hp

/-- A shortest region, or one more site when the distance is odd. -/
theorem LayerPrices.region (hz : S.LayerPrices t z) (ht : 1 ≤ t)
    (hr : ¬ S.codeSpace.logicalRegions.Avoiding R)
    (hw : R.card = 2 * t - 1 ∨ R.card = 2 * t) :
    ((2 * t - 1).choose t : ℝ) ≤ ∑ U ∈ R.powersetCard t, z U := by
  have he (U) (hu : U ∈ R.powersetCard t) :
      1 ≤ z U + layerCap t z (R \ U) := by
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
    have hd : (R \ U).card ≤ t := by rw [card_sdiff_of_subset hs]; omega
    have hh := hz.split hc.le hd (by rwa [union_sdiff_of_subset hs])
    rwa [layerCap, ite_eq_left hc] at hh
  rcases hw with hw | hw
  · have hu : ∑ _ ∈ R.powersetCard t, (1 : ℝ) ≤ ∑ U ∈ R.powersetCard t, z U := by
      refine sum_le_sum fun U hU => ?_
      have hh := he U hU
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU
      rw [layerCap, card_sdiff_of_subset hs, ite_eq_right (by omega), add_zero] at hh
      exact hh
    simpa [card_powersetCard, hw] using hu
  · have hU (U) (hu : U ∈ R.powersetCard t) : R \ U ∈ R.powersetCard t := by
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hu
      exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs]; omega⟩
    have hI (U) (hu : U ∈ R.powersetCard t) : R \ (R \ U) = U :=
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hu).1
    have hc : ∑ U ∈ R.powersetCard t, layerCap t z (R \ U) = ∑ U ∈ R.powersetCard t, z U := by
      refine sum_bij' (fun U _ => R \ U) (fun U _ => R \ U) hU hU hI hI fun U hu => ?_
      rw [layerCap, ite_eq_left (mem_powersetCard.mp (hU U hu)).2]
    have hh := sum_le_sum he
    rw [sum_const, card_powersetCard, hw, central_choose ht, nsmul_eq_mul, sum_add_distrib,
      hc, Nat.cast_mul, Nat.cast_ofNat] at hh
    linarith

/-- **Fractional packing of logical regions with overlaps measured at
the critical order.** The hypotheses do not require inclusion minimality. -/
theorem leadingRisk_lower (h : S.DistGE d) (ht : 2 * t ≤ d + 1) (ht₀ : 1 ≤ t)
    (hr : ∀ i ∈ s, ¬ S.codeSpace.logicalRegions.Avoiding (A i))
    (ha : ∀ i ∈ s, (A i).card = 2 * t - 1 ∨ (A i).card = 2 * t)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ U : Finset ι, U.card = t → ∑ i ∈ s with U ⊆ A i, w i ≤ 1) :
    ((2 * t - 1).choose t : ℝ) * ∑ i ∈ s, w i ≤ S.leadingRisk t := by
  obtain ⟨z, hz, he⟩ := (leadingRisk_le_iff h ht).mp le_rfl
  let F := powersetCard t (univ : Finset ι)
  have hf (i) : (A i).powersetCard t = F.filter (· ⊆ A i) := by
    ext U
    simp [F, and_comm]
  refine le_trans ?_ he
  calc
    _ ≤ ∑ i ∈ s, w i * ∑ U ∈ (A i).powersetCard t, z U := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun i hi => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hz.region ht₀ (hr i hi) (ha i hi)) (hw i hi)
    _ = ∑ U ∈ F, z U * ∑ i ∈ s with U ⊆ A i, w i := by
      simp only [hf, sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun U _ => sum_congr rfl fun i _ => by rw [mul_comm]
    _ ≤ _ := sum_le_sum fun U hu =>
      mul_le_of_le_one_right (hz.nonneg U) (hc U (mem_powersetCard.mp hu).2)

/-- A set of size-`t` masks blocking every critical split gives a
deterministic certificate for the leading coefficient. -/
theorem leadingRisk_le_of_blocks (h : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (F : BadFamily ι) (hf : ∀ U ∈ F, U.card = t)
    (hb : ∀ X Y : Finset ι, X.card ≤ t → Y.card ≤ t →
      ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y) → X ∈ F ∨ Y ∈ F) :
    S.leadingRisk t ≤ F.card := by
  let z := fun U => if U ∈ F then (1 : ℝ) else 0
  have he (U) : layerCap t z U = z U := by
    by_cases hu : U ∈ F
    · simp [layerCap, hf U hu]
    · simp [layerCap, z, hu]
  refine (leadingRisk_le_iff h ht).mpr ⟨z, ⟨fun _ => ite_nonneg zero_le_one le_rfl,
    fun T hT hw => ?_⟩, ?_⟩
  · have hc : (T.filter fun P => P.support ∉ F).card ≤ 1 := by
      refine card_le_one.mpr fun P hp Q hq => ?_
      obtain ⟨hp, hn⟩ := mem_filter.mp hp
      obtain ⟨hq, hm⟩ := mem_filter.mp hq
      by_contra hne
      have hu := (S.rivals_iff_union P.support Q.support).mpr
        ⟨P, Q, le_rfl, le_rfl, hT.sector _ hp _ hq, hT.distinct hp hq hne⟩
      exact (hb _ _ (hw P hp) (hw Q hq) hu).elim hn hm
    simp only [he, z, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sub_le_iff_le_add]
    exact_mod_cast show T.card ≤ (T.filter fun P => P.support ∈ F).card + 1 by
      have := card_filter_add_card_filter_not (s := T) (fun P : Pauli ι => P.support ∈ F)
      omega
  · have hc : (powersetCard t (univ : Finset ι)).filter (· ∈ F) ⊆ F :=
        fun _ hu => (mem_filter.mp hu).2
    simp only [z, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card hc

/-- It suffices to mark `2t-1` sites inside each relevant logical
region. There is no coherence cost beyond this counting bound. -/
theorem leadingRisk_upper (h : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (ha : ∀ i ∈ s, (A i).card = 2 * t - 1)
    (hr : ∀ R ∈ S.codeSpace.logicalRegions, R.card ≤ 2 * t → ∃ i ∈ s, A i ⊆ R) :
    S.leadingRisk t ≤ ((2 * t - 1).choose t : ℝ) * s.card := by
  let F := s.biUnion fun i => (A i).powersetCard t
  have hf (U) (hu : U ∈ F) : U.card = t := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hu
    exact (mem_powersetCard.mp hi).2
  refine le_trans (leadingRisk_le_of_blocks h ht F hf ?_) ?_
  · intro X Y hx hy hn
    obtain ⟨R, hR, hu⟩ := (BadFamily.not_avoiding_iff ..).mp hn
    have hw := (card_le_card hu).trans (card_union_le ..)
    obtain ⟨i, hi, hs⟩ := hr R hR (by omega)
    have hxy : A i ⊆ (A i ∩ X) ∪ (A i ∩ Y) := by
      intro j hj
      exact (mem_union.mp (hu (hs hj))).elim
        (fun h => mem_union.mpr (.inl (mem_inter.mpr ⟨hj, h⟩)))
        (fun h => mem_union.mpr (.inr (mem_inter.mpr ⟨hj, h⟩)))
    have hh := (card_le_card hxy).trans (card_union_le ..)
    rw [ha i hi] at hh
    have hk (U : Finset ι) (hU : U.card ≤ t) (hv : t ≤ (A i ∩ U).card) : U ∈ F := by
      have he := eq_of_subset_of_card_le inter_subset_right (hU.trans hv)
      rw [he] at hv
      exact mem_biUnion.mpr ⟨i, hi, mem_powersetCard.mpr
        ⟨inter_eq_right.mp he, hU.antisymm hv⟩⟩
    by_cases hv : t ≤ (A i ∩ X).card
    · exact Or.inl (hk X hx hv)
    · exact Or.inr (hk Y hy (by omega))
  · have hc : F.card ≤ ∑ _ ∈ s, (2 * t - 1).choose t :=
      (card_biUnion_le ..).trans_eq (sum_congr rfl fun i hi => by rw [card_powersetCard, ha i hi])
    rw [sum_const, smul_eq_mul, mul_comm] at hc
    exact_mod_cast hc

/-- **Exact count when critical supports intersect below half
distance.** The regions can overlap physically. The same formula
counts odd and even supports. -/
theorem leadingRisk_eq_count (h : S.DistGE d) (ht : 2 * t ≤ d + 1) (ht₀ : 1 ≤ t)
    (hr : ∀ i ∈ s, ¬ S.codeSpace.logicalRegions.Avoiding (A i))
    (ha : ∀ i ∈ s, (A i).card = 2 * t - 1 ∨ (A i).card = 2 * t)
    (hc : ∀ R ∈ S.codeSpace.logicalRegions, R.card ≤ 2 * t → ∃ i ∈ s, A i ⊆ R)
    (hi : (s : Set I).Pairwise fun i j => (A i ∩ A j).card < t) :
    S.leadingRisk t = ((2 * t - 1).choose t : ℝ) * s.card := by
  refine le_antisymm ?_ ?_
  · have hk (i) (hi : i ∈ s) : ∃ U ⊆ A i, U.card = 2 * t - 1 := by
      apply exists_subset_card_eq
      rcases ha i hi with he | he <;> omega
    choose! U hu he using hk
    refine leadingRisk_upper h ht he fun R hR hw => ?_
    obtain ⟨i, hi, hs⟩ := hc R hR hw
    exact ⟨i, hi, (hu i hi).trans hs⟩
  · have hu (X : Finset ι) (hx : X.card = t) :
        ∑ _i ∈ s with X ⊆ A _i, (1 : ℝ) ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one]
      refine card_le_one.mpr fun i h₁ j h₂ => ?_
      by_contra hn
      exact (hi (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hn).not_ge
        (hx ▸ card_le_card (subset_inter (mem_filter.mp h₁).2 (mem_filter.mp h₂).2))
    simpa using leadingRisk_lower h ht ht₀ hr ha (w := fun _ => 1)
      (fun _ _ => zero_le_one) hu

/-- Exact distance forces the half-distance coefficient to be
nonzero. The binomial multiplicity holds for every stabilizer code. -/
theorem leadingRisk_ge_choose (hd : S.distance = (d : ℕ∞)) (hd₀ : 1 ≤ d) :
    ((2 * ((d + 1) / 2) - 1).choose ((d + 1) / 2) : ℝ) ≤
      S.leadingRisk ((d + 1) / 2) := by
  have hk : S.numLogical ≠ 0 := fun e => by
    have he := distance_eq_top_iff.mpr e
    rw [hd] at he
    exact ENat.natCast_ne_top _ he
  obtain ⟨P, hp, hn, hw⟩ := exists_weight_eq_distance hk
  have hr : ¬ S.codeSpace.logicalRegions.Avoiding P.support :=
    fun h => hn ((S.avoiding_iff_no_logical _).mp h _
      (mem_normalizer_iff_toSymp.mp hp) le_rfl)
  have hm : P.support.card = d := by
    rw [hd, GenPauli.weight_eq_card_support] at hw
    exact_mod_cast hw
  let t := (d + 1) / 2
  obtain ⟨z, hz, he⟩ := (leadingRisk_le_iff (le_distance_iff.mp hd.ge)
    (show 2 * t ≤ d + 1 by unfold t; omega)).mp le_rfl
  refine (hz.region (by unfold t; omega) hr (by unfold t; omega)).trans
    (le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun U _ _ => hz.nonneg U)) he)
  exact fun U hu => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hu).2⟩

end StabCode
