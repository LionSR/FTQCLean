/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CorrelatedFactoryReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local-stochastic reduction with bounded witness overlap

A witness tuple charges a physical location only once in the original
fault law. When that location can be reused, distribute an enlarged rate
over its occurrences, instead of multiplying the original rates as if
the witness sets were disjoint. The budget permits heterogeneous reuse
and applies to a single global law with arbitrary shared records.
-/

open Finset

namespace FTQCLean.WitnessOverlap

variable {Loc K : Type*} [DecidableEq Loc]

/-- Number of selected witnesses containing a physical location. -/
def multiplicity (T : Finset K) (S : (i : K) → i ∈ T → Finset Loc) (l : Loc) : ℕ :=
  (T.attach.filter fun i => l ∈ S i.val i.property).card

/-- Rearrange the witness product into one factor per physical site,
raised to its actual multiplicity. -/
theorem prod_witness_eq_prod_powers [Fintype Loc] (T : Finset K)
    (S : (i : K) → i ∈ T → Finset Loc) (q : Loc → ℝ) :
    (∏ i ∈ T.attach, ∏ l ∈ S i.val i.property, q l) =
      ∏ l, q l ^ multiplicity T S l := by
  classical
  calc (∏ i ∈ T.attach, ∏ l ∈ S i.val i.property, q l)
      = ∏ i ∈ T.attach, ∏ l : Loc, if l ∈ S i.val i.property then q l else 1 := by
        apply prod_congr rfl
        intro i _
        rw [← prod_filter]
        simp
    _ = ∏ l : Loc, ∏ i ∈ T.attach, if l ∈ S i.val i.property then q l else 1 := prod_comm
    _ = _ := by
      apply prod_congr rfl
      intro l _
      rw [← prod_filter, prod_const]
      rfl

/-- A tuple in which each physical site appears at most `degree l`
times admits the product upper bound with inflated rates `q`.
The physical rate `p l` is charged exactly once on the union. -/
theorem union_weight_le [Finite Loc] (T : Finset K)
    (S : (i : K) → i ∈ T → Finset Loc) (p q : Loc → ℝ) (degree : Loc → ℕ)
    (hp : ∀ l, 0 ≤ p l) (hq : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (hdom : ∀ l, p l ≤ q l ^ degree l)
    (hdegree : ∀ l, multiplicity T S l ≤ degree l) :
    (∏ l ∈ T.attach.biUnion (fun i => S i.val i.property), p l) ≤
      ∏ i ∈ T.attach, ∏ l ∈ S i.val i.property, q l := by
  classical
  let : Fintype Loc := Fintype.ofFinite Loc
  rw [prod_witness_eq_prod_powers]
  let U := T.attach.biUnion (fun i => S i.val i.property)
  have he : (univ.filter fun l => l ∈ U) = U := by
    ext l
    exact mem_filter.trans (and_iff_right (mem_univ l))
  change (∏ l ∈ U, p l) ≤ _
  rw [← he, prod_filter]
  apply prod_le_prod₀ (fun l _ => by split_ifs; exacts [hp l, zero_le_one])
  intro l _
  by_cases hl : l ∈ T.attach.biUnion (fun i => S i.val i.property)
  · rw [ite_eq_left hl]
    exact (hdom l).trans (pow_le_pow_of_le_one (hq l) (hq1 l) (hdegree l))
  · rw [ite_eq_right hl]
    have hz : (T.attach.filter fun i => l ∈ S i.val i.property) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hit, hil⟩ := mem_filter.mp hi
      exact hl (mem_biUnion.mpr ⟨i, hit, hil⟩)
    simp [multiplicity, hz]

/-- A deterministic overlap bound for regions implies the same bound
for any tuple of witnesses contained in those regions. -/
theorem multiplicity_le_regions (T : Finset K)
    (S : (i : K) → i ∈ T → Finset Loc) (region : K → Finset Loc)
    (hfit : ∀ i hi, S i hi ⊆ region i) (l : Loc) :
    multiplicity T S l ≤ (T.filter fun i => l ∈ region i).card := by
  classical
  unfold multiplicity
  calc (T.attach.filter fun i => l ∈ S i.val i.property).card
      ≤ (T.attach.filter fun i => l ∈ region i.val).card :=
        card_le_card (fun i hi => mem_filter.mpr
          ⟨(mem_filter.mp hi).1, hfit i.val i.property (mem_filter.mp hi).2⟩)
    _ = _ := by
      have hh : (T.attach.filter fun i => l ∈ region i.val).map
          ⟨Subtype.val, Subtype.val_injective⟩ = T.filter (fun i => l ∈ region i) := by
        ext i
        simp only [mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.property, hj⟩
        · rintro ⟨hi, hli⟩
          exact ⟨⟨i, hi⟩, hli, rfl⟩
      rw [← hh, card_map]

end FTQCLean.WitnessOverlap

namespace FTQCLean.FaultRecordLaw

variable {Loc Ω K : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable (a : FaultRecordLaw Loc Ω)

/-- Sum witness weights at the enlarged single-occurrence physical
rates. No probability normalization on the witness family is required. -/
def enlargedBudget (q : Loc → ℝ) (W : Finset (Finset Loc)) : ℝ :=
  ∑ S ∈ W, ∏ l ∈ S, q l

/-- Bound joint record events by choosing witnesses at the same
positive-mass physical branch, allowing bounded rather than zero
overlap. The selected witnesses, not the entire families, need
satisfy the overlap bound. -/
theorem eventMass_le_boundedOverlap (T : Finset K) (W : K → Finset (Finset Loc))
    (q : Loc → ℝ) (degree : Loc → ℕ)
    (hq : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (hdom : ∀ l, a.rates l ≤ q l ^ degree l) (E : Ω → Prop)
    (hw : ∀ F o, 0 < a.joint F o → E o →
      ∃ S : (i : K) → i ∈ T → Finset Loc,
        (∀ i hi, S i hi ∈ W i ∧ S i hi ⊆ F) ∧
        ∀ l, WitnessOverlap.multiplicity T S l ≤ degree l) :
    a.eventMass E ≤ ∏ i ∈ T, enlargedBudget q (W i) := by
  classical
  let good := (T.pi W).filter fun S => ∀ l, WitnessOverlap.multiplicity T S l ≤ degree l
  let U := fun S : (i : K) → i ∈ T → Finset Loc => T.attach.biUnion fun i => S i.val i.property
  have he : a.eventMass E ≤ a.budget (good.image U) := by
    apply a.eventMass_le_budget
    intro F o ho hE
    obtain ⟨S, hS, hdeg⟩ := hw F o ho hE
    refine ⟨U S, mem_image.mpr ⟨S, ?_, rfl⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_pi.mpr fun i hi => (hS i hi).1, hdeg⟩
    intro l hl
    obtain ⟨i, _, hil⟩ := mem_biUnion.mp hl
    exact (hS i.val i.property).2 hil
  refine he.trans ?_
  simp only [budget, enlargedBudget]
  rw [prod_sum]
  refine (sum_image_le_sum_of_nonneg _ _ (fun S => ∏ l ∈ S, a.rates l)
    (fun S => prod_nonneg fun l _ => a.stochastic.rate_nonneg l)).trans ?_
  calc ∑ S ∈ good, ∏ l ∈ U S, a.rates l
      ≤ ∑ S ∈ good, ∏ i ∈ T.attach, ∏ l ∈ S i.val i.property, q l :=
        sum_le_sum fun S hS => WitnessOverlap.union_weight_le T S a.rates q degree
          a.stochastic.rate_nonneg hq hq1 hdom (mem_filter.mp hS).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
      prod_nonneg fun i _ => prod_nonneg fun l _ => hq l

variable [Fintype K] [DecidableEq K]

/-- Turn bounded reuse of physical witnesses into a joint coarse law.
The witness selection is allowed to depend on the queried coarse subset
as well as on the physical fault set and the record. -/
theorem coarseWeight_boundedOverlap (mark : Ω → Finset K) (W : K → Finset (Finset Loc))
    (q : Loc → ℝ) (degree : Loc → ℕ)
    (hq : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (hdom : ∀ l, a.rates l ≤ q l ^ degree l)
    (hw : ∀ F o, 0 < a.joint F o → ∀ T : Finset K, T ⊆ mark o →
      ∃ S : (i : K) → i ∈ T → Finset Loc,
        (∀ i hi, S i hi ∈ W i ∧ S i hi ⊆ F) ∧
        ∀ l, WitnessOverlap.multiplicity T S l ≤ degree l) :
    IsLocalStochastic (a.coarseWeight mark) (fun i => enlargedBudget q (W i)) where
  nonneg := a.coarseWeight_nonneg mark
  sum_eq_one := by
    have hh := a.sum_coarseWeight_filter mark (fun _ => True)
    simpa [eventMass] using hh.trans (by simpa [eventMass] using a.stochastic.sum_eq_one)
  sum_superset_le T := by
    rw [a.sum_coarseWeight_filter]
    exact a.eventMass_le_boundedOverlap T W q degree hq hq1 hdom _ (fun F o ho hT => hw F o ho T hT)

/-- A bound on the number of regions sharing each physical location is
sufficient, without constructing a new tuple packing argument. -/
theorem coarseWeight_regionDegree (mark : Ω → Finset K) (region : K → Finset Loc)
    (W : K → Finset (Finset Loc)) (q : Loc → ℝ) (degree : Loc → ℕ)
    (hq : ∀ l, 0 ≤ q l) (hq1 : ∀ l, q l ≤ 1)
    (hdom : ∀ l, a.rates l ≤ q l ^ degree l)
    (hfit : ∀ i S, S ∈ W i → S ⊆ region i)
    (hdegree : ∀ l, (univ.filter fun i => l ∈ region i).card ≤ degree l)
    (hw : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark o, ∃ S ∈ W i, S ⊆ F) :
    IsLocalStochastic (a.coarseWeight mark) (fun i => enlargedBudget q (W i)) := by
  apply a.coarseWeight_boundedOverlap mark W q degree hq hq1 hdom
  intro F o ho T hT
  choose S hS using fun i hi => hw F o ho i (hT hi)
  refine ⟨S, hS, fun l => ?_⟩
  apply (WitnessOverlap.multiplicity_le_regions T S region
    (fun i hi => hfit i _ (hS i hi).1) l).trans
  exact (card_le_card (filter_subset_filter (fun i => l ∈ region i) (subset_univ T))).trans
    (hdegree l)

end FTQCLean.FaultRecordLaw

namespace IsLocalStochastic

open FTQCLean

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
variable {w : Finset Loc → ℝ} {p : Loc → ℝ}

/-- Cap the produced rates above by one. In a joint test drop the
coordinates with rate above one; this gives a larger event with
the identical capped product. -/
theorem cap_rates (h : IsLocalStochastic w p) :
    IsLocalStochastic w (fun l => min (p l) 1) where
  nonneg := h.nonneg
  sum_eq_one := h.sum_eq_one
  sum_superset_le S := by
    classical
    let T := S.filter fun l => p l ≤ 1
    have hsub : T ⊆ S := filter_subset _ _
    calc ∑ Φ with S ⊆ Φ, w Φ ≤ ∑ Φ with T ⊆ Φ, w Φ := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro Φ hΦ
              exact mem_filter.mpr ⟨mem_univ _, hsub.trans (mem_filter.mp hΦ).2⟩
            · exact fun Φ _ _ => h.nonneg Φ
      _ ≤ ∏ l ∈ T, p l := h.sum_superset_le T
      _ = ∏ l ∈ S, min (p l) 1 := by
        dsimp only [T]
        rw [prod_filter]
        apply prod_congr rfl
        intro l _
        by_cases hl : p l ≤ 1
        · rw [ite_eq_left hl, min_eq_left hl]
        · rw [ite_eq_right hl, min_eq_right (le_of_not_ge hl)]

end IsLocalStochastic

namespace FTQCLean.FaultRecordLaw

variable {Loc Ω K : Type*} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
variable [Fintype K] [DecidableEq K]
variable (a : FaultRecordLaw Loc Ω)

/-- Per-site roots give the canonical overlap penalty when the rates
are in the unit interval. The output rates may be capped at one. -/
theorem coarseWeight_regionDegree_roots (mark : Ω → Finset K) (region : K → Finset Loc)
    (W : K → Finset (Finset Loc)) (degree : Loc → ℕ)
    (hdeg0 : ∀ l, 1 ≤ degree l) (hp1 : ∀ l, a.rates l ≤ 1)
    (hfit : ∀ i S, S ∈ W i → S ⊆ region i)
    (hdegree : ∀ l, (univ.filter fun i => l ∈ region i).card ≤ degree l)
    (hw : ∀ F o, 0 < a.joint F o → ∀ i ∈ mark o, ∃ S ∈ W i, S ⊆ F) :
    IsLocalStochastic (a.coarseWeight mark)
      (fun i => min (enlargedBudget (fun l => a.rates l ^ ((degree l : ℝ)⁻¹)) (W i)) 1) := by
  let q := fun l => a.rates l ^ ((degree l : ℝ)⁻¹)
  have hq l : 0 ≤ q l := Real.rpow_nonneg (a.stochastic.rate_nonneg l) _
  have hq1 l : q l ≤ 1 :=
    Real.rpow_le_one (a.stochastic.rate_nonneg l) (hp1 l) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hs l : a.rates l ≤ q l ^ degree l := by
    have hn : (degree l : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hdeg0 l))
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (a.stochastic.rate_nonneg l), inv_mul_cancel₀ hn,
      Real.rpow_one]
  exact (a.coarseWeight_regionDegree mark region W q degree hq hq1 hs hfit hdegree hw).cap_rates

end FTQCLean.FaultRecordLaw

namespace FTQCLean.WitnessOverlap

/-- Two physical sites share the same two-fault event. The two
coarse sites reuse the exact same pair as their only witness. -/
private def sharedPairWeight (p : ℝ) (F : Finset (Fin 2)) : ℝ :=
  (if F = univ then p ^ 2 else 0) + (if F = ∅ then 1 - p ^ 2 else 0)

private theorem sharedPair_inclusion (p : ℝ) (S : Finset (Fin 2)) :
    (∑ F with S ⊆ F, sharedPairWeight p F) = if S = ∅ then 1 else p ^ 2 := by
  classical
  by_cases h : S = ∅
  · subst S
    simp [sharedPairWeight, sum_add_distrib]
  · have hs : ¬ S ⊆ ∅ := by simpa using h
    simp [sharedPairWeight, sum_add_distrib, h, hs]

private theorem sharedPair_localStochastic {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (sharedPairWeight p) (fun _ => p) where
  nonneg F := by
    have h : p ^ 2 ≤ 1 := pow_le_one₀ hp hp1
    unfold sharedPairWeight
    split_ifs <;> positivity
  sum_eq_one := by simpa using sharedPair_inclusion p ∅
  sum_superset_le S := by
    rw [sharedPair_inclusion, prod_const]
    by_cases h : S = ∅
    · simp [h]
    · rw [ite_eq_right h]
      have hS : S.card ≤ 2 := by simpa using (card_le_univ S)
      exact pow_le_pow_of_le_one hp hp1 hS

/-- A sharp failure of quadratic coarse scaling with two shared locations.
The physical law is local-stochastic at rate `p`, and both coarse
marginals are exactly `p^2`. Yet any common coarse rate for the same
two marked locations must be at least `p`. -/
theorem shared_pair_forces_linear_rate {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ w : Finset (Fin 2) → ℝ, IsLocalStochastic w (fun _ => p) ∧
      (∀ i : Fin 2, (∑ F with i ∈ F, w F) = p ^ 2) ∧
      ∀ r : ℝ, IsLocalStochastic w (fun _ => r) → p ≤ r := by
  classical
  refine ⟨sharedPairWeight p, sharedPair_localStochastic hp hp1, ?_, ?_⟩
  · intro i
    simpa using sharedPair_inclusion p {i}
  · intro r hr
    have h := hr.sum_superset_le univ
    have hne : (univ : Finset (Fin 2)) ≠ ∅ :=
      univ_nonempty.ne_empty
    rw [sharedPair_inclusion, ite_eq_right hne, prod_const, card_univ, Fintype.card_fin] at h
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (hr.rate_nonneg 0) h

end FTQCLean.WitnessOverlap
