/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundOverlap
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Disjoint fault witnesses for adjacent three-round Steane Hadamards

Classify the successor first. A bad successor owns the middle EC exclusively.
The predecessor retains its full support when the successor is good. An individual
bad predecessor can therefore have a witness in the shared block. Joint bad flags
must instead have witnesses in disjoint regions. Faults at different locations may be correlated.
-/

open Finset Steane713.Ancilla

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard

instance : DecidableEq PairSite := by
  letI : DecidableEq ArmSite := inferInstance
  letI : DecidableEq RightSite := inferInstance
  exact inferInstanceAs (DecidableEq (ArmSite ⊕ RightSite))

def outerLeft : Finset PairSite := univ.map Function.Embedding.inl
def fullRight : Finset PairSite := univ.map Function.Embedding.inr
def sharedAt : Address ↪ PairSite :=
  (Function.Embedding.inl : Address ↪ RightSite).trans Function.Embedding.inr
def middleEC : Finset PairSite := univ.map sharedAt
def fullLeft : Finset PairSite := outerLeft ∪ middleEC

theorem middle_in_right : middleEC ⊆ fullRight := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact mem_map.mpr ⟨Sum.inl j, mem_univ _, rfl⟩

theorem partition : Disjoint outerLeft fullRight ∧ outerLeft ∪ fullRight = univ := by
  refine ⟨Finset.disjoint_map_inl_map_inr _ _, ?_⟩
  ext i
  cases i <;> simp [outerLeft, fullRight]

theorem full_intersection : fullLeft ∩ fullRight = middleEC := by
  rw [fullLeft, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp partition.1,
    inter_eq_left.mpr middle_in_right, empty_union]

theorem physical_sizes : outerLeft.card = 4159 ∧ middleEC.card = 4152 ∧
    fullLeft.card = 8311 ∧ fullRight.card = 8311 ∧ Fintype.card PairSite = 12470 := by
  have h : Disjoint outerLeft middleEC := partition.1.mono_right middle_in_right
  have hl : fullLeft.card = outerLeft.card + middleEC.card := card_union_of_disjoint h
  simp [hl, outerLeft, middleEC, fullRight,
    ArmSite, RightSite, PairSite, Fintype.card_sum, ThreeRound.location_count.1]

def overloaded (Φ R : Finset PairSite) : Prop := 2 ≤ (Φ ∩ R).card

instance (Φ R : Finset PairSite) : Decidable (overloaded Φ R) :=
  inferInstanceAs (Decidable (2 ≤ (Φ ∩ R).card))

def retained (Φ : Finset PairSite) : Bool → Finset PairSite
  | false => if overloaded Φ fullRight then outerLeft else fullLeft
  | true => fullRight

def bad (Φ : Finset PairSite) : Finset Bool := univ.filter fun b => overloaded Φ (retained Φ b)

@[simp] theorem mem_bad (Φ : Finset PairSite) (b : Bool) :
    b ∈ bad Φ ↔ overloaded Φ (retained Φ b) := by simp [bad]

/-- Safe physical search regions for a requested collection of simultaneous flags.
For a left singleton the shared block is eligible; for both flags it belongs to the right. -/
def witnessRegion (T : Finset Bool) : Bool → Finset PairSite
  | false => if true ∈ T then outerLeft else fullLeft
  | true => fullRight

private theorem retained_subset {T : Finset Bool} {Φ : Finset PairSite} (h : T ⊆ bad Φ)
    (b : Bool) : retained Φ b ⊆ witnessRegion T b := by
  cases b with
  | true => exact Subset.rfl
  | false =>
    by_cases hr : true ∈ T
    · have hb : overloaded Φ fullRight := (mem_bad Φ true).mp (h hr)
      simp [retained, witnessRegion, hr, hb]
    · simp only [retained, witnessRegion, hr, ↓reduceIte]
      split
      · exact subset_union_left (s₁ := outerLeft) (s₂ := middleEC)
      · exact Subset.rfl

private theorem regions_disjoint (T : Finset Bool) {b c : Bool} (hb : b ∈ T) (hc : c ∈ T)
    (hne : b ≠ c) : Disjoint (witnessRegion T b) (witnessRegion T c) := by
  cases b <;> cases c <;> simp_all [witnessRegion, partition.1, partition.1.symm]

/-- Joint witness in the form required by level reduction. Each flagged region
contributes two actual faulty addresses. Different requested flags use disjoint pairs. -/
theorem disjoint_witness (Φ : Finset PairSite) (T : Finset Bool) (h : T ⊆ bad Φ) :
    ∃ g : Bool → Finset PairSite,
      (∀ b ∈ T, g b ∈ (witnessRegion T b).powersetCard 2 ∧ g b ⊆ Φ) ∧
      ∀ b ∈ T, ∀ c ∈ T, b ≠ c → Disjoint (g b) (g c) := by
  classical
  have pair (b : Bool) (hb : b ∈ T) :
      ∃ S ⊆ Φ ∩ retained Φ b, S.card = 2 :=
    exists_subset_card_eq ((mem_bad Φ b).mp (h hb))
  let g (b : Bool) := if hb : b ∈ T then (pair b hb).choose else ∅
  have spec (b : Bool) (hb : b ∈ T) : g b ⊆ Φ ∩ retained Φ b ∧ (g b).card = 2 := by
    simpa [g, hb] using (pair b hb).choose_spec
  have region (b : Bool) (hb : b ∈ T) : g b ⊆ witnessRegion T b :=
    (spec b hb).1.trans (inter_subset_right.trans (retained_subset h b))
  exact ⟨g,fun b hb => ⟨mem_powersetCard.mpr ⟨region b hb, (spec b hb).2⟩,
    (spec b hb).1.trans inter_subset_left⟩, fun b hb c hc hn =>
      (regions_disjoint T hb hc hn).mono (region b hb) (region c hc)⟩

/-- Location-dependent rate bound, summing only over actual physical pairs. -/
theorem weighted_flags {w : Finset PairSite → ℝ} {p : PairSite → ℝ}
    (h : IsLocalStochastic w p) (T : Finset Bool) :
    ∑ Φ with T ⊆ bad Φ, w Φ ≤
      ∏ b ∈ T, ∑ S ∈ (witnessRegion T b).powersetCard 2, ∏ i ∈ S, p i :=
  h.sum_le_prod_of_disjoint_witness T _ _ (fun Φ => disjoint_witness Φ T)

private theorem uniform_pairs (R : Finset PairSite) (q : ℝ) :
    (∑ S ∈ R.powersetCard 2, ∏ _i ∈ S, q) = (R.card.choose 2 : ℝ) * q^2 := by
  calc _ = ∑ _S ∈ R.powersetCard 2, q^2 := by
            apply sum_congr rfl
            intro S hS
            rw [prod_const, (mem_powersetCard.mp hS).2]
       _ = _ := by simp

/-- The right-to-left rule gives the sharper fourth-order constant for two flags. -/
theorem both_bad_probability {w : Finset PairSite → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    ∑ Φ with (univ : Finset Bool) ⊆ bad Φ, w Φ ≤
      ((4159 : ℕ).choose 2 : ℝ) * ((8311 : ℕ).choose 2 : ℝ) * q^4 := by
  refine (weighted_flags h univ).trans_eq ?_
  simp only [Fintype.prod_bool, uniform_pairs, witnessRegion, mem_univ, ↓reduceIte,
    physical_sizes.1, physical_sizes.2.2.2.1]
  ring

/-- Probability law of the two classified flags. -/
def flagWeight (w : Finset PairSite → ℝ) (B : Finset Bool) := ∑ Φ with bad Φ = B, w Φ

/-- The physical joint-witness theorem yields a local-stochastic law on subsets of
the two simulated locations, including singletons and the normalization constraint. -/
theorem flag_noise {w : Finset PairSite → ℝ} {q : ℝ} (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (flagWeight w) (fun _ => ((8311 : ℕ).choose 2 : ℝ) * q^2) where
  nonneg B := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := (sum_fiberwise_of_maps_to (g := bad) (fun _ _ => mem_univ _) w).trans h.sum_eq_one
  sum_superset_le T := by
    unfold flagWeight
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, mem_univ, true_and]
    refine (weighted_flags h T).trans ?_
    simp_rw [uniform_pairs]
    apply prod_le_prod₀
    · intro _ _; positivity
    · intro b _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg q)
      exact_mod_cast Nat.choose_le_choose 2 (show (witnessRegion T b).card ≤ 8311 by
        cases b <;> simp only [witnessRegion]
        · split <;> simp [physical_sizes]
        · exact physical_sizes.2.2.2.1.le)

/-- Two distinct faults inside the shared EC overload both original full supports.
Truncation assigns only the right flag. -/
theorem two_shared_faults (i j : Address) (hne : i ≠ j) :
    let Φ := {sharedAt i, sharedAt j}
    overloaded Φ fullLeft ∧ overloaded Φ fullRight ∧ bad Φ = {true} := by
  let Φ : Finset PairSite := {sharedAt i, sharedAt j}
  have inMiddle (a : Address) : sharedAt a ∈ middleEC := mem_map.mpr ⟨a, mem_univ _, rfl⟩
  have hs : Φ ⊆ middleEC := by
    exact insert_subset (inMiddle i) (singleton_subset_iff.mpr (inMiddle j))
  have hr := hs.trans middle_in_right
  have hl : Φ ⊆ fullLeft := hs.trans subset_union_right
  have hc : Φ.card = 2 := by simp [Φ, hne]
  have over {R} (hr' : Φ ⊆ R) : overloaded Φ R := by simp [overloaded, inter_eq_left.mpr hr', hc]
  have empty : Φ ∩ outerLeft = ∅ := disjoint_iff_inter_eq_empty.mp (partition.1.symm.mono_left hr)
  refine ⟨over hl, over hr, ?_⟩
  ext b
  cases b <;> simp [mem_bad, retained, over hr, show ¬ overloaded Φ outerLeft by
    simp [overloaded, empty], Φ]

end Steane713.Syndrome.Layout.ThreeRound.Hadamard
