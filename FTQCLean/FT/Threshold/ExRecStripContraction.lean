/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ExRecStrip
import FTQCLean.FT.Threshold.LevelReduction

/-!
# Simultaneous physical fault witnesses on a finite strip

The search family can depend on the requested subset of flags, but is fixed
before summing over physical fault paths. This gives a sharper bound inside
runs of requested flags. Full-rectangle pairs give a uniform rate for the
pushforward law and the witness field of a level reduction.
-/

open Finset

namespace ExRecStrip

variable {E G : Type*} [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G] {n : ℕ}

/-- Choose all pairs once per fault path. Each pair is inside the physical
fault set and the region retained by the actual backward scan. -/
theorem owned_witness (Φ : Finset (Site E G n)) :
    ∃ g : Fin n → Finset (Site E G n),
      (∀ i ∈ bad Φ, g i ⊆ Φ ∩ region i (nextIn (bad Φ) i) ∧ (g i).card = 2) ∧
      ∀ i ∈ bad Φ, ∀ j ∈ bad Φ, i ≠ j → Disjoint (g i) (g j) := by
  classical
  have pair (i : Fin n) (hi : i ∈ bad Φ) :
      ∃ S ⊆ Φ ∩ region i (nextIn (bad Φ) i), S.card = 2 :=
    exists_subset_card_eq ((flag_rule Φ i).mp hi)
  let g (i : Fin n) := if hi : i ∈ bad Φ then (pair i hi).choose else ∅
  have spec (i : Fin n) (hi : i ∈ bad Φ) :
      g i ⊆ Φ ∩ region i (nextIn (bad Φ) i) ∧ (g i).card = 2 := by
    simpa only [g, dite_eq_left hi] using (pair i hi).choose_spec
  exact ⟨g, spec, fun i hi j hj hne => (regions_disjoint (bad Φ) hi hj hne).mono
    ((spec i hi).1.trans inter_subset_right) ((spec j hj).1.trans inter_subset_right)⟩

/-- The same disjoint pairs lie in search regions fixed by the requested subset,
independently of all the other flags on a physical path. -/
theorem disjoint_witness (Φ : Finset (Site E G n)) (T : Finset (Fin n)) (h : T ⊆ bad Φ) :
    ∃ g : Fin n → Finset (Site E G n),
      (∀ i ∈ T, g i ∈ (region i (nextIn T i)).powersetCard 2 ∧ g i ⊆ Φ) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j) := by
  obtain ⟨g, hg, hd⟩ := owned_witness Φ
  refine ⟨g, ?_, fun i hi j hj => hd i (h hi) j (h hj)⟩
  intro i hi
  obtain ⟨inc, card⟩ := hg i (h hi)
  exact ⟨mem_powersetCard.mpr ⟨inc.trans (inter_subset_right.trans (retained_subset h i)), card⟩,
    inc.trans inter_subset_left⟩

omit [DecidableEq E] [Fintype E] [DecidableEq G] [Fintype G] in
/-- A path carrying all flags in `T` contains at least twice as many distinct faults. -/
theorem fault_count [Finite E] [Finite G] (Φ : Finset (Site E G n)) (T : Finset (Fin n))
    (h : T ⊆ bad Φ) :
    2 * T.card ≤ Φ.card := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite G
  obtain ⟨g, hg, hd⟩ := disjoint_witness Φ T h
  have pairwise : (T : Set (Fin n)).PairwiseDisjoint g := fun i hi j hj => hd i hi j hj
  calc
    2 * T.card = ∑ _i ∈ T, 2 := by simp [Nat.mul_comm]
    _ = ∑ i ∈ T, (g i).card := sum_congr rfl fun i hi => (mem_powersetCard.mp (hg i hi).1).2.symm
    _ = (T.biUnion g).card := (card_biUnion pairwise).symm
    _ ≤ Φ.card := card_le_card (biUnion_subset.mpr fun i hi => (hg i hi).2)

/-- A witness for the full set of flags, in the exact shape required by
`LevelReduction.exists_disjoint_witness`. Every physical pair is eligible. -/
theorem full_witness (Φ : Finset (Site E G n)) :
    ∃ g : Fin n → Finset (Site E G n),
      (∀ i ∈ bad Φ, g i ∈ (region i false).powersetCard 2 ∧ g i ⊆ Φ) ∧
      ∀ i ∈ bad Φ, ∀ j ∈ bad Φ, i ≠ j → Disjoint (g i) (g j) := by
  obtain ⟨g, hg, hd⟩ := disjoint_witness Φ (bad Φ) Subset.rfl
  refine ⟨g, fun i hi => ⟨?_, (hg i hi).2⟩, hd⟩
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp (hg i hi).1
  refine mem_powersetCard.mpr ⟨hs.trans ?_, hc⟩
  cases nextIn (bad Φ) i
  · exact Subset.rfl
  · exact truncated_subset i

/-- If an outcome-preserving simulation for arbitrary bad regions is supplied,
the strip provides the other fields of the project's level-reduction structure. -/
def withSimulation {Out : Type*} [Fintype Out] (N₁ : NoisyCircuit (Site E G n) Out)
    (N₀ : NoisyCircuit (Fin n) Out)
    (sim : ∀ {Φ} (r : N₁.Real Φ), ∃ s : N₀.Real (bad Φ), N₀.out s = N₁.out r) :
    LevelReduction N₁ N₀ where
  bad := bad
  malignant i := (region i false).powersetCard 2
  sim := sim
  exists_disjoint_witness := full_witness

/-- Heterogeneous physical rates, including correlations between any locations.
Only full pairs at run ends and truncated pairs at run interiors are summed. -/
theorem weighted_flags {w : Finset (Site E G n) → ℝ} {p : Site E G n → ℝ}
    (h : IsLocalStochastic w p) (T : Finset (Fin n)) :
    ∑ Φ with T ⊆ bad Φ, w Φ ≤
      ∏ i ∈ T, ∑ S ∈ (region i (nextIn T i)).powersetCard 2, ∏ a ∈ S, p a :=
  h.sum_le_prod_of_disjoint_witness T _ _ (fun Φ => disjoint_witness Φ T)

theorem uniform_pairs {A : Type*} (R : Finset A) (q : ℝ) :
    (∑ S ∈ R.powersetCard 2, ∏ _a ∈ S, q) = (R.card.choose 2 : ℝ) * q ^ 2 := by
  calc _ = ∑ _S ∈ R.powersetCard 2, q ^ 2 := by
            apply sum_congr rfl
            intro S hS
            rw [prod_const, (mem_powersetCard.mp hS).2]
       _ = _ := by simp

/-- Every selected flag contributes a quadratic factor, with the smaller search
region whenever its immediate successor is also requested. -/
theorem uniform_runs {w : Finset (Site E G n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) (T : Finset (Fin n)) :
    ∑ Φ with T ⊆ bad Φ, w Φ ≤ ∏ i ∈ T,
      ((Fintype.card E + Fintype.card G +
        (if nextIn T i then 0 else Fintype.card E)).choose 2 : ℝ) * q ^ 2 := by
  simpa only [uniform_pairs, region_card] using weighted_flags h T

/-- Law of the entire set of flags, including the empty outcome. -/
def flagWeight (w : Finset (Site E G n) → ℝ) (B : Finset (Fin n)) : ℝ :=
  ∑ Φ with bad Φ = B, w Φ

/-- Local-stochastic subset domination pushes forward to heterogeneous logical
rates obtained by summing products of the two physical rates in each full pair. -/
theorem flag_noise {w : Finset (Site E G n) → ℝ} {p : Site E G n → ℝ}
    (h : IsLocalStochastic w p) : IsLocalStochastic (flagWeight w)
      (fun i => ∑ S ∈ (region i false).powersetCard 2, ∏ a ∈ S, p a) where
  nonneg _ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := (sum_fiberwise_of_maps_to (g := bad) (fun _ _ => mem_univ _) w).trans h.sum_eq_one
  sum_superset_le T := by
    unfold flagWeight
    rw [sum_fiberwise_eq_sum_filter]
    simp only [mem_filter, mem_univ, true_and]
    apply h.sum_le_prod_of_disjoint_witness T _ _
    intro Φ hΦ
    obtain ⟨g, hg, hd⟩ := full_witness Φ
    exact ⟨g, fun i hi => hg i (hΦ hi), fun i hi j hj => hd i (hΦ hi) j (hΦ hj)⟩

theorem uniform_flag_noise {w : Finset (Site E G n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) : IsLocalStochastic (flagWeight w)
      (fun _ => ((Fintype.card E + Fintype.card G + Fintype.card E).choose 2 : ℝ) * q ^ 2) := by
  simpa only [uniform_pairs, region_card, Bool.false_eq_true, ite_false] using flag_noise h

end ExRecStrip
