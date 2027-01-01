/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.ExRecCounting
import FTQCLean.FT.Threshold.Reduction.ExRecStrip
import FTQCLean.FT.Threshold.Reduction.LevelReduction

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
      ∀ i ∈ bad Φ, ∀ j ∈ bad Φ, i ≠ j → Disjoint (g i) (g j) :=
  ExRecCounting.choose_pairs Φ (bad Φ) _ (fun i hi => (flag_rule Φ i).mp hi)
    (fun _ hi _ hj ne => regions_disjoint _ hi hj ne)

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
  exact ExRecCounting.fault_count Φ T g (fun i hi => (mem_powersetCard.mp (hg i hi).1).2)
    (fun i hi => (hg i hi).2) (fun i hi j hj => hd i hi j hj)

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
  fiberWeight bad w B

/-- Local-stochastic subset domination pushes forward to heterogeneous logical
rates obtained by summing products of the two physical rates in each full pair. -/
theorem flag_noise {w : Finset (Site E G n) → ℝ} {p : Site E G n → ℝ}
    (h : IsLocalStochastic w p) : IsLocalStochastic (flagWeight w)
      (fun i => ∑ S ∈ (region i false).powersetCard 2, ∏ a ∈ S, p a) := by
  apply ExRecCounting.push_noise bad h
  intro T
  apply h.sum_le_prod_of_disjoint_witness T _ _
  intro Φ hΦ
  obtain ⟨g, hg, hd⟩ := full_witness Φ
  exact ⟨g, fun i hi => hg i (hΦ hi), fun i hi j hj => hd i (hΦ hi) j (hΦ hj)⟩

theorem uniform_flag_noise {w : Finset (Site E G n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) : IsLocalStochastic (flagWeight w)
      (fun _ => ((Fintype.card E + Fintype.card G + Fintype.card E).choose 2 : ℝ) * q ^ 2) := by
  simpa only [uniform_pairs, region_card, Bool.false_eq_true, ite_false] using flag_noise h

end ExRecStrip
