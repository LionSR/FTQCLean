/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.ExRecWiring
import FTQCLean.FT.Threshold.ExRecStripContraction

/-!
# Joint fault witnesses for branching and reconverging extended rectangles

The backward scan gives every flagged vertex a pair in its actual owned
region. Requested flags can then use fixed search regions without conditioning
on other flags. The counting argument allows arbitrary correlations.
-/

open Finset

namespace ExRecWiring

variable {n : ℕ} {Edge EC Gate : Type*} [DecidableEq Edge] [DecidableEq EC] [DecidableEq Gate]
  [Fintype Edge] [Fintype EC] [Fintype Gate] (wire : Edge → Link n)

theorem owned_witness (Φ : Finset (Site Edge EC Gate n)) :
    ∃ g : Fin n → Finset (Site Edge EC Gate n),
      (∀ i ∈ bad wire Φ, g i ⊆ Φ ∩ region wire (bad wire Φ) i ∧ (g i).card = 2) ∧
      ∀ i ∈ bad wire Φ, ∀ j ∈ bad wire Φ, i ≠ j → Disjoint (g i) (g j) :=
  ExRecCounting.choose_pairs Φ (bad wire Φ) _ (fun i hi => (flag_rule wire Φ i).mp hi)
    (fun _ hi _ hj ne => regions_disjoint wire _ hi hj ne)

omit [DecidableEq Edge] [DecidableEq EC] [DecidableEq Gate] in
/-- The search may prune any set of consumers known to be flagged. Taking
`C = T` gives the joint-event bound; taking `C = ∅` gives full-rectangle pairs. -/
theorem disjoint_witness (Φ : Finset (Site Edge EC Gate n)) {T C : Finset (Fin n)}
    (requested : T ⊆ bad wire Φ) (known : C ⊆ bad wire Φ) :
    ∃ g : Fin n → Finset (Site Edge EC Gate n),
      (∀ i ∈ T, g i ∈ (region wire C i).powersetCard 2 ∧ g i ⊆ Φ) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (g i) (g j) := by
  classical
  obtain ⟨g, hg, hd⟩ := owned_witness wire Φ
  refine ⟨g, ?_, fun i hi j hj => hd i (requested hi) j (requested hj)⟩
  intro i hi
  obtain ⟨inc, size⟩ := hg i (requested hi)
  exact ⟨mem_powersetCard.mpr
    ⟨inc.trans (inter_subset_right.trans (region_antitone wire known i)), size⟩,
    inc.trans inter_subset_left⟩

omit [DecidableEq Edge] [Fintype Edge] [DecidableEq EC] [Fintype EC] [DecidableEq Gate]
  [Fintype Gate] in
theorem fault_count [Finite Edge] [Finite EC] [Finite Gate] (Φ : Finset (Site Edge EC Gate n))
    (T : Finset (Fin n)) (h : T ⊆ bad wire Φ) : 2 * T.card ≤ Φ.card := by
  classical
  let := Fintype.ofFinite Edge
  let := Fintype.ofFinite EC
  let := Fintype.ofFinite Gate
  obtain ⟨g, hg, hd⟩ := disjoint_witness wire Φ h h
  exact ExRecCounting.fault_count Φ T g (fun i hi => (mem_powersetCard.mp (hg i hi).1).2)
    (fun i hi => (hg i hi).2) (fun i hi j hj => hd i hi j hj)

theorem weighted_flags {w : Finset (Site Edge EC Gate n) → ℝ} {p : Site Edge EC Gate n → ℝ}
    (h : IsLocalStochastic w p) (T C : Finset (Fin n)) (sub : C ⊆ T) :
    ∑ Φ with T ⊆ bad wire Φ, w Φ ≤
      ∏ i ∈ T, ∑ S ∈ (region wire C i).powersetCard 2, ∏ a ∈ S, p a :=
  h.sum_le_prod_of_disjoint_witness T _ _ fun Φ hΦ =>
    disjoint_witness wire Φ hΦ (sub.trans hΦ)

theorem flag_noise {w : Finset (Site Edge EC Gate n) → ℝ} {p : Site Edge EC Gate n → ℝ}
    (h : IsLocalStochastic w p) : IsLocalStochastic (ExRecCounting.pushWeight (bad wire) w)
      (fun i => ∑ S ∈ (region wire ∅ i).powersetCard 2, ∏ a ∈ S, p a) :=
  ExRecCounting.push_noise _ h _ fun T => weighted_flags wire h T ∅ (empty_subset _)

theorem uniform_selected {w : Finset (Site Edge EC Gate n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) (T : Finset (Fin n)) :
    ∑ Φ with T ⊆ bad wire Φ, w Φ ≤
      ∏ i ∈ T, ((region (EC := EC) (Gate := Gate) wire T i).card.choose 2 : ℝ) * q ^ 2 := by
  simpa only [ExRecStrip.uniform_pairs] using weighted_flags wire h T T Subset.rfl

theorem uniform_flag_noise {w : Finset (Site Edge EC Gate n) → ℝ} {q : ℝ}
    (h : IsLocalStochastic w (fun _ => q)) :
    IsLocalStochastic (ExRecCounting.pushWeight (bad wire) w)
      (fun i => ((region (EC := EC) (Gate := Gate) wire ∅ i).card.choose 2 : ℝ) * q ^ 2) := by
  simpa only [ExRecStrip.uniform_pairs] using flag_noise wire h

end ExRecWiring
