/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Majority

/-!
# Bounded replication of local stochastic faults

Each output event requires a source from a known list. A source `x` can
serve at most `k x` outputs. If its rate is bounded by `r x ^ k x`, charge
`r x` to each occurrence in a choice of witnesses. This extends the
one-source-per-output argument to overlapping checks of different degrees.
-/

open Finset

namespace IsLocalStochastic

variable {X Y Ω : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ω]

omit [Fintype X] [DecidableEq Y] in
private theorem prod_image_le {p r : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hr : ∀ x, 0 ≤ r x)
    (hr' : ∀ x, r x ≤ 1) (k : X → ℕ) (rate : ∀ x, p x ≤ r x ^ k x)
    (src : Y → Finset X) (cap : ∀ x, (univ.filter fun y => x ∈ src y).card ≤ k x)
    (S : Finset Y) (f : S → X) (hf : ∀ i, f i ∈ src i.val) :
    ∏ x ∈ univ.image f, p x ≤ ∏ i, r (f i) := by
  rw [← prod_fiberwise_of_maps_to' (s := univ) (t := univ.image f)
    (g := f) (fun i hi => mem_image_of_mem _ hi)]
  refine prod_le_prod₀ (fun x _ => hp x) fun x _ => ?_
  rw [prod_const]
  refine (rate x).trans (pow_le_pow_of_le_one (hr x) (hr' x) ?_)
  refine le_trans ?_ (cap x)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2 ▸ hf i⟩

/-- **Variable replication bound.** Only the number of outputs a particular
source can affect enters its own root loss in the rate. No independence
and no fixed choice of witnesses are required. -/
theorem fiberWeight_of_replication {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {A : Ω → Finset X}
    {p : X → ℝ} (noise : IsLocalStochastic (fiberWeight A w) p)
    (B : Ω → Finset Y) (src : Y → Finset X)
    (cause : ∀ ω y, y ∈ B ω → ∃ x ∈ src y, x ∈ A ω)
    (k : X → ℕ) (cap : ∀ x, (univ.filter fun y => x ∈ src y).card ≤ k x)
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x) (hr' : ∀ x, r x ≤ 1) (rate : ∀ x, p x ≤ r x ^ k x) :
    IsLocalStochastic (fiberWeight B w) (fun y => ∑ x ∈ src y, r x) where
  nonneg _ := sum_nonneg fun ω _ => hw ω
  sum_eq_one := by
    rw [sum_fiberWeight, ← noise.sum_eq_one, sum_fiberWeight]
  sum_superset_le S := by
    classical
    let choices := Fintype.piFinset fun i : S => src i.val
    have cover : (univ.filter fun ω => S ⊆ B ω) ⊆
        choices.biUnion (fun f => univ.filter fun ω => univ.image f ⊆ A ω) := by
      intro ω hω
      choose f hf hmem using fun i : S => cause ω i.val ((mem_filter.mp hω).2 i.property)
      exact mem_biUnion.mpr ⟨f, Fintype.mem_piFinset.mpr hf,
        mem_filter.mpr ⟨mem_univ _, image_subset_iff.mpr fun i _ => hmem i⟩⟩
    rw [sum_fiberWeight_filter, ← prod_attach, show S.attach = univ from rfl, prod_univ_sum]
    refine (sum_le_sum_of_subset_of_nonneg cover (fun ω _ _ => hw ω)).trans
      ((sum_biUnion_le_sum_of_nonneg _ _ _ hw).trans (sum_le_sum fun f hf => ?_))
    have h := noise.sum_superset_le (univ.image f)
    rw [sum_fiberWeight_filter] at h
    exact h.trans (prod_image_le noise.rate_nonneg hr hr' k rate src cap S f
      (Fintype.mem_piFinset.mp hf))

end IsLocalStochastic
