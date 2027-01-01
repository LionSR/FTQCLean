/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.WordProduct

/-!
# Exact probability of hitting each scheduled block

Require a fixed set of faults and one or more additional hits in
each of several pairwise disjoint sets. Refresh the support on
one set at a time. The evidence outside the set stays fixed.
-/

open Finset SurfaceComputation SurfaceComputation.ToggleLaw

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Finset I) (g : U → J ↪ I) (p : ℝ)

noncomputable def hit (R : Finset J) : ℝ := if R = ∅ then 0 else 1

theorem mean (J : Type) [Fintype J] [DecidableEq J] :
    ∑ R : Finset J, weight p R * hit R = 1 - (1 - p) ^ Fintype.card J := by
  have h (R : Finset J) : hit R = 1 - (if R = ∅ then 1 else 0) := by
    by_cases a : R = ∅ <;> simp [hit, a]
  simp_rw [h, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib]
  rw [sum_ite_eq', ite_eq_left (mem_univ _),
    show ∑ R : Finset J, weight p R = 1 from sum_faultWeight _]
  simp [weight, faultWeight]

noncomputable def score (L : Finset U) (S : Finset I) :=
  (∏ j ∈ L, hit (restrict (g j) S)) * (if A ⊆ S then 1 else 0)

omit [Fintype I] [DecidableEq J] in
theorem stable (i : U) (sep : Disjoint (region (g i)) A) (S : Finset I) (R : Finset J) :
    A ⊆ replace (g i) S R ↔ A ⊆ S := by
  have h {a} (ha : a ∈ A) : a ∈ replace (g i) S R ↔ a ∈ S :=
    ToggleLaw.off _ _ _ (disjoint_right.mp sep ha)
  exact ⟨fun u _ ha => (h ha).mp (u ha), fun u _ ha => (h ha).mpr (u ha)⟩

theorem factor (L : Finset U) (fixed : ∀ i, Disjoint (region (g i)) A)
    (sep : ∀ i j, i ≠ j → Disjoint (region (g i)) (region (g j))) :
    ∑ S, weight p S * score A g L S =
      (1 - (1 - p) ^ Fintype.card J) ^ L.card * p ^ A.card := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp only [score, prod_empty, one_mul, mul_ite, mul_one, mul_zero, card_empty,
      pow_zero, weight, ← sum_filter, sum_faultWeight_superset, prod_const]
  | @insert i L hi ih =>
    have e (S : Finset I) :
        refresh (g i) p (score A g (insert i L)) S =
          (1 - (1 - p) ^ Fintype.card J) * score A g L S := by
      rw [refresh, ← mean p J, sum_mul]
      refine sum_congr rfl fun R _ => ?_
      simp only [score, prod_insert hi, read_back, stable A g i (fixed i), mul_assoc]
      have f : (∏ j ∈ L, hit (restrict (g j) (replace (g i) S R))) =
          ∏ j ∈ L, hit (restrict (g j) S) :=
        prod_congr rfl fun j hj => congrArg hit
          (untouched g i j (sep i j (fun a => hi (a.symm ▸ hj))) S R)
      rw [f]
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc, ← ToggleLaw.stationary (g i)]
    simp_rw [e, mul_left_comm (weight p _) (1 - (1 - p) ^ Fintype.card J), ← mul_sum, ih]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds
