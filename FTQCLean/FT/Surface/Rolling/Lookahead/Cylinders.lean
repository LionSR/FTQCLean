/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Odds
import FTQCLean.FT.Surface.Trellis.RowContrast.Avoid

/-!
# An event witnessed solely by the physical support

Use the actual event predicate. A repeated hit inside a block
does not count as an additional advancing step.
-/

open Finset SurfaceComputation SurfaceComputation.ToggleLaw

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds

variable {I J U : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Finset I) (g : U → J ↪ I) (p : ℝ)

def Event (L : Finset U) (S : Finset I) : Prop :=
  A ⊆ S ∧ ∀ j ∈ L, ∃ t, g j t ∈ S

open Classical in
noncomputable def chance {I : Type} [Fintype I] [DecidableEq I] (q : ℝ) (E : Finset I → Prop) :=
  ∑ S with E S, weight q S

omit [Fintype I] in
theorem score_event (L : Finset U) (S : Finset I) :
    score A g L S = SignedNoise.ind (Event A g L S) := by
  classical
  unfold score
  by_cases h : Event A g L S
  · rw [SignedNoise.ind_true h, ite_eq_left h.1, mul_one]
    refine prod_eq_one fun j hj => ite_eq_right ?_
    obtain ⟨t,ht⟩ := h.2 j hj
    exact ne_empty_of_mem (show t ∈ restrict (g j) S from mem_filter.mpr ⟨mem_univ _,ht⟩)
  rw [SignedNoise.ind_false h]
  by_cases a : A ⊆ S
  · obtain ⟨j,hj⟩ := not_forall.mp (fun v => h ⟨a,v⟩)
    obtain ⟨i,u⟩ := not_imp.mp hj
    have e : restrict (g j) S = ∅ := by
      ext t
      exact iff_of_false (fun v => u ⟨t,(mem_filter.mp v).2⟩) (notMem_empty _)
    rw [prod_eq_zero i (show hit (restrict (g j) S) = 0 from ite_eq_left e), zero_mul]
  rw [ite_eq_right a, mul_zero]

omit [DecidableEq J] in
theorem chance_eq (L : Finset U) (fixed : ∀ i, Disjoint (region (g i)) A)
    (sep : ∀ i j, i ≠ j → Disjoint (region (g i)) (region (g j))) :
    chance p (Event A g L) = (1 - (1 - p) ^ Fintype.card J) ^ L.card * p ^ A.card := by
  classical
  rw [← factor A g p L fixed sep, chance, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [score_event]
  by_cases a : Event A g L S
  · rw [SignedNoise.ind_true a, ite_eq_left a, mul_one]
  rw [SignedNoise.ind_false a, ite_eq_right a, mul_zero]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Odds
