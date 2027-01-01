/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.Basis

/-!
# A rank lower bound for restricted single-check syndromes

Choose a marked anchor position and take the unique solution of
each unit syndrome vanishing there. On any remaining positions,
the solution columns span the entire space of colorings. Repeated
columns and the zero column therefore leave at least one distinct
nontrivial cut per non-anchor position.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

theorem normalized_inverse (k : RepBasis K) (a : Fin (m + 1)) :
    ∃ X : Matrix (Fin (m + 1)) (Fin m) F2, K * X = 1 ∧ ∀ s, X a s = 0 := by
  have hs : Function.Surjective K.mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by rw [k.rank, Fintype.card_fin])
  have hu : K *ᵥ 1 = 0 :=
    (repetition_kernel (Eq.trans k (ofCheck_openRepCheck_eq_span m)) _).mpr (.inr rfl)
  have hl (s : Fin m) : ∃ x, K *ᵥ x = Pi.single s 1 ∧ x a = 0 := by
    obtain ⟨x, hx⟩ := hs (Pi.single s 1)
    rcases F2.eq_zero_or_eq_one (x a) with hh | hh
    · exact ⟨x, hx, hh⟩
    · exact ⟨x + 1, by rw [mulVec_add, hx, hu, add_zero],
        by rw [Pi.add_apply, hh, Pi.one_apply, F2.add_self]⟩
  choose x hx ha using hl
  refine ⟨Matrix.of (fun j s => x s j), ?_, ha⟩
  ext i s
  change (K *ᵥ x s) i = _
  rw [hx, Pi.single_apply, Matrix.one_apply]

variable {X : Matrix (Fin (m + 1)) (Fin m) F2} {a : Fin (m + 1)}

theorem normalized_solve (k : RepBasis K) (hx : K * X = 1) (ha : ∀ s, X a s = 0)
    {v : Fin (m + 1) → F2} (hv : v a = 0) : X *ᵥ K *ᵥ v = v := by
  have hk : K *ᵥ (X *ᵥ K *ᵥ v - v) = 0 := by
    rw [mulVec_sub, mulVec_mulVec (K *ᵥ v) K X, hx, one_mulVec, sub_self]
  rcases (repetition_kernel (Eq.trans k (ofCheck_openRepCheck_eq_span m)) _).mp hk with h | h
  · exact sub_eq_zero.mp h
  · have h' := congrFun h a
    have hz : (X *ᵥ K *ᵥ v) a = 0 := by
      change ∑ i : Fin m, X a i * (K *ᵥ v) i = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      exact mul_eq_zero_of_left (ha i) ((K *ᵥ v) i)
    rw [Pi.sub_apply, hz, hv, sub_zero, Pi.one_apply] at h'
    exact (zero_ne_one h').elim

theorem restricted_surjective (k : RepBasis K) (hx : K * X = 1) (ha : ∀ s, X a s = 0)
    {D : Finset (Fin (m + 1))} (hd : a ∉ D) :
    Function.Surjective (X.submatrix (fun i : D => i.val) id).mulVec := by
  intro f
  let v (j : Fin (m + 1)) := if h : j ∈ D then f ⟨j, h⟩ else 0
  have hv : v a = 0 := by simp [v, hd]
  refine ⟨K *ᵥ v, funext fun j => ?_⟩
  change (X *ᵥ K *ᵥ v) j.val = _
  rw [k.normalized_solve hx ha hv]
  simp [v]

/-- Surjectivity requires at least as many distinct nonzero columns
as rows. The statement is independent of any code. -/
theorem distinct_columns {R J : Type} [Fintype R] [Fintype J]
    {L : Matrix R J F2} (hl : Function.Surjective L.mulVec) :
    Fintype.card R ≤ ((univ.image L.col).erase 0).card := by
  let C := (univ.image L.col).erase 0
  have hs : Submodule.span F2 (Set.range L.col) ≤ Submodule.span F2 (C : Set (R → F2)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne (L.col j) 0 with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (show L.col j ∈ C from
        mem_erase.mpr ⟨h, mem_image_of_mem _ (mem_univ j)⟩)
  rw [← mulVec_surjective_iff_rank_eq_card.mp hl, ← finrank_span_range_col]
  refine (Submodule.finrank_mono hs).trans ((finrank_span_le_card _).trans ?_)
  simp [C, sdiff_singleton_eq_erase]

end HGP.RepBasis
