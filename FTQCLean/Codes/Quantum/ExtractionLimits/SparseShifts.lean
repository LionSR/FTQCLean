/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutSyndromeRank
import FTQCLean.ForMathlib.LinearAlgebra.RowSampling

/-!
# Sampling syndrome shifts of bounded-weight checks

Color a region and use one binary seed per color to select a cut. For normalizers
supported on that region, the functional observed by one check depends only on
the seeds of colors touching that check. Flipping all seeds preserves the
functional, so its row space has dimension strictly below the check weight for
a nonempty check.
-/

open Module Finset Symp LinearMap

namespace LocalCode

variable {ι B α : Type} [Fintype ι] {C : StabCode ι} {M : B → Pauli ι}
  {A : Finset ι} {D : ℕ}

/-- Select the sites whose color received bit one. -/
def selected (A : Finset ι) (c : ι → α) (x : α → F2) : Finset ι :=
  A.filter fun i => x (c i) = 1

variable [DecidableEq ι]

omit [Fintype ι] in
private theorem restrict_selected (A : Finset ι) (c : ι → α) (x y : α → F2)
    (v : Symp ι F2) :
    Symp.restrict (selected A c (x + y) : Set ι) v =
      Symp.restrict (selected A c x : Set ι) v + Symp.restrict (selected A c y : Set ι) v := by
  apply Symp.ext_xz <;> funext i <;>
    rcases F2.eq_zero_or_eq_one (x (c i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (y (c i)) with hy | hy <;>
    simp [selected, hx, hy, F2.add_self]

/-- A row of the sampled syndrome map is linear in the seed. -/
noncomputable def shiftRow (C : StabCode ι) (M : B → Pauli ι) (A : Finset ι)
    (c : ι → α) (j : B) : (α → F2) →ₗ[F2] Dual F2 (normalizersOn C A) where
  toFun x := (LinearMap.proj j).comp ((cutShift M (selected A c x)).domRestrict
    (normalizersOn C A))
  map_add' x y := by
    apply LinearMap.ext
    intro v
    change Symp.form (M j).toSymp
      (Symp.restrict (selected A c (x + y) : Set ι) v.val) = _
    rw [restrict_selected, map_add]
    rfl
  map_smul' a x := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · apply LinearMap.ext
      intro v
      change Symp.form (M j).toSymp (Symp.restrict (selected A c ((0 : F2) • x) : Set ι)
        v.val) = _
      suffices h : Symp.restrict (selected A c ((0 : F2) • x) : Set ι) v.val = 0 by
        rw [h, map_zero]
        simp
      apply Symp.ext_xz <;> funext i <;> simp [selected]
    · simp

/-- Full selection gives zero since the input is a normalizer. -/
theorem shiftRow_one (hM : C.IsGeneratedBy M) (A : Finset ι) (c : ι → α) (j : B) :
    shiftRow C M A c j 1 = 0 := by
  apply LinearMap.ext
  intro v
  change cutShift M (selected A c 1) v.val j = 0
  have h : cutShift M A v.val = 0 := by
    rw [cutShift_eq, Symp.restrict_eq_self_iff.mpr v.property.2, hM.syndrome_eq_zero_iff,
      StabCode.mem_normalizer_iff_toSymp, Pauli.toSymp_herm]
    exact v.property.1
  rw [show selected A c 1 = A by simp [selected], h, Pi.zero_apply]

/-- One row has rank strictly below any positive upper bound on its weight.
The seeds are shared among all rows. -/
theorem shiftRow_rank [Finite α] (hM : C.IsGeneratedBy M) (A : Finset ι)
    (c : ι → α) (j : B) (hD : 0 < D) (hw : (M j).weight ≤ D) :
    finrank F2 (LinearMap.range (shiftRow C M A c j)) < D := by
  classical
  let W := (M j).support
  let f : (α → F2) →ₗ[F2] (W → F2) := LinearMap.pi fun i => LinearMap.proj (c i.val)
  have hk : ker f ≤ ker (shiftRow C M A c j) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    have hd : Disjoint W (selected A c x) := by
      apply disjoint_left.mpr
      intro i hi hi'
      have h : x (c i) = 0 := congrFun (mem_ker.mp hx) ⟨i, hi⟩
      exact zero_ne_one (h.symm.trans (mem_filter.mp hi').2)
    change Symp.form (M j).toSymp (Symp.restrict (selected A c x : Set ι) v.val) = 0
    exact Symp.form_eq_zero_of_disjoint (disjoint_coe.mpr hd)
      (Symp.mem_supported_iff.mpr (Set.Subset.refl _)) (Symp.restrict_mem_supported _ _)
  have hf := f.finrank_range_add_finrank_ker
  have h := (shiftRow C M A c j).finrank_range_add_finrank_ker
  have h₁ := (LinearMap.range f).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at h₁
  change W.card ≤ D at hw
  by_cases hne : W.Nonempty
  · obtain ⟨i, hi⟩ := hne
    have hl : ker f < ker (shiftRow C M A c j) := by
      refine lt_of_le_not_ge hk fun he => ?_
      have ht := he (mem_ker.mpr (shiftRow_one hM A c j))
      exact one_ne_zero (show (1 : F2) = 0 from congrFun (mem_ker.mp ht) ⟨i, hi⟩)
    have := Submodule.finrank_lt_finrank_of_lt hl
    omega
  · have := Submodule.finrank_mono hk
    have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    omega

end LocalCode
