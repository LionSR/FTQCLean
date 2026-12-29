/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Sectors
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Mass of syndrome outcomes

Project onto the simultaneous eigenspaces of the checks, allowing redundant
checks. Orthogonality and completeness give normalization and a bound for
forgetting any subset of the outcomes. See Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Section 3.4.1, p. 52, for syndrome spaces.
-/

open Finset Matrix
open scoped InnerProductSpace

namespace Pauli

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {G : κ → Pauli ι}

/-- The probability of the specified check outcomes for a unit vector. For a
postselected vector this includes its squared norm. -/
noncomputable def syndromeMass (G : κ → Pauli ι) (φ : EuclideanSpace ℂ (ι → F2))
    (s : κ → F2) : ℝ :=
  ‖(syndromeSpace G s).toEuclidean.starProjection φ‖ ^ 2

theorem syndromeMass_eq (G : κ → Pauli ι) (φ : EuclideanSpace ℂ (ι → F2)) (s : κ → F2) :
    syndromeMass G φ s = ‖toEuclideanLin (syndromeSpace G s).projMatrix φ‖ ^ 2 := by
  rw [Submodule.projMatrix, LinearEquiv.apply_symm_apply]
  rfl

theorem syndromeMass_nonneg (G : κ → Pauli ι) (φ : EuclideanSpace ℂ (ι → F2))
    (s : κ → F2) : 0 ≤ syndromeMass G φ s :=
  sq_nonneg _

/-- A complete simultaneous check measurement preserves the total mass. -/
theorem sum_syndromeMass [Fintype κ] [DecidableEq κ]
    (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (φ : EuclideanSpace ℂ (ι → F2)) : ∑ s, syndromeMass G φ s = ‖φ‖ ^ 2 := by
  let U (s : κ → F2) := (syndromeSpace G s).toEuclidean
  have horth : OrthogonalFamily ℂ (fun s => U s) (fun s => (U s).subtypeₗᵢ) := by
    intro s t hst v w
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact star_dotProduct_eq_zero_of_mem_syndromeSpace hH hst
      (Submodule.mem_toEuclidean_iff.1 v.property) (Submodule.mem_toEuclidean_iff.1 w.property)
  have htop : φ ∈ ⨆ s, U s := by
    unfold U Submodule.toEuclidean
    rw [← Submodule.map_iSup, iSup_syndromeSpace hH hc]
    exact Submodule.mem_toEuclidean_iff.2 Submodule.mem_top
  have h := horth.norm_sum (fun s => (U s).orthogonalProjectionOnto φ) univ
  change ‖∑ s, (U s).starProjection φ‖ ^ 2 = ∑ s, syndromeMass G φ s at h
  rwa [horth.sum_projection_of_mem_iSup φ htop, eq_comm] at h

/-- The total probability of any list of syndromes is at most the probability
of its restriction to fewer checks. Distinct full syndromes can coincide there. -/
theorem sum_syndromeMass_le_restrict [Finite κ] (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (φ : EuclideanSpace ℂ (ι → F2))
    (L : Finset (κ → F2)) (J : Finset κ) :
    ∑ s ∈ L, syndromeMass G φ s ≤
      ∑ t ∈ L.image (fun s => fun j : ↥J => s j), syndromeMass (fun j : ↥J => G j) φ t := by
  classical
  let := Fintype.ofFinite κ
  let r (s : κ → F2) (j : ↥J) := s j
  rw [← Finset.sum_fiberwise_of_maps_to (t := L.image r) (f := syndromeMass G φ)
    (fun s hs => mem_image_of_mem r hs)]
  refine Finset.sum_le_sum fun t _ => ?_
  let V := (syndromeSpace (fun j : ↥J => G j) t).toEuclidean
  calc
    _ = ∑ s ∈ L with r s = t, syndromeMass G (V.starProjection φ) s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hle : (syndromeSpace G s).toEuclidean ≤ V := by
        intro x hx
        refine Submodule.mem_toEuclidean_iff.2 ?_
        rw [← (mem_filter.1 hs).2]
        exact fun j => (Submodule.mem_toEuclidean_iff.1 hx) j
      have he := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hle) φ
      exact congrArg (fun x => ‖x‖ ^ 2) he.symm
    _ ≤ ∑ s, syndromeMass G (V.starProjection φ) s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => syndromeMass_nonneg _ _ s
    _ = _ := sum_syndromeMass hH hc _

end Pauli
