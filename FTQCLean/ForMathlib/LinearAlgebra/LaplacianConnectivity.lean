/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum
import FTQCLean.ForMathlib.LinearAlgebra.InertiaBound

/-!
# Algebraic connectivity detects connectedness

* `finrank_ker_eq` (any self-adjoint `T`): `dim ker T = #{j | λⱼ = 0}`.

For the Laplacian `L` of a graph `G` on `n` vertices, with eigenvalues
`μ₀ ≥ ⋯ ≥ μ_{n-1}`:

* `eigenvalues_nonneg`: `0 ≤ μⱼ`;
* `card_zero_eigenvalues`: the multiplicity of the eigenvalue `0` is the number of connected
  components (using Mathlib's description of `ker L`);
* `eigenvalue_last_eq_zero`: `μ_{n-1} = 0`;
* `connected_iff` (**Fiedler 1973**): for `n ≥ 2`, `G` is connected iff its algebraic
  connectivity `μ_{n-2}` is positive.
-/

open RCLike Module Finset CourantFischer Matrix InertiaBound

namespace LaplacianConnectivity

section General

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The kernel is spanned by the eigenvectors with eigenvalue zero. -/
theorem ker_eq :
    LinearMap.ker T = eigenspan hn hT (univ.filter fun j => hT.eigenvalues hn j = 0) := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [← (hT.eigenvectorBasis hn).sum_repr x]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : hT.eigenvalues hn j = 0
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩, rfl⟩)
    · have h := hT.eigenvectorBasis_apply_self_apply hn x j
      rw [hx, map_zero] at h
      have : ((hT.eigenvectorBasis hn).repr x).ofLp j = 0 := by
        have h' : (hT.eigenvalues hn j : 𝕜) * ((hT.eigenvectorBasis hn).repr x).ofLp j = 0 := by
          rw [← h]; rfl
        exact (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hj)
      rw [this, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hT.apply_eigenvectorBasis,
      (mem_filter.1 hj).2, ofReal_zero, zero_smul]

/-- `dim ker T = #{j | λⱼ = 0}`. -/
theorem finrank_ker_eq :
    finrank 𝕜 (LinearMap.ker T) = #(univ.filter fun j => hT.eigenvalues hn j = 0) := by
  rw [ker_eq hn hT]; exact finrank_span hn hT _

end General

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

include hL in
/-- Laplacian eigenvalues are nonnegative. -/
theorem eigenvalues_nonneg (j : Fin n) : 0 ≤ hL.eigenvalues hn j := by
  have h := LaplacianSpectrum.inner_eq G (hL.eigenvectorBasis hn j)
  rw [hL.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hL.eigenvectorBasis hn).orthonormal.1 j] at h
  simp only [ofReal_real_eq_id, id, one_pow, mul_one] at h
  rw [h]
  positivity

/-- The kernel of the Euclidean Laplacian has the same dimension as that of `mulVecLin`. -/
lemma finrank_ker_euclidean :
    finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin) =
      finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) := by
  have : LinearMap.ker (G.lapMatrix ℝ).toEuclideanLin =
      (LinearMap.ker (G.lapMatrix ℝ).mulVecLin).map
        (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm.toLinearMap := by
    ext x
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    simp only [LinearEquiv.symm_symm]
    constructor
    · intro h
      have := congrArg WithLp.ofLp h
      simpa using this
    · intro h
      ext i
      have := congrFun h i
      simpa using this
  rw [this, LinearEquiv.finrank_map_eq]

include hL in
/-- **The multiplicity of the Laplacian eigenvalue `0` is the number of components.** -/
theorem card_zero_eigenvalues :
    #(univ.filter fun j => hL.eigenvalues hn j = 0) = Fintype.card G.ConnectedComponent := by
  rw [SimpleGraph.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix,
    ← finrank_ker_euclidean, finrank_ker_eq hn hL]

include hL in
/-- `μ_{n-1} = 0`. -/
theorem eigenvalue_last_eq_zero [Nonempty V] (hpos : 0 < n) :
    hL.eigenvalues hn ⟨n - 1, by omega⟩ = 0 := by
  have hc := card_zero_eigenvalues G hn hL
  have : 0 < #(univ.filter fun j => hL.eigenvalues hn j = 0) := by
    rw [hc]; exact Fintype.card_pos
  obtain ⟨j, hj⟩ := card_pos.1 this
  have hj0 := (mem_filter.1 hj).2
  have hle : hL.eigenvalues hn ⟨n - 1, by omega⟩ ≤ hL.eigenvalues hn j :=
    hL.eigenvalues_antitone hn (Fin.le_iff_val_le_val.2 (by have := j.isLt; simp only; omega))
  linarith [eigenvalues_nonneg G hn hL ⟨n - 1, by omega⟩]

include hL in
/-- **Fiedler.**  A graph on `n ≥ 2` vertices is connected iff its algebraic connectivity
`μ_{n-2}` is positive. -/
theorem connected_iff (hn2 : 2 ≤ n) : G.Connected ↔ 0 < hL.eigenvalues hn ⟨n - 2, by omega⟩ := by
  have hcard : Fintype.card V = n := by rw [← hn, finrank_euclideanSpace]
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hc := card_zero_eigenvalues G hn hL
  constructor
  · intro hG
    have := hG.preconnected.subsingleton_connectedComponent
    have h1 : Fintype.card G.ConnectedComponent ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 ‹_›
    by_contra hneg
    have h0 : hL.eigenvalues hn ⟨n - 2, by omega⟩ = 0 :=
      le_antisymm (not_lt.1 hneg) (eigenvalues_nonneg G hn hL _)
    have hsub : ({⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆
        univ.filter fun j => hL.eigenvalues hn j = 0 := by
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact mem_filter.2 ⟨mem_univ _, h0⟩
      · exact mem_filter.2 ⟨mem_univ _, eigenvalue_last_eq_zero G hn hL (by omega)⟩
    have := card_le_card hsub
    rw [card_pair (by simp [Fin.ext_iff]; omega)] at this
    omega
  · intro hpos
    have hsub : (univ.filter fun j => hL.eigenvalues hn j = 0) ⊆ {⟨n - 1, by omega⟩} := by
      intro j hj
      rw [mem_singleton]
      by_contra hne
      have hjle : j ≤ ⟨n - 2, by omega⟩ := by
        rw [Fin.le_iff_val_le_val]
        have := j.isLt
        have : (j : ℕ) ≠ n - 1 := fun h => hne (Fin.ext h)
        simp only; omega
      have := hL.eigenvalues_antitone hn hjle
      linarith [(mem_filter.1 hj).2]
    have h1 := card_le_card hsub
    rw [card_singleton, hc] at h1
    refine ⟨fun v w => SimpleGraph.ConnectedComponent.exact ?_⟩
    exact Fintype.card_le_one_iff.1 h1 _ _

end LaplacianConnectivity
