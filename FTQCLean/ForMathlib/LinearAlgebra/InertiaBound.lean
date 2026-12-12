/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Matrix.Hermitian

/-!
# The inertia bound

Let `T` be self-adjoint on an `n`-dimensional inner product space with eigenvalues `λⱼ`.

* `finrank_le_card_nonneg`: a subspace on which the form `re ⟪T x, x⟫` is nonnegative has
  dimension at most `#{j | 0 ≤ λⱼ}`;
* `finrank_le_card_nonpos`: a subspace on which the form is nonpositive has dimension at most
  `#{j | λⱼ ≤ 0}`;
* `finrank_le_of_isotropic`: hence a totally isotropic subspace (`⟪T x, x⟫ = 0` on it) has
  dimension at most `min (n - n₋) (n - n₊)`, where `n₋` and `n₊` count the negative and
  positive eigenvalues.

**Cvetković's inertia bound** (`InertiaBound.card_indepSet_le`): the coordinate vectors of an
independent set `s` span an isotropic subspace for the adjacency matrix, so
`|s| ≤ #{j | 0 ≤ λⱼ(A)}` and `|s| ≤ #{j | λⱼ(A) ≤ 0}`.

## References

* D. M. Cvetković, *Graphs and their spectra*, Publ. Elektrotehn. Fak. Univ. Beograd 354
  (1971).
* W. H. Haemers, *Interlacing eigenvalues and graphs*, Linear Algebra Appl. 226 (1995).
-/

open RCLike Module Finset CourantFischer

namespace InertiaBound

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The span of the eigenvectors indexed by `s`. -/
noncomputable abbrev eigenspan (s : Finset (Fin n)) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (Set.range fun i : s => hT.eigenvectorBasis hn i)

/-- On the span of eigenvectors with negative eigenvalues, the form is negative definite. -/
lemma re_inner_neg {x : E} (hx : x ∈ eigenspan hn hT (univ.filter fun j => hT.eigenvalues hn j < 0))
    (hx0 : x ≠ 0) : re (inner 𝕜 (T x) x) < 0 := by
  set N := univ.filter fun j => hT.eigenvalues hn j < 0
  rw [re_inner_eq hn hT]
  have hpos : 0 < ∑ j, ‖coord hn hT x j‖ ^ 2 := by
    rw [← norm_sq_eq hn hT]; positivity
  obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (by simpa using hpos :
    ∑ j : Fin n, (0 : ℝ) < ∑ j, ‖coord hn hT x j‖ ^ 2)
  have hjN : j ∈ N := by
    by_contra h
    rw [coord_eq_zero_of_mem hn hT hx h] at hj
    simp at hj
  have : ∑ i, hT.eigenvalues hn i * ‖coord hn hT x i‖ ^ 2 < ∑ _i : Fin n, (0 : ℝ) := by
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · by_cases hi : i ∈ N
      · exact mul_nonpos_of_nonpos_of_nonneg (mem_filter.1 hi).2.le (by positivity)
      · rw [coord_eq_zero_of_mem hn hT hx hi]; simp
    · exact mul_neg_of_neg_of_pos (mem_filter.1 hjN).2 hj
  simpa using this

/-- On the span of eigenvectors with positive eigenvalues, the form is positive definite. -/
lemma re_inner_pos {x : E} (hx : x ∈ eigenspan hn hT (univ.filter fun j => 0 < hT.eigenvalues hn j))
    (hx0 : x ≠ 0) : 0 < re (inner 𝕜 (T x) x) := by
  set P := univ.filter fun j => 0 < hT.eigenvalues hn j
  rw [re_inner_eq hn hT]
  have hpos : 0 < ∑ j, ‖coord hn hT x j‖ ^ 2 := by
    rw [← norm_sq_eq hn hT]; positivity
  obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (by simpa using hpos :
    ∑ j : Fin n, (0 : ℝ) < ∑ j, ‖coord hn hT x j‖ ^ 2)
  have hjP : j ∈ P := by
    by_contra h
    rw [coord_eq_zero_of_mem hn hT hx h] at hj
    simp at hj
  have : ∑ _i : Fin n, (0 : ℝ) < ∑ i, hT.eigenvalues hn i * ‖coord hn hT x i‖ ^ 2 := by
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · by_cases hi : i ∈ P
      · exact mul_nonneg (mem_filter.1 hi).2.le (by positivity)
      · rw [coord_eq_zero_of_mem hn hT hx hi]; simp
    · exact mul_pos (mem_filter.1 hjP).2 hj
  simpa using this

/-- A subspace on which the form is nonnegative has dimension at most the number of
nonnegative eigenvalues. -/
theorem finrank_le_card_nonneg (V : Submodule 𝕜 E)
    (hV : ∀ x ∈ V, 0 ≤ re (inner 𝕜 (T x) x)) :
    finrank 𝕜 V ≤ #(univ.filter fun j => 0 ≤ hT.eigenvalues hn j) := by
  by_contra h
  push Not at h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => 0 ≤ hT.eigenvalues hn j)
  simp only [not_le, card_univ, Fintype.card_fin] at hc
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero hn V
    (eigenspan hn hT (univ.filter fun j => hT.eigenvalues hn j < 0))
    (by rw [finrank_span]; omega)
  exact absurd (hV x hxV) (not_le.2 (re_inner_neg hn hT hxW hx0))

/-- A subspace on which the form is nonpositive has dimension at most the number of
nonpositive eigenvalues. -/
theorem finrank_le_card_nonpos (V : Submodule 𝕜 E)
    (hV : ∀ x ∈ V, re (inner 𝕜 (T x) x) ≤ 0) :
    finrank 𝕜 V ≤ #(univ.filter fun j => hT.eigenvalues hn j ≤ 0) := by
  by_contra h
  push Not at h
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => hT.eigenvalues hn j ≤ 0)
  simp only [not_le, card_univ, Fintype.card_fin] at hc
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero hn V
    (eigenspan hn hT (univ.filter fun j => 0 < hT.eigenvalues hn j))
    (by rw [finrank_span]; omega)
  exact absurd (hV x hxV) (not_le.2 (re_inner_pos hn hT hxW hx0))

/-- **Inertia bound** for a totally isotropic subspace. -/
theorem finrank_le_of_isotropic (V : Submodule 𝕜 E) (hV : ∀ x ∈ V, re (inner 𝕜 (T x) x) = 0) :
    finrank 𝕜 V ≤ #(univ.filter fun j => 0 ≤ hT.eigenvalues hn j) ∧
      finrank 𝕜 V ≤ #(univ.filter fun j => hT.eigenvalues hn j ≤ 0) :=
  ⟨finrank_le_card_nonneg hn hT V fun x hx => (hV x hx).ge,
    finrank_le_card_nonpos hn hT V fun x hx => (hV x hx).le⟩

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The real adjacency matrix is Hermitian. -/
lemma adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact SimpleGraph.isSymm_adjMatrix G

/-- **Cvetković's inertia bound.**  An independent set has size at most the number of
nonnegative adjacency eigenvalues, and at most the number of nonpositive ones. -/
theorem card_indepSet_le {m : ℕ} (hm : finrank ℝ (EuclideanSpace ℝ V) = m)
    (hA : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric) (s : Finset V)
    (hs : ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) :
    s.card ≤ #(univ.filter fun j => 0 ≤ hA.eigenvalues hm j) ∧
      s.card ≤ #(univ.filter fun j => hA.eigenvalues hm j ≤ 0) := by
  set T := (G.adjMatrix ℝ).toEuclideanLin
  set W := Submodule.span ℝ (Set.range fun v : s => EuclideanSpace.single (v : V) (1 : ℝ))
  have hW : finrank ℝ W = s.card := by
    have hli : LinearIndependent ℝ (fun v : s => EuclideanSpace.single (v : V) (1 : ℝ)) := by
      have := (EuclideanSpace.basisFun V ℝ).orthonormal.linearIndependent.comp ((↑) : s → V)
        Subtype.val_injective
      simpa [Function.comp_def, EuclideanSpace.basisFun_apply] using this
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have key : ∀ x ∈ W, ∀ y ∈ W, inner ℝ (T x) y = 0 := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨u, hu⟩, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨v, hv⟩, rfl⟩ := hy
        simp [T, EuclideanSpace.inner_single_right, hs v hv u hu]
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
      | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, inner_add_left, hx, hz, add_zero]
    | smul a x _ hx => rw [map_smul, inner_smul_left, hx, mul_zero]
  have hiso : ∀ x ∈ W, re (inner ℝ (T x) x) = 0 := fun x hx => by
    rw [key x hx x hx]; simp
  rw [← hW]
  exact finrank_le_of_isotropic hm hA W hiso

end Graph

end InertiaBound
