/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ExpanderMixing

/-!
# The expander mixing lemma for regular multigraphs given by a symmetric matrix

`FTQCLean.ForMathlib.Combinatorics.ExpanderMixing` proves the expander mixing lemma for simple
graphs. Cayley graphs with repeated or involutive generators, such as the graphs of
Breuckmann–Eberhardt codes (arXiv:2103.06309v2, §4.4, L584–585), are multigraphs. This file
proves the lemma once for a real symmetric matrix `A` with constant row sums `Δ` (the adjacency
matrix of a `Δ`-regular multigraph, loops and multiple edges allowed) whose quadratic form is
bounded by `lam` on vectors orthogonal to the constant vector, and derives small-set edge
expansion. The simple-graph statement is recovered as a corollary.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 2, Lemma 2.2 (the expander mixing lemma); N. Alon and F. R. K. Chung, *Explicit
construction of linear sized tolerant networks* (1988), Lemma 2.3, for the multigraph form.

## Main definitions

* `Matrix.IsSpectralBound A lam`: `|⟨f, A f⟩| ≤ lam ⟨f, f⟩` whenever `Σ f = 0`.
* `Matrix.cayleyAdj t`: the adjacency matrix of the Cayley multigraph of `(G, t)`.

## Main statements

* `Matrix.IsSpectralBound.sum_within_le_sharp`: the mixing lemma,
  `Σ_{u, v ∈ X} A u v ≤ Δ |X|² / n + lam (|X| - |X|² / n)`.
* `Matrix.IsSpectralBound.le_sum_boundary`: small-set edge expansion,
  `(Δ - lam) |X| (1 - |X| / n) ≤ Σ_{u ∈ X, v ∉ X} A u v`.
* `SimpleGraph.IsSpectralExpander.card_adj_within_le_sharp_of_matrix`: the simple-graph form.
* `Matrix.cayleyAdj_transpose`, `Matrix.cayleyAdj_mulVec_one`: the Cayley multigraph is
  symmetric and `2 |J|`-regular.
-/

open Finset

namespace Matrix

variable {V : Type*} [Fintype V]

/-- The quadratic form of `A` is bounded by `lam` on vectors orthogonal to the constant vector
(Trivedi, NAT7038 Recap, Section 2, item (c), for a matrix in place of a simple graph). -/
def IsSpectralBound (A : Matrix V V ℝ) (lam : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ v, f v = 0 → |f ⬝ᵥ (A *ᵥ f)| ≤ lam * (f ⬝ᵥ f)

/-- The quadratic form of `A` on the indicator of `X` is the sum of the entries of `A` on
`X × X`. -/
theorem indicator_dotProduct_mulVec [DecidableEq V] (A : Matrix V V ℝ) (X : Finset V) :
    (fun v ↦ if v ∈ X then (1 : ℝ) else 0) ⬝ᵥ (A *ᵥ fun v ↦ if v ∈ X then (1 : ℝ) else 0) =
      ∑ u ∈ X, ∑ v ∈ X, A u v := by
  simp only [dotProduct, mulVec, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Expander mixing lemma for a symmetric matrix with constant row sums** (Trivedi, NAT7038
Recap, Lemma 2.2; Alon–Chung 1988, Lemma 2.3): if `Aᵀ = A`, every row of `A` sums to `Δ`, and
the quadratic form of `A` is bounded by `lam` on vectors orthogonal to the constant vector, then
`Σ_{u, v ∈ X} A u v ≤ Δ |X|² / n + lam (|X| - |X|² / n)`. -/
theorem IsSpectralBound.sum_within_le_sharp {A : Matrix V V ℝ} {Δ lam : ℝ} (hA : Aᵀ = A)
    (hrow : A *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ Δ) (h : A.IsSpectralBound lam) (X : Finset V) :
    ∑ u ∈ X, ∑ v ∈ X, A u v ≤
      Δ * (#X : ℝ) ^ 2 / Fintype.card V + lam * (#X - (#X : ℝ) ^ 2 / Fintype.card V) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : X = ∅ := Finset.eq_empty_of_isEmpty X
    subst this
    simp
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set c : ℝ := #X / n with hc
  set ind : V → ℝ := fun v ↦ if v ∈ X then (1 : ℝ) else 0 with hind
  set f : V → ℝ := fun v ↦ ind v - c with hf
  have hsum_ind : ∑ v, ind v = #X := by simp [hind]
  have hsum_f : ∑ v, f v = 0 := by
    simp only [hf, Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [hc]; field_simp; simp [hn_def]
  have hfdec : ind = f + c • (fun _ ↦ (1 : ℝ)) := by
    funext v; simp [hf]
  have hsymm : ∀ g k : V → ℝ, g ⬝ᵥ (A *ᵥ k) = (A *ᵥ g) ⬝ᵥ k := by
    intro g k
    rw [dotProduct_mulVec, ← mulVec_transpose, hA]
  have hf1 : f ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by simpa [dotProduct] using hsum_f
  have h1f : (fun _ ↦ (1 : ℝ)) ⬝ᵥ f = 0 := by rw [dotProduct_comm]; exact hf1
  have hconst : (fun _ : V ↦ Δ) = Δ • (fun _ ↦ (1 : ℝ)) := by funext; simp
  have hQ : ind ⬝ᵥ (A *ᵥ ind) = f ⬝ᵥ (A *ᵥ f) + c ^ 2 * (Δ * n) := by
    have e1 : f ⬝ᵥ (A *ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
      rw [hrow, hconst, dotProduct_smul, hf1, smul_zero]
    have e2 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ f) = 0 := by
      rw [hsymm, hrow, hconst, smul_dotProduct, h1f, smul_zero]
    have e3 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (A *ᵥ (fun _ ↦ (1 : ℝ))) = Δ * n := by
      rw [hrow]; simp [dotProduct, hn_def, mul_comm]
    rw [hfdec, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, e1, e2, e3]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add]
    ring
  have hff : f ⬝ᵥ f = #X - (#X : ℝ) ^ 2 / n := by
    have h2 : ∑ v, ind v * ind v = #X := by simp [hind]
    have : f ⬝ᵥ f = ∑ v, (ind v * ind v - 2 * c * ind v + c ^ 2) := by
      simp only [dotProduct, hf]; refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, ← Finset.mul_sum, hsum_ind]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn_def]
    rw [hc]; field_simp; ring
  have hbound := (abs_le.mp (h f hsum_f)).2
  rw [← indicator_dotProduct_mulVec A X, hQ, ← hff]
  have : c ^ 2 * (Δ * n) = Δ * (#X : ℝ) ^ 2 / n := by rw [hc]; field_simp
  rw [this]
  linarith

/-- **Small-set edge expansion from a spectral bound** (Alon–Chung 1988; Trivedi, NAT7038
Recap, Section 2): under the hypotheses of `IsSpectralBound.sum_within_le_sharp`, the weight of
the entries of `A` leaving `X` is at least `(Δ - lam) |X| (1 - |X| / n)`. -/
theorem IsSpectralBound.le_sum_boundary [DecidableEq V] {A : Matrix V V ℝ} {Δ lam : ℝ}
    (hA : Aᵀ = A) (hrow : A *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ Δ) (h : A.IsSpectralBound lam)
    (X : Finset V) :
    (Δ - lam) * #X * (1 - #X / Fintype.card V) ≤ ∑ u ∈ X, ∑ v ∈ Xᶜ, A u v := by
  have hin := h.sum_within_le_sharp hA hrow X
  have hall : ∑ u ∈ X, ∑ v, A u v = Δ * #X := by
    have : ∀ u, ∑ v, A u v = Δ := fun u ↦ by
      simpa [mulVec, dotProduct] using congrFun hrow u
    simp [this, mul_comm]
  have hsplit : ∀ u, ∑ v, A u v = ∑ v ∈ X, A u v + ∑ v ∈ Xᶜ, A u v := fun u ↦
    (Finset.sum_add_sum_compl X _).symm
  simp only [hsplit, Finset.sum_add_distrib] at hall
  have e : (Δ - lam) * #X * (1 - #X / Fintype.card V) =
      Δ * #X - (Δ * (#X : ℝ) ^ 2 / Fintype.card V +
        lam * (#X - (#X : ℝ) ^ 2 / Fintype.card V)) := by ring
  rw [e]
  linarith

/-! ### The Cayley multigraph -/

section Cayley

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {J : Type*} [Fintype J]

/-- **The adjacency matrix of the Cayley multigraph** of `(G, t)` (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L584–585 and App. A.6, L1085): the edge `(x, j)` joins `x` and
`t j * x`, so `A x y` counts the `j` with `t j * x = y` plus the `j` with `t j⁻¹ * x = y`
(loops and repeated generators give multiple edges). -/
def cayleyAdj (t : J → G) : Matrix G G ℝ :=
  Matrix.of fun x y ↦ ((univ.filter fun j ↦ t j * x = y).card +
    (univ.filter fun j ↦ (t j)⁻¹ * x = y).card : ℝ)

omit [Fintype G] in
/-- The Cayley multigraph is undirected: its adjacency matrix is symmetric. -/
theorem cayleyAdj_transpose (t : J → G) : (cayleyAdj t)ᵀ = cayleyAdj t := by
  ext x y
  simp only [transpose_apply, cayleyAdj, of_apply]
  have h1 : (univ.filter fun j ↦ t j * y = x) = univ.filter fun j ↦ (t j)⁻¹ * x = y := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro rfl <;> group
  have h2 : (univ.filter fun j ↦ (t j)⁻¹ * y = x) = univ.filter fun j ↦ t j * x = y := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    constructor <;> rintro rfl <;> group
  rw [h1, h2, add_comm]

/-- The Cayley multigraph is `2 |J|`-regular. -/
theorem cayleyAdj_mulVec_one (t : J → G) :
    cayleyAdj t *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (2 * Fintype.card J : ℝ) := by
  funext x
  simp only [mulVec, dotProduct, cayleyAdj, of_apply, mul_one, Finset.sum_add_distrib]
  have h : ∀ g : J → G, ∑ y, ((univ.filter fun j ↦ g j = y).card : ℝ) = Fintype.card J := by
    intro g
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun j _ ↦ mem_univ (g j)),
      card_univ]
  rw [h fun j ↦ t j * x, h fun j ↦ (t j)⁻¹ * x]
  ring

end Cayley

end Matrix

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- A spectral expander has a spectral bound on its adjacency matrix (Trivedi, NAT7038 Recap,
Section 2, item (c)). -/
theorem IsSpectralExpander.isSpectralBound {lam : ℝ} (h : G.IsSpectralExpander lam) :
    (G.adjMatrix ℝ).IsSpectralBound lam :=
  h

/-- **The simple-graph expander mixing lemma as a corollary** of
`Matrix.IsSpectralBound.sum_within_le_sharp` (Trivedi, NAT7038 Recap, Lemma 2.2): the same
statement as `SimpleGraph.IsSpectralExpander.card_adj_within_le_sharp`. -/
theorem IsSpectralExpander.card_adj_within_le_sharp_of_matrix {Δ : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (h : G.IsSpectralExpander lam) (X : Finset V) :
    (#{p ∈ X ×ˢ X | G.Adj p.1 p.2} : ℝ) ≤
      Δ * (#X : ℝ) ^ 2 / Fintype.card V + lam * (#X - (#X : ℝ) ^ 2 / Fintype.card V) := by
  have hrow : G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (Δ : ℝ) := by
    funext v
    simp only [mulVec, dotProduct, adjMatrix_apply, mul_one, Finset.sum_boole]
    rw [← hG.degree_eq v, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have := h.isSpectralBound.sum_within_le_sharp (transpose_adjMatrix G) hrow X
  rwa [← Matrix.indicator_dotProduct_mulVec, indicator_dotProduct_adjMatrix_mulVec] at this

end SimpleGraph
