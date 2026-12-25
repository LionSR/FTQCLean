/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral expanders and the expander mixing lemma

A finite graph is a `lam`-spectral expander when the quadratic form of its adjacency matrix is
bounded by `lam` on the vectors orthogonal to the constant vector. For a regular graph this
says that every eigenvalue other than the degree has absolute value at most `lam`. The
definition is stated through the quadratic form, so no eigenvalue decomposition is needed.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 2 (the definition of `λ₂` before Lemma 2.2, Lemma 2.2, and the counting step in the
proof of Lemma 2.3); the same statements are NAT3045 (2026), Part 2, Theorems 6.9 and 6.10.

## Main definitions

* `SimpleGraph.IsSpectralExpander G lam`: `|⟨f, A f⟩| ≤ lam * ⟨f, f⟩` for every real vector
  `f` whose entries sum to zero.

## Main statements

* `SimpleGraph.IsSpectralExpander.card_adj_within_le`: the expander mixing lemma for one
  set `X`, counting ordered adjacent pairs inside `X` (twice the number of edges inside `X`).
* `SimpleGraph.IsSpectralExpander.le_card_edgeFinset_of_degree`: a nonempty subgraph of a
  regular expander in which every vertex has degree `0` or at least `d` has at least
  `|V| d (d - lam) / (2 Δ)` edges.
-/

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph `G` is a `lam`-spectral expander: the quadratic form of its adjacency matrix is
at most `lam` in absolute value on unit vectors orthogonal to the constant vector
(Trivedi, NAT7038 Recap, Section 2, item (c)). -/
def IsSpectralExpander (lam : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ v, f v = 0 → |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ lam * (f ⬝ᵥ f)

variable {G}

/-- The quadratic form of the adjacency matrix on the indicator of `X` counts the ordered
adjacent pairs inside `X`. -/
theorem indicator_dotProduct_adjMatrix_mulVec (X : Finset V) :
    (fun v ↦ if v ∈ X then (1 : ℝ) else 0) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v ↦ if v ∈ X then (1 : ℝ) else 0) =
      #{p ∈ X ×ˢ X | G.Adj p.1 p.2} := by
  classical
  simp only [dotProduct, mulVec, adjMatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.cast_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

omit [DecidableEq V] in
/-- **Expander mixing lemma** for one set (Trivedi, NAT7038 Recap, Lemma 2.2; NAT3045 (2026),
Part 2, Theorem 6.9), in the sharp form: the number of ordered adjacent pairs inside `X` is at
most `Δ |X|² / |V| + lam (|X| - |X|² / |V|)`. -/
theorem IsSpectralExpander.card_adj_within_le_sharp {Δ : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (h : G.IsSpectralExpander lam) (X : Finset V) :
    (#{p ∈ X ×ˢ X | G.Adj p.1 p.2} : ℝ) ≤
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
  have hA1 : G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (Δ : ℝ) := by
    funext v
    simp only [mulVec, dotProduct, adjMatrix_apply, mul_one, Finset.sum_boole]
    rw [← hG.degree_eq v, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hfdec : ind = f + c • (fun _ ↦ (1 : ℝ)) := by
    funext v; simp [hf]
  have hsymm : ∀ g k : V → ℝ, g ⬝ᵥ (G.adjMatrix ℝ *ᵥ k) = (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ k := by
    intro g k
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix]
  have hf1 : f ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by simpa [dotProduct] using hsum_f
  have h1f : (fun _ ↦ (1 : ℝ)) ⬝ᵥ f = 0 := by rw [dotProduct_comm]; exact hf1
  have hQ : ind ⬝ᵥ (G.adjMatrix ℝ *ᵥ ind) =
      f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) + c ^ 2 * (Δ * n) := by
    have e1 : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) = 0 := by
      rw [hA1]
      have : (fun _ : V ↦ (Δ : ℝ)) = (Δ : ℝ) • (fun _ ↦ (1 : ℝ)) := by funext; simp
      rw [this, dotProduct_smul, hf1, smul_zero]
    have e2 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = 0 := by
      rw [hsymm, hA1]
      have : (fun _ : V ↦ (Δ : ℝ)) = (Δ : ℝ) • (fun _ ↦ (1 : ℝ)) := by funext; simp
      rw [this, smul_dotProduct, h1f, smul_zero]
    have e3 : (fun _ ↦ (1 : ℝ)) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) = Δ * n := by
      rw [hA1]; simp [dotProduct, hn_def, mul_comm]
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
  rw [← indicator_dotProduct_adjMatrix_mulVec (G := G) X, hQ, ← hff]
  have : c ^ 2 * (Δ * n) = Δ * (#X : ℝ) ^ 2 / n := by rw [hc]; field_simp
  rw [this]
  linarith

omit [DecidableEq V] in
/-- **Expander mixing lemma** (Trivedi, NAT7038 Recap, Lemma 2.2; NAT3045 (2026), Part 2,
Theorem 6.9): in a `Δ`-regular `lam`-spectral expander with `0 ≤ lam`, the number of ordered
adjacent pairs inside `X`, which is twice the number of edges inside `X`, is at most
`Δ |X|² / |V| + lam |X|`. -/
theorem IsSpectralExpander.card_adj_within_le {Δ : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (h : G.IsSpectralExpander lam) (hlam : 0 ≤ lam) (X : Finset V) :
    (#{p ∈ X ×ˢ X | G.Adj p.1 p.2} : ℝ) ≤
      Δ * (#X : ℝ) ^ 2 / Fintype.card V + lam * #X := by
  refine (h.card_adj_within_le_sharp hG X).trans ?_
  have : (0 : ℝ) ≤ (#X : ℝ) ^ 2 / Fintype.card V := by positivity
  nlinarith

omit [DecidableEq V] in
/-- A nonempty subgraph `H` of a `Δ`-regular `lam`-spectral expander in which every vertex has
degree `0` or at least `d` has at least `|V| d (d - lam) / (2 Δ)` edges. This is the counting
step in the distance bound for Tanner codes (Trivedi, NAT7038 Recap, proof of Lemma 2.3;
NAT3045 (2026), Part 2, Theorem 6.10). -/
theorem IsSpectralExpander.le_card_edgeFinset_of_degree {Δ d : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (h : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G) (hne : H ≠ ⊥)
    (hdeg : ∀ v, H.degree v = 0 ∨ d ≤ H.degree v) :
    (Fintype.card V : ℝ) * d * (d - lam) / (2 * Δ) ≤ #H.edgeFinset := by
  classical
  set X : Finset V := {v | 0 < H.degree v} with hX
  have hsumX : ∑ v, H.degree v = ∑ v ∈ X, H.degree v := by
    rw [hX, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · rfl
    · omega
  have h2E : (2 * #H.edgeFinset : ℝ) = ∑ v ∈ X, (H.degree v : ℝ) := by
    rw [← Nat.cast_sum, ← hsumX, H.sum_degrees_eq_twice_card_edges]; push_cast; ring
  -- lower bound
  have hlow : (d : ℝ) * #X ≤ 2 * #H.edgeFinset := by
    rw [h2E, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv' : 0 < H.degree v := by simpa [hX] using hv
    rcases hdeg v with h0 | hd
    · omega
    · exact_mod_cast hd
  -- upper bound by ordered adjacent pairs inside `X`
  have hup : (2 * #H.edgeFinset : ℝ) ≤ #{p ∈ X ×ˢ X | G.Adj p.1 p.2} := by
    rw [h2E, ← Nat.cast_sum]
    norm_cast
    have : #{p ∈ X ×ˢ X | G.Adj p.1 p.2} = ∑ v ∈ X, #{u ∈ X | G.Adj v u} := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_filter]
    rw [this]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun u hu ↦ ?_
    rw [mem_neighborFinset] at hu
    simp only [Finset.mem_filter, hX, Finset.mem_univ, true_and]
    refine ⟨?_, hHG hu⟩
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨v, by rw [mem_neighborFinset]; exact hu.symm⟩
  have hmix := h.card_adj_within_le hG hlam X
  -- `X` is nonempty and `Δ` is positive
  obtain ⟨a, b, hab⟩ : ∃ a b, H.Adj a b := by
    by_contra hcon
    push Not at hcon
    exact hne (by ext a b; simpa using hcon a b)
  have haX : a ∈ X := by
    simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨b, by rw [mem_neighborFinset]; exact hab⟩
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast Finset.card_pos.mpr ⟨a, haX⟩
  have hΔ : (0 : ℝ) < Δ := by
    have : 0 < G.degree a := by
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨b, by rw [mem_neighborFinset]; exact hHG hab⟩
    rw [hG.degree_eq a] at this
    exact_mod_cast this
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  set n : ℝ := (Fintype.card V : ℝ)
  -- `d - lam ≤ Δ |X| / n`
  have h1 : (d : ℝ) * #X ≤ Δ * (#X : ℝ) ^ 2 / n + lam * #X := hlow.trans (hup.trans hmix)
  have h2 : (d : ℝ) - lam ≤ Δ * #X / n := by
    have : ((d : ℝ) - lam) * #X ≤ (Δ * #X / n) * #X := by
      have : Δ * (#X : ℝ) ^ 2 / n = (Δ * #X / n) * #X := by ring
      linarith
    exact le_of_mul_le_mul_right this hXpos
  have h3 : n * (d - lam) / Δ ≤ #X := by
    rw [div_le_iff₀ hΔ]
    have := (le_div_iff₀ hn).mp h2
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h4 : (d : ℝ) * (n * (d - lam) / Δ) ≤ 2 * #H.edgeFinset :=
    (mul_le_mul_of_nonneg_left h3 hd0).trans hlow
  have : n * d * (d - lam) / (2 * Δ) = (d * (n * (d - lam) / Δ)) / 2 := by
    field_simp
  rw [this]
  linarith

end SimpleGraph
