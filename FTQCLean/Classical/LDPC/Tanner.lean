/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.ForMathlib.Combinatorics.Graphs.ExpanderMixing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tanner codes on graphs

The Tanner code of a graph `G` has one letter on every edge. A word is a codeword when, at
every vertex `v`, the letters on the edges at `v` form a word of a local code at `v`. The
source fixes one base code on `Δ` bits and an ordering of the edges at each vertex of a
`Δ`-regular graph; here the local code at `v` is any linear code on the edges at `v`, which
covers every choice of orderings.

On a regular spectral expander the Tanner code inherits a linear distance from its local
codes, and a counting of constraints bounds its dimension from below. Together these give
codes with constant rate and constant relative distance whose checks have bounded weight.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 2 (Definition 2.1, the remark after it, Lemma 2.3); the same statements are NAT3045
(2026), Part 2, Section 6.3 (Definition 6.8, Theorem 6.10). The construction is due to Tanner
and the distance bound to Sipser and Spielman, *Expander codes*, IEEE Trans. Inform. Theory 42
(1996).

## Main definitions

* `LinearCode.localView G v`: the letters of a word on the edges at the vertex `v`.
* `LinearCode.tannerCode G B`: the Tanner code with local codes `B v`.

## Main statements

* `LinearCode.finrank_le_finrank_iInf_comap_add_sum`: a code cut out by local constraints has
  dimension at least the length minus the total number of local checks.
* `LinearCode.card_edgeSet_le_finrank_tannerCode_add`: the dimension bound for Tanner codes.
* `LinearCode.mul_card_le_two_mul_finrank_tannerCode_add`: for a `Δ`-regular graph and local
  codes of dimension `k`, `Δ |V| ≤ 2 dim + 2 |V| (Δ - k)`, which is the rate bound
  `r ≥ 2 r_B - 1`.
* `LinearCode.le_hammingNorm_of_mem_tannerCode`: Lemma 2.3, every nonzero codeword has weight
  at least `|V| d (d - lam) / (2 Δ)`.
-/

open Finset Module

namespace LinearCode

variable {K : Type*} [Field K]

/-! ### Dimension of a code cut out by local constraints -/

section Constraints

variable {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]

/-- Imposing on a subspace `P` the constraint that `f x` lies in `B` lowers the dimension by
at most the codimension of `B`. -/
theorem finrank_le_finrank_inf_comap_add {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] (P : Submodule K M) (f : M →ₗ[K] W) (B : Submodule K W) :
    finrank K P ≤ finrank K ↥(P ⊓ B.comap f) + (finrank K W - finrank K B) := by
  set g : P →ₗ[K] W ⧸ B := (B.mkQ ∘ₗ f).domRestrict P with hg
  have hker : (LinearMap.ker g).map P.subtype = P ⊓ B.comap f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Subtype.exists,
      exists_and_right, exists_eq_right, Submodule.mem_inf, Submodule.mem_comap, hg,
      LinearMap.domRestrict_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, h⟩, fun ⟨hx, h⟩ ↦ ⟨hx, h⟩⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : finrank K (LinearMap.range g) ≤ finrank K (W ⧸ B) := Submodule.finrank_le _
  have h3 : finrank K (W ⧸ B) + finrank K B = finrank K W := B.finrank_quotient_add_finrank
  have h4 : finrank K ↥(P ⊓ B.comap f) = finrank K (LinearMap.ker g) := by
    rw [← hker, Submodule.finrank_map_subtype_eq]
  omega

/-- A subspace cut out by finitely many local constraints `f i x ∈ B i` has dimension at
least the dimension of the ambient space minus the sum of the codimensions of the `B i`. -/
theorem finrank_le_finrank_iInf_comap_add_sum {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, Module.Finite K (W i)]
    (f : ∀ i, M →ₗ[K] W i) (B : ∀ i, Submodule K (W i)) (s : Finset ι) :
    finrank K M ≤ finrank K ↥(⨅ i ∈ s, (B i).comap (f i)) +
      ∑ i ∈ s, (finrank K (W i) - finrank K (B i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (⨅ i ∈ (∅ : Finset ι), (B i).comap (f i)) = ⊤ :=
      iInf₂_eq_top.mpr fun i hi ↦ absurd hi (Finset.notMem_empty i)
    rw [h0, finrank_top]
    simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha, inf_comm]
    have := finrank_le_finrank_inf_comap_add (⨅ i ∈ s, (B i).comap (f i)) (f a) (B a)
    omega

end Constraints

/-! ### Tanner codes -/

variable {V : Type*} (G : SimpleGraph V)

/-- The letters of a word on the edges of `G` that sit on the edges at the vertex `v`. -/
def localView (v : V) : (G.edgeSet → K) →ₗ[K] (G.incidenceSet v → K) :=
  LinearMap.funLeft K K fun e ↦ ⟨e.val, G.incidenceSet_subset v e.property⟩

@[simp]
theorem localView_apply (v : V) (x : G.edgeSet → K) (e : G.incidenceSet v) :
    localView G v x e = x ⟨e.val, G.incidenceSet_subset v e.property⟩ :=
  rfl

/-- The Tanner code of the graph `G` with local code `B v` at the vertex `v`: the words on
the edges of `G` whose letters at every vertex form a word of the local code (Trivedi,
NAT7038 Recap, Definition 2.1; NAT3045 (2026), Part 2, Definition 6.8).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/tanner>
Error Correction Zoo: <https://errorcorrectionzoo.org/c/expander> -/
def tannerCode (B : ∀ v, LinearCode K (G.incidenceSet v)) : LinearCode K G.edgeSet :=
  ⨅ v, (B v).comap (localView G v)

variable {G}

theorem mem_tannerCode {B : ∀ v, LinearCode K (G.incidenceSet v)} {x : G.edgeSet → K} :
    x ∈ tannerCode G B ↔ ∀ v, localView G v x ∈ B v := by
  simp [tannerCode]

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- The dimension of a Tanner code is at least the number of edges minus the total number of
local checks (Trivedi, NAT7038 Recap, remark after Definition 2.1). -/
theorem card_edgeSet_le_finrank_tannerCode_add (B : ∀ v, LinearCode K (G.incidenceSet v)) :
    #G.edgeFinset ≤ finrank K (tannerCode G B) + ∑ v, (G.degree v - finrank K (B v)) := by
  have h := finrank_le_finrank_iInf_comap_add_sum (K := K) (M := G.edgeSet → K)
    (fun v ↦ localView G v) B Finset.univ
  have hE : finrank K (G.edgeSet → K) = #G.edgeFinset := by
    rw [Module.finrank_pi, SimpleGraph.edgeFinset, Set.toFinset_card]
  have hI : ∀ v, finrank K (G.incidenceSet v → K) = G.degree v := fun v ↦ by
    rw [Module.finrank_pi, ← G.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset,
      Set.toFinset_card]
  have hinf : (⨅ v ∈ (Finset.univ : Finset V), (B v).comap (localView G v)) =
      tannerCode G B := iInf_congr fun v ↦ iInf_pos (Finset.mem_univ v)
  rw [hinf, hE] at h
  simpa only [hI] using h

omit [DecidableEq V] in
/-- For a `Δ`-regular graph with local codes of dimension `k`, the Tanner code has dimension
at least `|E| - |V| (Δ - k)` where `2 |E| = Δ |V|`; dividing by `Δ |V|` this is the rate
bound `r ≥ 2 r_B - 1` of Trivedi, NAT7038 Recap, Lemma 2.3. -/
theorem mul_card_le_two_mul_finrank_tannerCode_add {Δ k : ℕ} (hG : G.IsRegularOfDegree Δ)
    (B : ∀ v, LinearCode K (G.incidenceSet v)) (hB : ∀ v, finrank K (B v) = k) :
    Δ * Fintype.card V ≤ 2 * finrank K (tannerCode G B) + 2 * (Fintype.card V * (Δ - k)) := by
  have h := card_edgeSet_le_finrank_tannerCode_add B
  simp only [hG.degree_eq, hB, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have hE := G.sum_degrees_eq_twice_card_edges
  simp only [hG.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hE
  have hE' : Δ * Fintype.card V = Fintype.card V * Δ := Nat.mul_comm _ _
  omega

omit [DecidableEq V] in
/-- **Distance of Tanner codes on expanders** (Trivedi, NAT7038 Recap, Lemma 2.3; NAT3045
(2026), Part 2, Theorem 6.10; Sipser–Spielman): on a `Δ`-regular `lam`-spectral expander, if
every nonzero word of every local code has weight at least `d`, then every nonzero word of
the Tanner code has weight at least `|V| d (d - lam) / (2 Δ)`. In terms of the relative
distances, `ε ≥ ε_B (ε_B - lam / Δ)`. -/
theorem le_hammingNorm_of_mem_tannerCode [DecidableEq K] {Δ d : ℕ} {lam : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode K (G.incidenceSet v)}
    (hB : ∀ v, ∀ y ∈ B v, y ≠ 0 → d ≤ hammingNorm y)
    {x : G.edgeSet → K} (hx : x ∈ tannerCode G B) (hx0 : x ≠ 0) :
    (Fintype.card V : ℝ) * d * (d - lam) / (2 * Δ) ≤ hammingNorm x := by
  classical
  -- the subgraph of the edges on which `x` is nonzero
  obtain ⟨S, hS⟩ : ∃ S : Set (Sym2 V), S = {e | ∃ h : e ∈ G.edgeSet, x ⟨e, h⟩ ≠ 0} := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph V, H = SimpleGraph.fromEdgeSet S := ⟨_, rfl⟩
  have : DecidableRel H.Adj := Classical.decRel _
  have hSmem : ∀ e, e ∈ S ↔ ∃ h : e ∈ G.edgeSet, x ⟨e, h⟩ ≠ 0 := fun e ↦ by
    rw [hS, Set.mem_ofPred_eq]
  have hSG : S ⊆ G.edgeSet := fun e he ↦ ((hSmem e).mp he).1
  have hHedge : H.edgeSet = S := by
    rw [hH, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    exact fun he ↦ G.not_isDiag_of_mem_edgeSet (hSG he)
  have hHG : H ≤ G := by
    intro a b hab
    have : s(a, b) ∈ H.edgeSet := hab
    rw [hHedge] at this
    exact hSG this
  -- the weight of `x` is the number of edges of `H`
  have hcard : hammingNorm x = #H.edgeFinset := by
    have : H.edgeFinset = (Finset.univ.filter fun e : G.edgeSet ↦ x e ≠ 0).image Subtype.val := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, hHedge, hSmem, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, exists_and_right,
        exists_eq_right]
    rw [this, Finset.card_image_of_injective _ Subtype.val_injective, hammingNorm]
  -- the degree of `v` in `H` is the weight of the local view at `v`
  have hdegree : ∀ v, H.degree v = hammingNorm (localView G v x) := by
    intro v
    have : H.incidenceFinset v =
        (Finset.univ.filter fun e : G.incidenceSet v ↦ localView G v x e ≠ 0).image
          Subtype.val := by
      ext e
      simp only [SimpleGraph.mem_incidenceFinset, Finset.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro hinc
        have he : e ∈ H.edgeSet := H.incidenceSet_subset v hinc
        simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq] at hinc
        rw [hHedge, hSmem] at he
        obtain ⟨h, hne⟩ := he
        have hm : e ∈ G.incidenceSet v := by
          simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
          exact ⟨h, hinc.2⟩
        exact ⟨hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      · rintro ⟨hm, hne⟩
        have hm' := hm
        simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq] at hm'
        simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, hHedge, hSmem]
        exact ⟨⟨hm'.1, (Finset.mem_filter.mp hne).2⟩, hm'.2⟩
    rw [← H.card_incidenceFinset_eq_degree, this,
      Finset.card_image_of_injective _ Subtype.val_injective, hammingNorm]
  have hdeg : ∀ v, H.degree v = 0 ∨ d ≤ H.degree v := by
    intro v
    rw [hdegree v]
    by_cases h0 : localView G v x = 0
    · left; simp [h0]
    · right; exact hB v _ (mem_tannerCode.mp hx v) h0
  have hne : H ≠ ⊥ := by
    intro hbot
    have h0 : hammingNorm x = 0 := by
      rw [hcard]
      simp [hbot]
    exact hx0 (hammingNorm_eq_zero.mp h0)
  rw [hcard]
  exact hexp.le_card_edgeFinset_of_degree hG hlam hHG hne hdeg

end Finite

end LinearCode
