/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Nullstellensatz

/-!
# The Alon–Tarsi theorem

Let `E` be a digraph on a finite vertex set `V` (a finset of arcs `(u, v)`). Its graph polynomial
is `P = ∏_{(u, v) ∈ E} (X u - X v)`.

* `graphPoly_eq`, `coeff_graphPoly`: expanding `P` over the sets `F ⊆ E` of reversed arcs, the
  coefficient of `x^t` is `∑_{F : outVec F = t} (-1)^{|F|}`.
* `coeff_graphPoly_outdeg`: reversing `F` preserves out-degrees iff `F` is Eulerian, so the
  coefficient of `x^{outdeg E}` is `EE - EO`, the number of even minus odd Eulerian subsets.
* `exists_coloring` (**Alon–Tarsi**): if `EE ≠ EO`, then lists `L v` of size `> outdeg v`
  admit a colouring `x v ∈ L v` with `x u ≠ x v` on every arc. The proof is the Combinatorial
  Nullstellensatz applied to `P`, whose total degree is `|E| = deg x^{outdeg E}`.
* `exists_coloring_of_bipartite`, `exists_coloring_of_bipartite'`: in an orientation of a
  bipartite graph every Eulerian subset has even size, so `EE - EO = EE ≥ 1` (the empty set),
  and lists of size `outdeg + 1` suffice.

## References

* N. Alon, M. Tarsi, *Colorings and orientations of graphs*, Combinatorica 12 (1992).
-/

open Finset MvPolynomial

namespace AlonTarsi

variable {V : Type*} [DecidableEq V]

/-- The graph polynomial `∏_{(u, v) ∈ E} (X u - X v)` of a digraph `E`. -/
noncomputable def graphPoly (R : Type*) [CommRing R] (E : Finset (V × V)) : MvPolynomial V R :=
  ∏ e ∈ E, (X e.1 - X e.2)

/-- The out-degree vector after reversing the arcs of `F ⊆ E`. -/
noncomputable def outVec (E F : Finset (V × V)) : V →₀ ℕ :=
  ∑ e ∈ F, Finsupp.single e.2 1 + ∑ e ∈ E \ F, Finsupp.single e.1 1

/-- The out-degree vector of `E` itself. -/
noncomputable def outdeg (E : Finset (V × V)) : V →₀ ℕ := ∑ e ∈ E, Finsupp.single e.1 1

lemma sum_single_apply (s : Finset (V × V)) (g : V × V → V) (v : V) :
    (∑ e ∈ s, Finsupp.single (g e) 1 : V →₀ ℕ) v = #{e ∈ s | g e = v} := by
  rw [Finset.sum_apply', card_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [Finsupp.single_apply]

omit [DecidableEq V] in
lemma prod_X (R : Type*) [CommRing R] (s : Finset (V × V)) (g : V × V → V) :
    ∏ e ∈ s, (X (g e) : MvPolynomial V R) = monomial (∑ e ∈ s, Finsupp.single (g e) 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- Expansion of the graph polynomial over subsets of reversed arcs. -/
theorem graphPoly_eq (R : Type*) [CommRing R] (E : Finset (V × V)) :
    graphPoly R E = ∑ F ∈ E.powerset, C ((-1 : R) ^ #F) * monomial (outVec E F) (1 : R) := by
  rw [graphPoly]
  have h : ∀ e ∈ E, (X e.1 - X e.2 : MvPolynomial V R) = -X e.2 + X e.1 :=
    fun e _ => by ring
  rw [prod_congr rfl h, prod_add]
  refine sum_congr rfl fun F _ => ?_
  rw [prod_neg, prod_X R F (fun e => e.2), prod_X R (E \ F) (fun e => e.1), outVec,
    mul_assoc, monomial_mul_monomial, one_mul]
  simp only [map_pow, map_neg, map_one]


/-- The coefficient of `x^t` in the graph polynomial is the signed count of arc sets whose
reversal produces out-degree vector `t`. -/
theorem coeff_graphPoly (R : Type*) [CommRing R] (E : Finset (V × V)) (t : V →₀ ℕ) :
    (graphPoly R E).coeff t = ∑ F ∈ E.powerset with outVec E F = t, (-1 : R) ^ #F := by
  rw [graphPoly_eq, coeff_sum, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  rw [coeff_C_mul, coeff_monomial]
  split_ifs <;> simp

/-- `F ⊆ E` is *Eulerian* if every vertex has equal in- and out-degree in `F`. -/
def IsEulerian (F : Finset (V × V)) : Prop := ∀ v, #{e ∈ F | e.1 = v} = #{e ∈ F | e.2 = v}

instance [Fintype V] (F : Finset (V × V)) : Decidable (IsEulerian F) := by
  unfold IsEulerian; infer_instance

lemma outVec_eq_outdeg_iff {E F : Finset (V × V)} (hF : F ⊆ E) :
    outVec E F = outdeg E ↔ IsEulerian F := by
  rw [Finsupp.ext_iff]
  refine forall_congr' fun v => ?_
  rw [outVec, outdeg, Finsupp.add_apply, sum_single_apply, sum_single_apply, sum_single_apply]
  have hsplit : #{e ∈ E | e.1 = v} = #{e ∈ F | e.1 = v} + #{e ∈ E \ F | e.1 = v} := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset hF]
  rw [hsplit]
  omega

/-- **The Alon–Tarsi coefficient**: the coefficient of `x^{outdeg E}` in the graph polynomial
equals `EE - EO`, the number of even minus odd Eulerian arc subsets. -/
theorem coeff_graphPoly_outdeg [Fintype V] (R : Type*) [CommRing R] (E : Finset (V × V)) :
    (graphPoly R E).coeff (outdeg E) =
      ∑ F ∈ E.powerset with IsEulerian F, (-1 : R) ^ #F := by
  rw [coeff_graphPoly]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (outVec_eq_outdeg_iff h1).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (outVec_eq_outdeg_iff h1).mpr h2⟩


omit [DecidableEq V] in
lemma degree_outdeg (E : Finset (V × V)) : (outdeg E).degree = #E := by
  rw [outdeg, map_sum]
  simp [Finsupp.degree_single]

omit [DecidableEq V] in
lemma totalDegree_graphPoly_le (R : Type*) [CommRing R] [Nontrivial R] (E : Finset (V × V)) :
    (graphPoly R E).totalDegree ≤ #E := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ e ∈ E, (X e.1 - X e.2 : MvPolynomial V R).totalDegree ≤ ∑ _e ∈ E, 1 :=
        sum_le_sum fun e _ => (totalDegree_sub _ _).trans
          (max_le (totalDegree_X _).le (totalDegree_X _).le)
    _ = #E := by rw [sum_const, smul_eq_mul, mul_one]

/-- **The Alon–Tarsi theorem**: if a digraph `E` has a different number of even and odd
Eulerian arc subsets (as an element of a field `K`), then for any lists `L v ⊆ K` with
`|L v| > outdeg v` there is a colouring `x v ∈ L v` with `x u ≠ x v` for every arc `(u, v)`. -/
theorem exists_coloring [Fintype V] {K : Type*} [Field K] (E : Finset (V × V))
    (hE : (∑ F ∈ E.powerset with IsEulerian F, (-1 : K) ^ #F) ≠ 0)
    (L : V → Finset K) (hL : ∀ v, outdeg E v < #(L v)) :
    ∃ x : V → K, (∀ v, x v ∈ L v) ∧ ∀ e ∈ E, x e.1 ≠ x e.2 := by
  have hc : (graphPoly K E).coeff (outdeg E) ≠ 0 := by rwa [coeff_graphPoly_outdeg]
  have hdeg : (graphPoly K E).totalDegree = (outdeg E).degree := by
    refine le_antisymm ((totalDegree_graphPoly_le K E).trans (degree_outdeg E).ge) ?_
    exact le_totalDegree (mem_support_iff.mpr hc)
  obtain ⟨x, hx, hne⟩ :=
    combinatorial_nullstellensatz_exists_eval_nonzero (graphPoly K E) (outdeg E) hc hdeg L hL
  refine ⟨x, hx, fun e he heq => hne ?_⟩
  rw [graphPoly, map_prod]
  refine prod_eq_zero he ?_
  simp [heq]

/-- In a digraph whose underlying graph is bipartite, every Eulerian arc set has even size. -/
lemma even_card_of_isEulerian [Finite V] {E F : Finset (V × V)} (hF : F ⊆ E) (c : V → Bool)
    (hc : ∀ e ∈ E, c e.1 ≠ c e.2) (hEu : IsEulerian F) : Even #F := by
  have := Fintype.ofFinite V
  have h1 : #F = #{e ∈ F | c e.1 = true} + #{e ∈ F | c e.2 = true} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext e
      simp only [mem_filter, mem_union]
      constructor
      · intro he
        have := hc e (hF he)
        cases h : c e.1 <;> simp_all
      · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
    · refine disjoint_filter.mpr fun e he h1 h2 => hc e (hF he) ?_
      rw [h1, h2]
  have h2 : ∀ g : V × V → V, #{e ∈ F | c (g e) = true} =
      ∑ v ∈ univ.filter (fun v => c v = true), #{e ∈ F | g e = v} := by
    intro g
    rw [card_eq_sum_card_fiberwise (f := g) (t := univ.filter (fun v => c v = true))]
    · refine sum_congr rfl fun v hv => ?_
      congr 1
      ext e
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      constructor
      · rintro ⟨⟨he, -⟩, h⟩; exact ⟨he, h⟩
      · rintro ⟨he, h⟩; exact ⟨⟨he, h ▸ hv⟩, h⟩
    · intro e he
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
      exact he.2
  rw [h1, h2 (fun e => e.1), h2 (fun e => e.2)]
  rw [sum_congr rfl fun v _ => hEu v]
  exact ⟨_, rfl⟩

omit [DecidableEq V] in
/-- **Alon–Tarsi for bipartite graphs**: if `E` is an orientation of a bipartite graph, then
lists of sizes `outdeg v + 1` admit a proper list colouring. -/
theorem exists_coloring_of_bipartite [Finite V] {K : Type*} [Field K] [CharZero K]
    (E : Finset (V × V)) (c : V → Bool) (hc : ∀ e ∈ E, c e.1 ≠ c e.2)
    (L : V → Finset K) (hL : ∀ v, outdeg E v < #(L v)) :
    ∃ x : V → K, (∀ v, x v ∈ L v) ∧ ∀ e ∈ E, x e.1 ≠ x e.2 := by
  classical
  have := Fintype.ofFinite V
  refine exists_coloring E ?_ L hL
  have h : ∑ F ∈ E.powerset with IsEulerian F, (-1 : K) ^ #F =
      ∑ F ∈ E.powerset with IsEulerian F, (1 : K) := by
    refine sum_congr rfl fun F hF => ?_
    simp only [mem_filter, mem_powerset] at hF
    exact (even_card_of_isEulerian hF.1 c hc hF.2).neg_one_pow
  rw [h, sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
  refine card_ne_zero.mpr ⟨∅, ?_⟩
  simp only [mem_filter, mem_powerset, empty_subset, true_and]
  intro v
  simp


omit [DecidableEq V] in
/-- **Alon–Tarsi for bipartite graphs**, with colours from an arbitrary type: if `E` orients a
bipartite graph, lists `L v` with `|L v| > outdeg v` admit a proper list colouring. -/
theorem exists_coloring_of_bipartite' [Finite V] {α : Type*}
    (E : Finset (V × V)) (c : V → Bool) (hc : ∀ e ∈ E, c e.1 ≠ c e.2)
    (L : V → Finset α) (hL : ∀ v, outdeg E v < #(L v)) :
    ∃ x : V → α, (∀ v, x v ∈ L v) ∧ ∀ e ∈ E, x e.1 ≠ x e.2 := by
  classical
  have := Fintype.ofFinite V
  set T := univ.biUnion L
  let f : α → ℚ := fun a => if h : a ∈ T then ((T.equivFin ⟨a, h⟩ : ℕ) : ℚ) else 0
  have hf : Set.InjOn f T := by
    intro a ha b hb hab
    simp only [f, mem_coe.mp ha, mem_coe.mp hb, dite_true, Nat.cast_inj] at hab
    have := T.equivFin.injective (Fin.ext hab)
    exact congrArg Subtype.val this
  have hLT : ∀ v, L v ⊆ T := fun v => subset_biUnion_of_mem L (mem_univ v)
  obtain ⟨y, hy, hne⟩ := exists_coloring_of_bipartite (K := ℚ) E c hc (fun v => (L v).image f)
    (fun v => by rw [card_image_of_injOn (hf.mono (hLT v))]; exact hL v)
  have hpre : ∀ v, ∃ a ∈ L v, f a = y v := fun v => mem_image.mp (hy v)
  choose x hx hfx using hpre
  refine ⟨x, hx, fun e he heq => hne e he ?_⟩
  rw [← hfx, ← hfx, heq]

end AlonTarsi
