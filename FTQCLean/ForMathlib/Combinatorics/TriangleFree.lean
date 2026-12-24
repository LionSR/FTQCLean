/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Janson
import FTQCLean.ForMathlib.Combinatorics.TriangleIntersecting

/-!
# The probability that a random graph is triangle-free

In the random graph `G(n, p)` each edge of `K_n` is present independently with probability `p`.
Let `μ = C(n, 3) p³` be the expected number of triangles. The Harris inequality and Janson's
inequality give

`(1 - p³)^{C(n, 3)} ≤ Pr[G(n, p) is triangle-free] ≤ exp (-μ + (3/2) C(n, 3) (n - 3) p⁵)`.

For `p = c / n` the two exponents agree to leading order, so
`Pr[triangle-free] = exp (-c³/6 + o(1))`.

**Counting.** A `k`-set contains `C(k, 2)` edges (`TriangleFree.card_inside`). Two distinct
triangles share an edge exactly when they share two vertices. Their union then spans `5` edges,
so `Pr[both present] = p⁵`. A triangle shares an edge with at most `3 (n - 3)` others: the
shared pair and the new vertex determine the other triangle.

## Main results

* `TriangleFree.pr_triangleFree_le`: Janson's upper bound.
* `TriangleFree.le_pr_triangleFree`: the Harris lower bound.

## References

* S. Janson, T. Łuczak and A. Ruciński, *Random Graphs*, §2.2 and §3.1.
* N. Alon and J. Spencer, *The Probabilistic Method*, §8.1.
-/

open Finset Real Janson TriangleIntersecting

namespace TriangleFree

variable {n : ℕ}

/-- The endpoints of an edge. -/
def ends (e : Edge n) : Finset (Fin n) := {e.val.1, e.val.2}

theorem card_ends (e : Edge n) : (ends e).card = 2 := card_pair e.property.ne

theorem ends_injective : Function.Injective (ends (n := n)) := by
  intro p q h
  have h1 : p.val.1 ∈ ends q := h ▸ mem_insert_self _ _
  have h2 : p.val.2 ∈ ends q := h ▸ mem_insert_of_mem (mem_singleton_self _)
  have h3 : q.val.1 ∈ ends p := h.symm ▸ mem_insert_self _ _
  simp only [ends, mem_insert, mem_singleton] at h1 h2 h3
  have hp := p.property
  have hq := q.property
  rw [Fin.lt_def] at hp hq
  apply Subtype.ext
  ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp only [Fin.ext_iff] at h1 h2 h3 <;> omega

/-- The edges inside the vertex set `t`. -/
def inside (t : Finset (Fin n)) : Finset (Edge n) := univ.filter fun e => ends e ⊆ t

theorem image_ends_inside (t : Finset (Fin n)) : (inside t).image ends = powersetCard 2 t := by
  ext s
  simp only [mem_image, inside, mem_filter, mem_univ, true_and, mem_powersetCard]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨he, card_ends e⟩
  · rintro ⟨hs, hcard⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hcard
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨⟨(x, y), hlt⟩, hs, rfl⟩
    · exact ⟨⟨(y, x), hlt⟩, by rw [ends, pair_comm]; exact hs, by rw [ends, pair_comm]⟩

/-- A `k`-set contains `C(k, 2)` edges. -/
theorem card_inside (t : Finset (Fin n)) : (inside t).card = t.card.choose 2 := by
  rw [← card_image_of_injective _ ends_injective, image_ends_inside, card_powersetCard]

theorem inside_inter (t t' : Finset (Fin n)) : inside t ∩ inside t' = inside (t ∩ t') := by
  ext e
  simp [inside, subset_inter_iff]

/-- Two distinct triangles with a common edge share exactly two vertices. -/
theorem card_inter_eq_two {t t' : Finset (Fin n)} (ht : t.card = 3) (ht' : t'.card = 3)
    (hne : t ≠ t') (hd : ¬Disjoint (inside t) (inside t')) : (t ∩ t').card = 2 := by
  rw [not_disjoint_iff_nonempty_inter, inside_inter] at hd
  obtain ⟨e, he⟩ := hd
  have h2 : 2 ≤ (t ∩ t').card := by
    rw [← card_ends e]
    exact card_le_card (mem_filter.1 he).2
  have h3 : (t ∩ t').card < 3 := by
    rw [← ht]
    refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left fun h => hne ?_)
    exact eq_of_subset_of_card_le (h ▸ inter_subset_right) (by rw [ht, ht'])
  omega

/-- The union of the edge sets of two triangles sharing an edge has `5` edges. -/
theorem card_inside_union {t t' : Finset (Fin n)} (ht : t.card = 3) (ht' : t'.card = 3)
    (hne : t ≠ t') (hd : ¬Disjoint (inside t) (inside t')) :
    (inside t ∪ inside t').card = 5 := by
  have h := card_union_add_card_inter (inside t) (inside t')
  rw [inside_inter, card_inside, card_inside, card_inside, ht, ht',
    card_inter_eq_two ht ht' hne hd] at h
  norm_num at h
  omega

/-- A triangle shares an edge with at most `3 (n - 3)` other triangles. -/
theorem card_neighbours_le {t : Finset (Fin n)} (ht : t.card = 3) (S : Finset (Finset (Fin n)))
    (hS : ∀ t' ∈ S, t'.card = 3 ∧ t ≠ t' ∧ ¬Disjoint (inside t) (inside t')) :
    S.card ≤ 3 * (n - 3) := by
  have hmaps : ∀ t' ∈ S, (t ∩ t', t' \ t) ∈ powersetCard 2 t ×ˢ powersetCard 1 (univ \ t) := by
    intro t' ht'
    obtain ⟨h3, hne, hd⟩ := hS t' ht'
    have h2 := card_inter_eq_two ht h3 hne hd
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨inter_subset_left, h2⟩,
      mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩⟩
    have h4 := card_sdiff_add_card_inter t' t
    rw [inter_comm t' t, h2, h3] at h4
    change #(t' \ t) = 1
    omega
  have hinj : Set.InjOn (fun t' => (t ∩ t', t' \ t)) S := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter a t, ← sdiff_union_inter b t, inter_comm a, inter_comm b, h.1, h.2]
  calc S.card ≤ (powersetCard 2 t ×ˢ powersetCard 1 (univ \ t)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = 3 * (n - 3) := by
        rw [card_product, card_powersetCard, card_powersetCard, ht, card_sdiff_of_subset
          (subset_univ _), card_univ, Fintype.card_fin, ht]
        simp

/-- The triangles of `K_n`. -/
abbrev Tri (n : ℕ) := {t : Finset (Fin n) // t.card = 3}

theorem card_tri : Fintype.card (Tri n) = n.choose 3 := by
  rw [Fintype.card_subtype, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard,
    card_univ, Fintype.card_fin]

/-- The edge sets of the triangles. -/
def triEdges (t : Tri n) : Finset (Edge n) := inside t.val

theorem pr_congr {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}
    {E F : (V → Bool) → Prop} [DecidablePred E] [DecidablePred F] (h : ∀ x, E x ↔ F x) :
    pr p E = pr p F := by
  unfold pr ex ind
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : E x
  · simp [hx, (h x).1 hx]
  · simp [hx, mt (h x).2 hx]

variable {p : ℝ}

theorem pr_hit_tri (t : Tri n) : pr (fun _ => p) (hit triEdges t) = p ^ 3 := by
  rw [pr_hit, prod_const, triEdges, card_inside, t.property]
  rfl

theorem pr_hit_hit {t t' : Tri n} (hne : t ≠ t') (hd : ¬Disjoint (triEdges t) (triEdges t')) :
    pr (fun _ => p) (fun x => hit triEdges t x ∧ hit triEdges t' x) = p ^ 5 := by
  have hne' : t.val ≠ t'.val := fun h => hne (Subtype.ext h)
  rw [pr_congr (E := fun x => hit triEdges t x ∧ hit triEdges t' x)
    (F := hit (fun _ : Unit => triEdges t ∪ triEdges t') ()) fun x => by
      simp only [hit, forall_mem_union]]
  rw [pr_hit, prod_const, triEdges, triEdges, card_inside_union t.property t'.property hne' hd]

/-- **Janson's bound for triangles.** -/
theorem pr_triangleFree_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pr (fun _ : Edge n => p) (avoid triEdges univ) ≤
      exp (-(n.choose 3 * p ^ 3) + n.choose 3 * (3 * (n - 3 : ℕ)) * p ^ 5 / 2) := by
  refine (janson triEdges (fun _ => hp0) (fun _ => hp1)).trans (exp_le_exp.2 ?_)
  simp only [pr_hit_tri, sum_const, card_univ, card_tri, nsmul_eq_mul]
  have hD : ∀ t : Tri n, ∑ t', D triEdges (fun _ => p) t t' ≤ (3 * (n - 3 : ℕ)) * p ^ 5 := by
    intro t
    calc ∑ t', D triEdges (fun _ => p) t t'
        = ∑ t' ∈ univ.filter (fun t' : Tri n => t ≠ t' ∧ ¬Disjoint (triEdges t) (triEdges t')),
            p ^ 5 := by
          rw [sum_filter]
          refine sum_congr rfl fun t' _ => ?_
          unfold D
          split_ifs with h
          · exact pr_hit_hit h.1 h.2
          · rfl
      _ ≤ (3 * (n - 3 : ℕ)) * p ^ 5 := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 5)
          have := card_neighbours_le t.property
            ((univ.filter fun t' : Tri n => t ≠ t' ∧ ¬Disjoint (triEdges t) (triEdges t')).map
              (Function.Embedding.subtype _)) (fun t' ht' => by
                obtain ⟨u, hu, rfl⟩ := mem_map.1 ht'
                rw [mem_filter] at hu
                exact ⟨u.property, fun h => hu.2.1 (Subtype.ext h), hu.2.2⟩)
          rw [card_map] at this
          exact_mod_cast this
  have := sum_le_sum fun t (_ : t ∈ univ) => hD t
  rw [sum_const, card_univ, card_tri, nsmul_eq_mul] at this
  linarith

/-- **Harris's bound for triangles.** -/
theorem le_pr_triangleFree (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p ^ 3) ^ n.choose 3 ≤ pr (fun _ : Edge n => p) (avoid triEdges univ) := by
  have := prod_le_pr_avoid (triEdges (n := n)) (fun _ => hp0) (fun _ => hp1) univ
  simp only [pr_hit_tri, prod_const, card_univ, card_tri] at this
  exact this

end TriangleFree
