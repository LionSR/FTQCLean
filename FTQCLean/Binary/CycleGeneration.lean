/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.ClusterParity
import Mathlib.Combinatorics.SimpleGraph.Metric
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Relative cycles of a set of edges with small radius are stabilizers

The step of Theorem 1 of Delfosse–Nickerson (arXiv:1709.06218v3) that turns a size bound on the
grown clusters into correctness reads: the grown erasure "contains no nontrivial logical". The
printed argument uses a diameter bound, which does not suffice
(`docs/paper-gaps/dn_cluster_diameter.tex`). This file proves a correct replacement, by the
standard fundamental-cycle argument, without spanning trees.

Fix a set of edges `D`. Choose in each connected component of `D` a *centre* `c v` and, for each
vertex `v`, a vector `π v` inside `D` with boundary `{c v, v}` (a path from the centre). Every
relative cycle supported in `D` is the sum of the *fundamental cycles* `π u + π v + {f}` of its
edges `f = {u, v}` and of the vectors `π o + π o'` for pairs of open vertices in one component
(`mem_of_centers`). If these have weight below `d`, and every relative cycle of weight below `d`
lies in `S`, then every relative cycle supported in `D` lies in `S` (`mem_of_dist`), under the
conditions

* `dist(c, u) + dist(c, v) + 1 < d` for every edge `{u, v}` of `D`,
* `dist(c, o) + dist(c, o') < d` for open vertices `o, o'` of one component,

with distances in the graph of `D`. For a component of radius `ρ` about a vertex these hold when
`2ρ + 1 < d`; measuring the radius in half-edges, as the union-find decoder grows clusters, they
hold when the half-edge radius is below `d`.

## Main results

* `sum_even_mem`: an even number of vectors whose pairwise sums lie in `S` sums into `S`.
* `mem_of_centers`: the algebraic generation statement.
* `exists_pathVec`: a shortest path gives a vector of weight `dist` with two-point boundary.
* `mem_of_dist`: the metric form.

Source: the fundamental-cycle argument is standard; this is the statement needed to complete
the proof of Theorem 1 of N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3. It is not a
statement of the source.
-/

open Finset

namespace Peeling

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- An even number of vectors whose pairwise sums lie in `S` sums into `S`. -/
theorem sum_even_mem {ι : Type*} {S : Submodule F2 (E → F2)} (A : Finset ι)
    (hA : Even #A) (π : ι → E → F2) (hpair : ∀ a ∈ A, ∀ b ∈ A, π a + π b ∈ S) :
    ∑ a ∈ A, π a ∈ S := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨o, ho⟩
  · simp
  have hodd : Odd #(A.erase o) := by
    rw [card_erase_of_mem ho]
    obtain ⟨k, hk⟩ := hA
    have : 0 < #A := card_pos.2 ⟨o, ho⟩
    exact ⟨k - 1, by omega⟩
  have key : ∑ a ∈ A, π a = ∑ a ∈ A.erase o, (π a + π o) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.add_sum_erase A π ho, add_comm]
    congr 1
    obtain ⟨k, hk⟩ := hodd
    rw [hk, add_smul, one_smul, mul_comm, mul_smul, two_smul, F2.vec_add_self, smul_zero,
      zero_add]
  rw [key]
  exact Submodule.sum_mem _ fun a ha => hpair a (mem_of_mem_erase ha) o ho

omit [Fintype V] in
/-- **Generation of relative cycles by fundamental cycles.** Let `c` assign to each vertex a
centre, constant along the edges of `D`, and `π` a vector to each vertex. If the fundamental
cycle `π u + π v + {f}` of every edge `f = {u, v}` of `D`, and `π o + π o'` for open vertices with
the same centre, lie in `S`, then every relative cycle supported in `D` lies in `S`. -/
theorem mem_of_centers [Finite V] {S : Submodule F2 (E → F2)} {D : Finset E} (c : V → V)
    (π : V → E → F2)
    (hc : ∀ f ∈ D, c (ends f).1 = c (ends f).2)
    (hedge : ∀ f ∈ D, π (ends f).1 + π (ends f).2 + Pi.single f 1 ∈ S)
    (hopen : ∀ o o', O o → O o' → c o = c o' → π o + π o' ∈ S)
    {w : E → F2} (hw : w ∈ supp D) (hw0 : relBd ends O w = 0) : w ∈ S := by
  classical
  have := Fintype.ofFinite V
  -- the fundamental cycles of the edges of `w`
  have hγ : ∑ f, w f • (π (ends f).1 + π (ends f).2 + Pi.single f 1) ∈ S := by
    refine Submodule.sum_mem _ fun f _ => ?_
    by_cases hf : f ∈ D
    · exact Submodule.smul_mem _ _ (hedge f hf)
    · rw [hw f hf, zero_smul]; exact Submodule.zero_mem _
  have hwsum : w = ∑ f, w f • (Pi.single f (1 : F2) : E → F2) := by
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single e]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (mem_univ e) h
  -- the remainder is a combination of the `π v` with the boundary of `w` as coefficients
  have hrem : ∑ f, w f • (π (ends f).1 + π (ends f).2) = ∑ v, bd ends w v • π v := by
    simp only [bd_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [mul_smul, ← Finset.smul_sum, EndpointPairing.mark, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
    congr 1
    congr 1
    · rw [Finset.sum_eq_single (ends f).1]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
    · rw [Finset.sum_eq_single (ends f).2]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ _) h
  -- the boundary of `w` is supported on open vertices
  set T := univ.filter fun v => bd ends w v ≠ 0
  have hTO : ∀ v ∈ T, O v := by
    intro v hv
    by_contra hO
    have := congrFun hw0 v
    rw [relBd_eq_ite] at this
    simp only [hO, ↓reduceIte] at this
    exact (mem_filter.1 hv).2 this
  have hT : ∑ v, bd ends w v • π v = ∑ v ∈ T, π v := by
    rw [← Finset.sum_filter_of_ne (p := fun v => bd ends w v ≠ 0)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [F2.eq_one_of_ne_zero (mem_filter.1 hv).2, one_smul]
    · intro v _ h h0
      exact h (by rw [h0, zero_smul])
  -- each component carries an even number of vertices of `T`
  have heven : ∀ k, Even #(T.filter fun v => c v = k) := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff_even]
    have h1 : ((#(T.filter fun v => c v = k) : ℕ) : F2) =
        ∑ v ∈ univ.filter (fun v => c v = k), bd ends w v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.filter_filter]
      rw [← Finset.sum_filter_of_ne (s := univ.filter (fun v => c v = k))
        (p := fun v => bd ends w v ≠ 0)]
      · rw [Finset.filter_filter]
        refine Finset.sum_congr (by ext v; simp [and_comm]) fun v hv => ?_
        simp only [Nat.cast_one]
        exact (F2.eq_one_of_ne_zero (mem_filter.1 hv).2.2).symm
      · intro v _ h; exact h
    rw [h1]
    simp only [bd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, sum_mark]
    by_cases he : e ∈ D
    · simp only [mem_filter, mem_univ, true_and, hc e he]
      split_ifs <;> simp [F2.add_self]
    · rw [hw e he, zero_mul]
  have hr : ∑ v ∈ T, π v ∈ S := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := T.image c)
      (fun v hv => mem_image_of_mem c hv)]
    refine Submodule.sum_mem _ fun k _ => sum_even_mem _ (heven k) π fun a ha b hb => ?_
    obtain ⟨ha, hak⟩ := mem_filter.1 ha
    obtain ⟨hb, hbk⟩ := mem_filter.1 hb
    exact hopen a b (hTO a ha) (hTO b hb) (hak.trans hbk.symm)
  have hdecomp : ∑ f, w f • (π (ends f).1 + π (ends f).2 + Pi.single f 1) =
      ∑ v ∈ T, π v + w := by
    rw [show ∑ f, w f • (π (ends f).1 + π (ends f).2 + Pi.single f 1) =
        ∑ f, w f • (π (ends f).1 + π (ends f).2) + ∑ f, w f • (Pi.single f (1 : F2) : E → F2)
      from by simp only [smul_add, Finset.sum_add_distrib]]
    rw [hrem, hT, ← hwsum]
  have : w = ∑ f, w f • (π (ends f).1 + π (ends f).2 + Pi.single f 1) + ∑ v ∈ T, π v := by
    rw [hdecomp, add_comm (∑ v ∈ T, π v) w, add_assoc, F2.vec_add_self, add_zero]
  rw [this]
  exact Submodule.add_mem _ hγ hr

omit [Fintype V] [DecidableEq E] in
theorem relBd_eq_zero_of {z : E → F2} (h : ∀ v, ¬ O v → bd ends z v = 0) :
    relBd ends O z = 0 := by
  funext v
  rw [relBd_eq_ite]
  split_ifs with hv
  · rfl
  · exact h v hv

omit [DecidableEq V] [Fintype V] in
theorem hammingNorm_single_le (i : E) : hammingNorm (Pi.single i (1 : F2) : E → F2) ≤ 1 := by
  unfold hammingNorm
  refine (Finset.card_le_card fun e he => ?_).trans (Finset.card_singleton i).le
  rw [mem_singleton]
  by_contra h
  exact (mem_filter.1 he).2 (by simp [h])

omit [Fintype V] [DecidableEq E] in
/-- **A shortest path gives a short vector.** If `v` is reachable from `a` in the graph of `D`,
some vector supported in `D` of weight at most `dist a v` has boundary `{a, v}`. -/
theorem exists_pathVec {D : Finset E} {a v : V}
    (h : (LabelledCycles.graph ends D).Reachable a v) :
    ∃ p ∈ supp D, bd ends p = EndpointPairing.mark a v ∧
      hammingNorm p ≤ (LabelledCycles.graph ends D).dist a v := by
  classical
  obtain ⟨q, hq⟩ := h.exists_walk_length_eq_dist
  rw [← hq]
  clear hq h
  induction q with
  | nil => exact ⟨0, Submodule.zero_mem _, by rw [map_zero, mark_self], by simp⟩
  | @cons a b c hadj q ih =>
    obtain ⟨z, hz, hbd, hwt⟩ := ih
    obtain ⟨-, i, hi, hfp⟩ := hadj
    refine ⟨Pi.single i 1 + z, Submodule.add_mem _ (single_mem_supp hi 1) hz, ?_, ?_⟩
    · rw [map_add, bd_single, hbd]
      have : EndpointPairing.mark (ends i).1 (ends i).2 = EndpointPairing.mark a b := by
        unfold LabelledCycles.footprint at hfp
        rcases Sym2.eq_iff.1 hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, mark_comm]
      rw [this, mark_add_mark]
    · change _ ≤ q.length + 1
      have := hammingNorm_add_le (Pi.single i (1 : F2) : E → F2) z
      have := hammingNorm_single_le i
      omega

omit [Fintype V] [DecidableEq E] in
/-- **The metric form.** Let every relative cycle of weight below `d` lie in `S`. Choose in each
component of the graph of `D` a centre `c v` (reachable from `v`, constant along edges). If every
edge `{u, v}` of `D` has `dist(c, u) + dist(c, v) + 1 < d`, and open vertices `o, o'` with the same
centre have `dist(c, o) + dist(c, o') < d`, then every relative cycle supported in `D` lies in
`S`. -/
theorem mem_of_dist [Finite V] {S : Submodule F2 (E → F2)} {D : Finset E} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → hammingNorm w < d → w ∈ S) (c : V → V)
    (hreach : ∀ v, (LabelledCycles.graph ends D).Reachable (c v) v)
    (hc : ∀ f ∈ D, c (ends f).1 = c (ends f).2)
    (hdE : ∀ f ∈ D, (LabelledCycles.graph ends D).dist (c (ends f).1) (ends f).1 +
      (LabelledCycles.graph ends D).dist (c (ends f).2) (ends f).2 + 1 < d)
    (hdO : ∀ o o', O o → O o' → c o = c o' →
      (LabelledCycles.graph ends D).dist (c o) o + (LabelledCycles.graph ends D).dist (c o') o'
        < d)
    {w : E → F2} (hw : w ∈ supp D) (hw0 : relBd ends O w = 0) : w ∈ S := by
  classical
  choose π hπD hπbd hπwt using fun v => exists_pathVec (hreach v)
  refine mem_of_centers c π hc (fun f hf => hd _ ?_ ?_) (fun o o' ho ho' hoo => hd _ ?_ ?_) hw hw0
  · refine relBd_eq_zero_of fun v _ => ?_
    rw [map_add, map_add, hπbd, hπbd, bd_single, hc f hf, mark_comm (c (ends f).2) (ends f).1,
      mark_add_mark, F2.vec_add_self]
    rfl
  · have h1 := hammingNorm_add_le (π (ends f).1 + π (ends f).2) (Pi.single f (1 : F2))
    have h2 := hammingNorm_add_le (π (ends f).1) (π (ends f).2)
    have h3 := hammingNorm_single_le f
    have h4 := hπwt (ends f).1
    have h5 := hπwt (ends f).2
    have h6 := hdE f hf
    omega
  · refine relBd_eq_zero_of fun v hv => ?_
    rw [map_add, hπbd, hπbd, hoo, mark_comm (c o') o, mark_add_mark]
    have h1 : v ≠ o := fun h => hv (h ▸ ho)
    have h2 : v ≠ o' := fun h => hv (h ▸ ho')
    simp [EndpointPairing.mark, h1, h2]
  · have h1 := hammingNorm_add_le (π o) (π o')
    have h4 := hπwt o
    have h5 := hπwt o'
    have h6 := hdO o o' ho ho' hoo
    omega

end Peeling
