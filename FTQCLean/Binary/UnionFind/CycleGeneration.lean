/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ClusterParity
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
  -- a sum over the edges of `w` of vectors at the ends is weighted by the boundary of `w`
  have hsum : ∀ τ : V → E → F2,
      ∑ f, w f • (τ (ends f).1 + τ (ends f).2) = ∑ v, bd ends w v • τ v := by
    intro τ
    simp only [bd_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [mul_smul, ← Finset.smul_sum, EndpointPairing.mark, add_smul, Finset.sum_add_distrib]
  -- `σ v` is the vector of a chosen open vertex with the same centre as `v`; the ends of an edge
  -- have the same one, so these cancel
  let σ : V → E → F2 := fun v => if h : ∃ o, O o ∧ c o = c v then π h.choose else 0
  have hσ : ∑ v, bd ends w v • σ v = 0 := by
    rw [← hsum]
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hf : f ∈ D
    · rw [show σ (ends f).1 = σ (ends f).2 by simp only [σ, hc f hf], F2.vec_add_self, smul_zero]
    · rw [hw f hf, zero_smul]
  have hr : ∑ v, bd ends w v • π v ∈ S := by
    rw [← add_zero (∑ v, _), ← hσ, ← Finset.sum_add_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    rw [← smul_add]
    by_cases hv : O v
    · have h : ∃ o, O o ∧ c o = c v := ⟨v, hv, rfl⟩
      simp only [σ, dite_eq_left h]
      exact Submodule.smul_mem _ _ (hopen _ _ hv h.choose_spec.1 h.choose_spec.2.symm)
    · have := congrFun hw0 v
      rw [relBd_eq_ite, ite_eq_right hv] at this
      rw [show bd ends w v = 0 from this, zero_smul]
      exact S.zero_mem
  have : w = ∑ f, w f • (π (ends f).1 + π (ends f).2 + Pi.single f 1) +
      ∑ v, bd ends w v • π v := by
    rw [← hsum, Finset.sum_congr rfl fun f _ => smul_add (w f) _ _, Finset.sum_add_distrib,
      ← hwsum, add_right_comm, F2.vec_add_self, zero_add]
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
        · rw [h1, h2, EndpointPairing.mark_comm]
      rw [this, mark_add_mark]
    · change _ ≤ q.length + 1
      have := hammingNorm_add_le (Pi.single i (1 : F2) : E → F2) z
      have := hammingNorm_single_le i (1 : F2)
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
    rw [map_add, map_add, hπbd, hπbd, bd_single, hc f hf, EndpointPairing.mark_comm (c (ends f).2)
      (ends f).1,
      mark_add_mark, F2.vec_add_self]
    rfl
  · have h1 := hammingNorm_add_le (π (ends f).1 + π (ends f).2) (Pi.single f (1 : F2))
    have h2 := hammingNorm_add_le (π (ends f).1) (π (ends f).2)
    have h3 := hammingNorm_single_le f (1 : F2)
    have h4 := hπwt (ends f).1
    have h5 := hπwt (ends f).2
    have h6 := hdE f hf
    omega
  · refine relBd_eq_zero_of fun v hv => ?_
    rw [map_add, hπbd, hπbd, hoo, EndpointPairing.mark_comm (c o') o, mark_add_mark]
    have h1 : v ≠ o := fun h => hv (h ▸ ho)
    have h2 : v ≠ o' := fun h => hv (h ▸ ho')
    simp [EndpointPairing.mark, h1, h2]
  · have h1 := hammingNorm_add_le (π o) (π o')
    have h4 := hπwt o
    have h5 := hπwt o'
    have h6 := hdO o o' ho ho' hoo
    omega

end Peeling
