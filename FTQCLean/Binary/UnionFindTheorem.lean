/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindClusterRadius
import FTQCLean.Binary.UnionFindSubdivision

/-!
# Theorem 1 of Delfosse–Nickerson: the union-find decoder corrects `t + 2s < d`

Delfosse and Nickerson (arXiv:1709.06218v3, Theorem 1): if `t + 2s < d`, the union-find
decoder (Algorithm 1) corrects any combination of `t` erasures and `s` errors. Here the graph is
any finite graph with open vertices (`ends`, `O`), `t = |ε|` is the number of erased edges and
`s` is the number of edges of the error `z` outside the erasure; `d` enters by its meaning: every
relative cycle of weight below `d` lies in the stabilizer space `S`.

The printed proof bounds the diameter of the grown clusters, which does not imply that they
support no nontrivial logical operator; the statement is proved here by a different route,
recorded in `docs/paper-gaps/dn_cluster_diameter.tex`: a radius bound in half-edges, kept along
the growth by a parity invariant (`UnionFind.exists_center_finalHalves`), and the
fundamental-cycle argument in the subdivided graph (`UnionFind.mem_of_center_halves`).

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3 (Quantum 5, 595 (2021)), Theorem 1. The source states the torus;
clusters meeting an open vertex do not grow, as in `UnionFind.grow`.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- **Theorem 1 of Delfosse–Nickerson: the union-find decoder corrects every combination of `t`
erasures and `s` errors with `t + 2s < d`.** Let every relative cycle of weight below `d` lie in
`S`. If the error `z` has `s` edges outside the erasure `ε` and `|ε| + 2s < d`, every complete
run of the peeling loop on a spanning relative forest of the grown erasure returns a correction
`C` with `z + C ∈ S`. -/
theorem uf_corrects {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → hammingNorm w < d → w ∈ S)
    (htd : ε.card + 2 * #(univ.filter (z · ≠ 0) \ ε) < d)
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  classical
  refine uf_corrects_of hF hs (fun w hw hw0 => ?_) hrun
  refine mem_of_center_halves hd _ htd (exists_center_finalHalves (ends := ends) (O := O) z ε)
    (fun e he => ?_) hw0
  have he' : e ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) := by
    by_contra h
    exact he (hw e h)
  rcases Finset.mem_union.1 he' with he' | he'
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 he'
    exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
  · exact ⟨Finset.mem_union_right _ (Finset.mem_product.2 ⟨he', mem_univ _⟩),
      Finset.mem_union_right _ (Finset.mem_product.2 ⟨he', mem_univ _⟩)⟩

end UnionFind
