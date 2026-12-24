/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind
import FTQCLean.Binary.CycleGeneration

/-!
# The union-find decoder corrects when the grown clusters have small radius

Theorem 1 of Delfosse–Nickerson (arXiv:1709.06218v3) for `s > 0` needs that the grown erasure,
together with the support of the error, supports no nontrivial logical operator. The printed
argument derives this from a diameter bound, which does not suffice
(`docs/paper-gaps/dn_cluster_diameter.tex`). This file states the correct sufficient condition:
a centre in each component of `D = ufErasure ∪ supp z` from which every edge `{u, v}` of `D` has
`dist(c, u) + dist(c, v) + 1 < d` and open vertices of one component have
`dist(c, o) + dist(c, o') < d` (`uf_corrects_of_dist`). Theorem 1 itself is
`UnionFind.uf_corrects` in `FTQCLean/Binary/UnionFindTheorem.lean`, with centres in the
subdivided graph, where a centre may be the midpoint of an edge.

Source: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, Theorem 1 (the reduction is not a
statement of the source).
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- **The union-find decoder corrects the error when the grown clusters have small radius.**
Let every relative cycle of weight below `d` lie in `S`, and let `D` be the grown erasure
together with the support of the error `z`. If each component of the graph of `D` has a centre
`c` with `dist(c, u) + dist(c, v) + 1 < d` for its edges `{u, v}` and `dist(c, o) + dist(c, o') < d`
for its open vertices, every complete run of the peeling loop on a spanning relative forest of
the grown erasure returns a correction `C` with `z + C ∈ S`. -/
theorem uf_corrects_of_dist {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → hammingNorm w < d → w ∈ S)
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    (c : V → V)
    (hreach : ∀ v, (LabelledCycles.graph ends
      (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0))).Reachable (c v) v)
    (hc : ∀ f ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0),
      c (ends f).1 = c (ends f).2)
    (hdE : ∀ f ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0),
      (LabelledCycles.graph ends (ufErasure ends O (relBd ends O z) ε ∪
          univ.filter (z · ≠ 0))).dist (c (ends f).1) (ends f).1 +
        (LabelledCycles.graph ends (ufErasure ends O (relBd ends O z) ε ∪
          univ.filter (z · ≠ 0))).dist (c (ends f).2) (ends f).2 + 1 < d)
    (hdO : ∀ o o', O o → O o' → c o = c o' →
      (LabelledCycles.graph ends (ufErasure ends O (relBd ends O z) ε ∪
          univ.filter (z · ≠ 0))).dist (c o) o +
        (LabelledCycles.graph ends (ufErasure ends O (relBd ends O z) ε ∪
          univ.filter (z · ≠ 0))).dist (c o') o' < d)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S :=
  uf_corrects_of hF hs (fun _ hw hw0 => mem_of_dist hd c hreach hc hdE hdO hw hw0) hrun

end UnionFind
