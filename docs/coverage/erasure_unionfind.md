# Coverage of the peeling and union-find decoders (Delfosse–Zémor, Delfosse–Nickerson)

**Status.** Working ledger for tracking issue #190, written 2026-12-09.

Sources:

- **DZ**: N. Delfosse and G. Zémor, *Linear-time maximum likelihood decoding of surface codes over
  the quantum erasure channel*, arXiv:1703.01517v1 (the only arXiv version), Phys. Rev. Research
  2, 033042 (2020). Read from the arXiv HTML rendering of v1. The paper has no numbered sections;
  numbered items are Lemmas 1–2, Theorems 1–2, Algorithms 1–2.
- **DN**: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
  codes*, arXiv:1709.06218v3, Quantum 5, 595 (2021). Read from the arXiv HTML rendering of v3,
  Sections 1–5. Numbered items in Sections 1–5: Lemma 1, Theorem 1, Algorithms 1–2.

Status values: **done** (Lean declaration named, statement read against the source),
**restricted** (a narrower or differently phrased Lean statement exists; the restriction is
named), **open**, **excluded** (reason given).

## The model shared by the Lean files

A graph is `ends : E → V × V` (parallel edges and loops allowed), as in
`BoundedSurface.Cellulation`; a set of open vertices `O` stands for the open boundary vertices
of DZ's "Surfaces with boundaries" (they carry no `X_v`). A `Z` error is `z : E → F2`, its
syndrome the relative boundary `Peeling.relBd ends O z`. `O = ∅` is the closed-surface case.
The `X` part is the same statement on the dual graph; no file instantiates the dual yet.

## DZ, arXiv:1703.01517v1

| Item | Status | Lean |
|---|---|---|
| Model: syndrome `σ = ∂(A)`, restricted to non-open vertices | **done** | `Peeling.relBd` (`FTQCLean/Binary/Peeling.lean`) |
| Erasure channel: uniform Pauli on erased qubits | **done** (as a counting model) | `ErasureML.count`, `ErasureML.success`: posterior probabilities as counts over the errors supported in the erasure, all equally likely |
| Lemma 1: any consistent coset `P̃S`, `P̃ ⊂ ℰ`, is a most likely coset | **done**, for any stabilizer code (the source's remark) | `ErasureML.count_le_count`, `ErasureML.count_eq_card` (all consistent cosets equally likely), decoder form `ErasureML.success_le_success` (`FTQCLean/Binary/ErasureML.lean`) |
| Lemma 2: leaf alternative (R1)/(R2) | **done** | `Peeling.relBd_eq_of_isLeaf` |
| Algorithm 1, step 1: spanning forest of `ℰ` | **restricted** | `Peeling.spans_of_maximal` (a maximal relative forest in `ℰ` spans it), `Peeling.exists_spans`, and a greedy construction in any edge order: `Peeling.greedyForest`, `Peeling.greedyForest_spans` (`FTQCLean/Binary/SpanningForest.lean`). The breadth-first tree growth of the source is an instance of the greedy rule for a particular order; the search itself is not formalized. The proofs of Theorems 1–2 use only maximality. |
| Algorithm 1, step 3: peeling with rules R1/R2 | **done** | `Peeling.Step`, `Peeling.Run` (any order of the leaves) |
| Algorithm 2: open vertices as seeds, pendant vertices non-open | **done** for the peeling loop | `Peeling.IsLeaf.notOpen`; the seed condition is replaced by relative independence (`Peeling.IsForest`), which forbids paths between open vertices inside the forest |
| Theorem 1/2, existence and uniqueness of `A ⊂ F_ℰ` with `∂A = σ` | **done** | `Peeling.existsUnique_of_spans` |
| Theorem 1/2, peeling finds `A`, independently of the leaf order; peeling completes | **done** | `Peeling.Run.correct`, `Peeling.Run.eq_of_isForest`, `Peeling.exists_isLeaf` (progress, by a rank count), `Peeling.exists_run`, `Peeling.peeling_decoder` |
| Theorem 1/2, maximum likelihood | **done** | `Peeling.peeling_isML` (`FTQCLean/Binary/PeelingML.lean`) |
| Theorem 1/2, linear running time | **excluded** | no cost model; the source's argument is informal |
| Instance on the toric code, `Z` part | **done** | `Toric.relBd_toricEnds` (the graph's relative boundary is `Toric.boundary`), `Toric.toric_peeling_isML` (`FTQCLean/Codes/Quantum/ToricErasure.lean`) |
| Theorem 2 on surface codes with boundaries (`BoundedSurface.Cellulation.code R S`, open vertices `R`), `Z` part | **done** | `Cellulation.relBd_apply_eq` (relative boundary = `X`-check syndrome extended by zero), `Cellulation.mem_C_X_dual_iff_relBd`, `Cellulation.surface_peeling_isML` (`FTQCLean/Codes/Quantum/BoundedSurfaceErasure.lean`) |
| Toric code: `X` part (plaquette graph) and the joint statement for a uniform Pauli on the erasure | **done** | `Toric.plaquetteEnds`, `Toric.relBd_plaquetteEnds` (relative boundary = `Toric.plaquetteBoundary`), `Toric.toric_peeling_isML_X`, `Toric.toric_peeling_isML_pauli` (pairs `(x, z)` in the erasure; syndrome `Toric.pauliSyndrome`; stabilizers `C_X × C_Z`) (`FTQCLean/Codes/Quantum/ToricErasurePauli.lean`) |
| Surfaces with boundaries: `X` part on the dual cellulation, and the joint statement | **done** | `Cellulation.surface_peeling_isML_X`, `Cellulation.surface_peeling_isML_pauli` (syndrome `Cellulation.pauliSyndrome`), `Cellulation.surface_uf_corrects_erasure_X`, `Cellulation.surface_uf_corrects_pauli_erasure` (`ε.card < d ≤` distance) (`FTQCLean/Codes/Quantum/BoundedSurfaceErasure.lean`), from `Cellulation.code_dual` |

## DN, arXiv:1709.06218v3

| Item | Status | Lean |
|---|---|---|
| Lemma 1: connected `ε`, `σ ⊂ V(ε)`; realisable in `ε` iff `|σ|` even | **done** | `Peeling.realisable_iff_of_reachable` (`FTQCLean/Binary/ClusterParity.lean`); the source gives no proof ("straightforward") |
| Lemma 1, form used by the decoder, with open vertices | **done** (generalization; the source states the torus only) | `Peeling.realisable_of_components`, converse `Peeling.components_of_realisable` |
| Algorithm 1: odd clusters grow by half-edges, fusion, stop when no odd cluster | **done** | `UnionFind.halfGraph`, `IsOdd`, `grow`, `finalHalves`, `ufErasure` (`FTQCLean/Binary/UnionFind.lean`). Clusters meeting an open vertex do not grow: the source does not state a boundary rule |
| Algorithm 1: the growth stops with no odd cluster | **done** | `UnionFind.not_isOdd_of_grow_eq` (an odd cluster always has a half-edge to grow), `not_isOdd_finalHalves`, `grow_finalHalves` (fixed point after `2|E|` rounds) |
| Algorithm 1, step 8: peeling returns a consistent correction | **done** | `UnionFind.realisable_ufErasure`, `UnionFind.uf_consistent` |
| Theorem 1, `t + 2s < d`, case `s = 0` (`t < d` erasures) | **done** | `UnionFind.uf_corrects_erasure`; `d` enters by its meaning (every relative cycle of weight `< d` is a stabilizer). Toric instance with `d = L`: `Toric.toric_uf_corrects_erasure` (`Z`), `Toric.toric_uf_corrects_erasure_X`, `Toric.toric_uf_corrects_pauli_erasure` (Pauli); surfaces with boundaries, `d ≤ d_Z`: `Cellulation.surface_uf_corrects_erasure` |
| Theorem 1, `t + 2s < d`, case `s > 0` | **done** (generalization: any finite graph with open vertices; the source states the torus) | `UnionFind.uf_corrects` (`FTQCLean/Binary/UnionFindTheorem.lean`); `d` enters by its meaning, `s` is the number of edges of the error outside the erasure. The printed diameter argument has a gap and is replaced by a different route (`docs/paper-gaps/dn_cluster_diameter.tex`, resolved): the phase invariant of the growth, so that each new half-edge is grown by one odd cluster (`UnionFind.phaseInv_iterate`, `UnionFind.reachable_of_mem_grow`, `FTQCLean/Binary/UnionFindPhase.lean`); a radius bound `t + 2s` in half-edges about vertex or midpoint centres (`UnionFind.exists_center_finalHalves`, `FTQCLean/Binary/UnionFindClusterRadius.lean`, from `SimpleGraph.exists_center_of_pieces`); and the fundamental-cycle argument in the subdivided graph (`UnionFind.mem_of_center_halves`, `FTQCLean/Binary/UnionFindSubdivision.lean`), through `UnionFind.uf_corrects_of`. Instances: `Toric.toric_uf_corrects`, `Toric.toric_uf_corrects_X`, `Toric.toric_uf_corrects_pauli` (`d = L`); `Cellulation.surface_uf_corrects`, `surface_uf_corrects_X`, `surface_uf_corrects_pauli` (`FTQCLean/Codes/Quantum/UnionFindInstances.lean`) |
| (supporting, not in the source) a set of edges whose components have small radius supports only stabilizer relative cycles | **done** | `Peeling.mem_of_centers` (fundamental-cycle generation), `Peeling.mem_of_dist` (`FTQCLean/Binary/CycleGeneration.lean`) |
| "after at most `s` rounds of growth" (`2s` half-edge rounds) | **done** | `UnionFind.grow_iterate_fixed`, `finalHalves_eq_iterate` (`FTQCLean/Binary/UnionFindRounds.lean`), with `s` the number of edges of the error outside the erasure. Key step: `exists_grow_of_isOdd` (every odd cluster grows a half-edge of the error) |
| Algorithm 2, Union–Find data structure, `O(n α(n))` | **excluded** | complexity, no cost model |
| Section 5 (weighted growth), Section 6 (numerics, 2+1D) | **excluded** for now | numerics; the 2+1D version would sit on the spacetime graphs of `FT/Counting` |
