/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomRun
import FTQCLean.Codes.Quantum.BoundedSurfaceMatching
import FTQCLean.Codes.Quantum.ToricMatchingReduction

/-!
# Matching decoders in `O(L⁶)` elementary operations

Gottesman L16911–16915: Edmonds' algorithm runs in polynomial time, `O(m³)` for `m` defects in
its best general version; at a constant error rate `m = O(L²)` on a surface of linear size `L`,
so decoding takes time `O(L⁶)`.

Here the decoders of §17.2.1 run Algorithm 17.6 as the computable function
`Edmonds.Blossom.Impl.run`, whose code counts its elementary operations under the cost model of
`FTQCLean.Binary.BlossomRun`, and route the pairs of the matching found. The count is that of the
matching, given the list of defects and the weights of the graph.

## Main statements

* `Toric.decode_via_run`: on the `L × L` torus the routed chain has the measured syndrome and
  minimum weight, and the matching takes at most `20000 L⁶` operations.
* `BoundedSurface.Cellulation.defects_runDecoder`,
  `BoundedSurface.Cellulation.hammingNorm_runDecoder_le`: on a surface with rough boundaries the
  decoder removes every defect with a chain of least weight;
  `BoundedSurface.Cellulation.runDecoder_cost_le`: the matching on the boundary graph of the `2 m`
  copies of `m` defects takes at most `160000 m³` operations.
* `BoundedSurface.Cellulation.runCost_le`: if the surface has at most `c L²` vertices, the count
  `160000 m³` is at most `160000 c³ L⁶`.
-/

open Finset Edmonds

namespace Toric

variable {L : ℕ}

/-- Edmonds' algorithm on the complete graph of the defects of `s`, listed by `vs`, with weights
`2 L² + 1 - d` and root `r`: the final arrays and the operations taken. -/
noncomputable def matchRun (hL : 2 ≤ L) (s : Site L → F2) (vs : List (Defect s)) (r : Defect s) :
    Costed (Blossom.Impl.Conc (Defect s)) :=
  Blossom.Impl.run completeEdges (fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) vs r

/-- **Toric decoding in `20000 L⁶` operations** (Gottesman L16911–16914). For an even syndrome `s`
with a defect `r` and a list `vs` of its defects, run Algorithm 17.6 on the complete graph of the
defects with weights `2 L² + 1 - d` and route the pairs of the matching found: the chain has
syndrome `s` and minimum Hamming weight, and the matching takes at most `20000 L⁶` elementary
operations. There are at most `L²` defects, so the cubic bound `20000 m³` of
`Edmonds.Blossom.Impl.run_cost_le` gives `20000 L⁶`. -/
theorem decode_via_run (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) (r : Defect s)
    {vs : List (Defect s)} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) :
    boundary (correctionOfPairs (pairsOf (matchRun hL s vs r).val.abs.M)) = s ∧
      (∀ e, boundary e = s →
        hammingNorm (correctionOfPairs (pairsOf (matchRun hL s vs r).val.abs.M)) ≤
          hammingNorm e) ∧
      (matchRun hL s vs r).cost ≤ 20000 * L ^ 6 := by
  have h2 : Fintype.card (Defect s) ≤ L ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [Site, sq])
  have hd := decode_via_maxWeight hL hs (Blossom.Impl.run_isMaxWeight
    (w := fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) completeEdges_loopless hvs hnd r)
  refine ⟨hd.1, hd.2, ?_⟩
  calc (matchRun hL s vs r).cost ≤ 20000 * Fintype.card (Defect s) ^ 3 :=
        Blossom.Impl.run_cost_le completeEdges_loopless hvs hnd r
    _ ≤ 20000 * (L ^ 2) ^ 3 := by gcongr
    _ = 20000 * L ^ 6 := by ring

end Toric

namespace BoundedSurface

namespace Cellulation

variable {V : Type} {E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F)

/-- The weights of the boundary graph of §17.2.1 (Gottesman L16901–16908): `C = |E| + 2` minus
the distance between two defects, or between a defect and the rough boundaries `R`, with unit
edge costs. -/
noncomputable def boundaryWeight (R D : Finset V) : Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}) → ℚ :=
  fun e ↦ ((Fintype.card E : ℚ) + 2) -
    boundaryCost (defectDist K.ends 1 D) (defectRoughDist K.ends 1 R D) e

/-- **The matching decoder with Edmonds' algorithm** (Gottesman L16901–16912): run Algorithm
17.6 with root `r` on the boundary graph of the `m` defects `D`, its nodes listed by `vs`, then
route the pairs of the matching found and send the other defects to the nearest rough boundary.
The operations counted are those of the matching. -/
noncomputable def runDecoder (R D : Finset V) (vs : List ({v // v ∈ D} ⊕ {v // v ∈ D}))
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : Costed (E → F2) :=
  ⟨routePairing K.ends (1 : E → ℚ) R D
      (pullPairing (Blossom.Impl.run boundaryGraph (K.boundaryWeight R D) vs r).val.abs.M),
    (Blossom.Impl.run boundaryGraph (K.boundaryWeight R D) vs r).cost⟩

variable {K} {R : Finset V}

/-- **The decoder removes every defect** (Gottesman L16908–16912). -/
theorem defects_runDecoder {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : K.defects R (K.runDecoder R D vs r).val = D :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.Impl.run_isMaxWeight boundaryGraph_loopless hvs hnd r)).1

/-- **The decoder finds a lowest-weight correction** (Gottesman L16908–16912): the routed chain
has least Hamming weight among all chains with the measured defects. -/
theorem hammingNorm_runDecoder_le {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})} (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) {z' : E → F2} (hz' : K.defects R z' = D) :
    hammingNorm (K.runDecoder R D vs r).val ≤ hammingNorm z' :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.Impl.run_isMaxWeight boundaryGraph_loopless hvs hnd r)).2 z' hz'

omit [Fintype V] in
/-- **`O(m³)` operations** (Gottesman L16911–16912): the matching of the decoder on the boundary
graph of the `2 m` copies of `m` defects takes at most `20000 (2 m)³ = 160000 m³` elementary
operations. -/
theorem runDecoder_cost_le {D : Finset V} {vs : List ({v // v ∈ D} ⊕ {v // v ∈ D})}
    (hvs : ∀ v, v ∈ vs) (hnd : vs.Nodup) (r : {v // v ∈ D} ⊕ {v // v ∈ D}) :
    (K.runDecoder R D vs r).cost ≤ 160000 * D.card ^ 3 := by
  calc (K.runDecoder R D vs r).cost
      ≤ 20000 * Fintype.card ({v // v ∈ D} ⊕ {v // v ∈ D}) ^ 3 :=
        Blossom.Impl.run_cost_le boundaryGraph_loopless hvs hnd r
    _ = 160000 * D.card ^ 3 := by rw [Fintype.card_sum, Fintype.card_coe]; ring

omit [DecidableEq V] in
/-- **`O(L⁶)` operations at linear size `L`** (Gottesman L16912–16914): the defects are vertices,
so if the surface has at most `c L²` vertices, the `160000 m³` operations of the matching number
at most `160000 c³ L⁶`. -/
theorem runCost_le (D : Finset V) {c L : ℕ} (hV : Fintype.card V ≤ c * L ^ 2) :
    160000 * D.card ^ 3 ≤ 160000 * c ^ 3 * L ^ 6 := by
  have h : D.card ≤ c * L ^ 2 := (Finset.card_le_univ D).trans hV
  calc 160000 * D.card ^ 3 ≤ 160000 * (c * L ^ 2) ^ 3 := by gcongr
    _ = 160000 * c ^ 3 * L ^ 6 := by ring

end Cellulation

end BoundedSurface
