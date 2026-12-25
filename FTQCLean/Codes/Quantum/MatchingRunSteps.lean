/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomRun
import FTQCLean.Codes.Quantum.BoundedSurfaceMatching
import FTQCLean.Codes.Quantum.ToricMatchingReduction

/-!
# Matching decoders with a cubic number of steps of Edmonds' algorithm

Gottesman L16911–16915: Edmonds' algorithm runs in polynomial time, `O(m³)` for `m` defects in
its best general version; at a constant error rate `m = O(L²)` on a surface of linear size `L`,
so decoding takes time `O(L⁶)`.

Here the decoders of §17.2.1 run Algorithm 17.6 as the iterated step function
`Edmonds.Blossom.run` for a fixed number of steps and route the pairs of the matching found.

## Main statements

* `Toric.decode_via_run`: on the `L × L` torus, `48 L⁶` steps suffice for any syndrome: the
  routed chain has the measured syndrome and minimum weight.
* `BoundedSurface.Cellulation.defects_runDecoder`,
  `BoundedSurface.Cellulation.hammingNorm_runDecoder_le`: on a surface with rough boundaries,
  `180 m³` steps on the boundary graph of `2 m` nodes suffice for `m ≥ 1` defects.
* `BoundedSurface.Cellulation.runSteps_le`: if the surface has at most `c L²` vertices, the step
  count `180 m³` is at most `180 c³ L⁶`.

**Scope restriction (cost model):** as in `FTQCLean.Binary.BlossomRun`, one unit is one step of
Algorithm 17.6, not one elementary operation; the book's `O(m³)` and `O(L⁶)` count operations of
the best implementation of the algorithm, which is not formalized.
-/

open Finset Edmonds

namespace Toric

variable {L : ℕ}

/-- **Toric decoding in `48 L⁶` steps of Edmonds' algorithm** (Gottesman L16911–16914). For an
even syndrome `s` with a defect `r`, run Algorithm 17.6 for `48 L⁶` steps on the complete graph
of the defects with weights `2 L² + 1 - d` and route the pairs of the matching found: the chain
has syndrome `s` and minimum Hamming weight. There are at most `L²` defects, so the cubic step
bound `48 m³` of `Edmonds.Blossom.runBound_le` gives `48 L⁶`. -/
theorem decode_via_run (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0) (r : Defect s) :
    boundary (correctionOfPairs (pairsOf (Blossom.run completeEdges
        (fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) r (48 * L ^ 6)).M)) = s ∧
      ∀ e, boundary e = s → hammingNorm (correctionOfPairs (pairsOf (Blossom.run completeEdges
        (fun e ↦ (2 * L ^ 2 + 1 : ℚ) - defectDist hL s e) r (48 * L ^ 6)).M)) ≤
          hammingNorm e := by
  have h1 : 1 ≤ Fintype.card (Defect s) := Fintype.card_pos_iff.mpr ⟨r⟩
  have h2 : Fintype.card (Defect s) ≤ L ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simp [Site, sq])
  have hk : 4 * (Fintype.card (Defect s) + 1) ^ 2 * (2 * Fintype.card (Defect s) + 1) ≤
      48 * L ^ 6 :=
    calc _ ≤ 48 * Fintype.card (Defect s) ^ 3 := Blossom.runBound_le h1
      _ ≤ 48 * (L ^ 2) ^ 3 := by gcongr
      _ = 48 * L ^ 6 := by ring
  exact decode_via_maxWeight hL hs (Blossom.run_correct completeEdges_loopless r hk).1

end Toric

namespace BoundedSurface

namespace Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F)

/-- The weights of the boundary graph of §17.2.1 (Gottesman L16901–16908): `C = |E| + 2` minus
the distance between two defects, or between a defect and the rough boundaries `R`, with unit
edge costs. -/
noncomputable def boundaryWeight (R D : Finset V) : Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}) → ℚ :=
  fun e ↦ ((Fintype.card E : ℚ) + 2) -
    boundaryCost (defectDist K.ends 1 D) (defectRoughDist K.ends 1 R D) e

/-- **The matching decoder with a step counter** (Gottesman L16901–16912): run Algorithm 17.6
with root `r` for `180 m³` steps on the boundary graph of the `m` defects `D`, then route the
pairs of the matching found and send the other defects to the nearest rough boundary. -/
noncomputable def runDecoder (R D : Finset V) (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : E → F2 :=
  routePairing K.ends (1 : E → ℚ) R D
    (pullPairing (Blossom.run boundaryGraph (K.boundaryWeight R D) r (180 * D.card ^ 3)).M)

omit [Fintype V] [DecidableEq V] in
/-- `180 m³` steps exceed the step bound `4 (2 m + 1)² (4 m + 1)` on the `2 m` nodes of the
boundary graph, for `m ≥ 1`. -/
theorem runBound_boundaryGraph_le {D : Finset V} (r : {v // v ∈ D} ⊕ {v // v ∈ D}) :
    4 * (Fintype.card ({v // v ∈ D} ⊕ {v // v ∈ D}) + 1) ^ 2 *
      (2 * Fintype.card ({v // v ∈ D} ⊕ {v // v ∈ D}) + 1) ≤ 180 * D.card ^ 3 := by
  have hm : 1 ≤ D.card := by
    rcases r with a | a <;> exact Finset.card_pos.mpr ⟨a.val, a.property⟩
  rw [Fintype.card_sum, Fintype.card_coe]
  calc _ ≤ 4 * (3 * D.card) ^ 2 * (5 * D.card) := by gcongr <;> omega
    _ = 180 * D.card ^ 3 := by ring

variable {K} {R : Finset V}

/-- **The step-counted decoder removes every defect** (Gottesman L16908–16912). -/
theorem defects_runDecoder {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) : K.defects R (K.runDecoder R D r) = D :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.run_correct boundaryGraph_loopless r (runBound_boundaryGraph_le r)).1).1

/-- **The step-counted decoder finds a lowest-weight correction** (Gottesman L16908–16912):
after `180 m³` steps of Algorithm 17.6 on the boundary graph, the routed chain has least
Hamming weight among all chains with the measured defects. -/
theorem hammingNorm_runDecoder_le {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    (r : {v // v ∈ D} ⊕ {v // v ∈ D}) {z' : E → F2} (hz' : K.defects R z' = D) :
    hammingNorm (K.runDecoder R D r) ≤ hammingNorm z' :=
  (K.decode_via_boundary_maxWeight_card hz
    (Blossom.run_correct boundaryGraph_loopless r (runBound_boundaryGraph_le r)).1).2 z' hz'

omit [DecidableEq V] in
/-- **`O(L⁶)` steps at linear size `L`** (Gottesman L16912–16914): the defects are vertices, so
if the surface has at most `c L²` vertices, the `180 m³` steps of `runDecoder` number at most
`180 c³ L⁶`. -/
theorem runSteps_le (D : Finset V) {c L : ℕ} (hV : Fintype.card V ≤ c * L ^ 2) :
    180 * D.card ^ 3 ≤ 180 * c ^ 3 * L ^ 6 := by
  have h : D.card ≤ c * L ^ 2 := (Finset.card_le_univ D).trans hV
  calc 180 * D.card ^ 3 ≤ 180 * (c * L ^ 2) ^ 3 := by gcongr
    _ = 180 * c ^ 3 * L ^ 6 := by ring

end Cellulation

end BoundedSurface
