/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.MatchingDecoderReduction
import FTQCLean.Codes.Quantum.BoundedSurfaceErasure
import FTQCLean.Codes.Quantum.ToricMatching

/-!
# Matching decoding of surface codes with boundaries and of the toric code

Gottesman's §17.2.1 decodes a surface code by minimum-weight matching, matching defects to each
other and, on a surface with rough boundaries, to the boundary. This file applies the decoder of
`FTQCLean.Binary.MatchingDecoder` to the surface code with boundaries
`BoundedSurface.Cellulation.code R S` (open vertices the collapsed rough boundaries `R`) and to the
toric code (no open vertices).

## Main results

* `BoundedSurface.Cellulation.matching_corrects`: for a surface code with boundaries, the
  matching decoder corrects every `Z` error `z` with `2|z| < d ≤ d_Z`: for every maximum-weight
  matching of the corrected boundary graph, the chain routed along it returns `z` to the
  stabilizer.
* `BoundedSurface.Cellulation.matching_corrects_X`: the `X` part, on the dual cellulation.
* `Toric.boundary_eq_bd`, `Toric.pairCost_eq_pairDist`: on the torus, the vertex syndrome is the
  boundary in the graph of the lattice, and the toric distance is the graph distance.
* `Toric.decode_via_maxWeight`: on the torus, every maximum-weight matching of the complete defect
  graph, with weights `C > 2 L²` minus the distance, gives a chain of minimum weight with the
  measured syndrome, which corrects every error with `2|e| < L`.

**Corrected (false-source, boundary graph):** the boundary graph of the reduction is the
corrected one (`Edmonds.boundaryGraph`, virtual nodes pairwise joined), not the printed one,
which fails (`MatchingDecoder.printedBoundaryGraph_fails`); documented in
`docs/paper-gaps/gottesman_boundary_matching.tex`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.1.4 and §17.2.1 (pdftotext lines 16814–16912); E. Dennis, A. Kitaev, A. Landahl and
J. Preskill, arXiv:quant-ph/0110143, §5.1.
-/

open Finset Edmonds Peeling MatchingDecoder

namespace BoundedSurface.Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  [DecidableEq E] (K : Cellulation V E F) (R : Finset V) (S : Finset F)

omit [DecidableEq E] in
/-- **The matching decoder corrects `Z` errors of weight below half the distance** (§17.2.1 with
§17.1.4). Let `d ≤ d_Z` and let `z` be a `Z` error with `2|z| < d`. For `C` larger than
`m (|E| + 1)`, `m` the number of defects, every maximum-weight matching of the corrected boundary
graph with the weights `C - d` gives a chain `c` (shortest paths between paired defects, and from
the other defects to a nearest rough boundary) with `z + c` a `Z` stabilizer. -/
theorem matching_corrects {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).zDistance) {z : E → F2}
    (hz : 2 * hammingNorm z < d) {C : ℚ}
    (hC : Fintype.card (Defect (relBd K.ends (· ∈ R) z)) * ((Fintype.card E : ℚ) + 1) < C)
    {M : Finset (Sym2 (Defect (relBd K.ends (· ∈ R) z) ⊕ Defect (relBd K.ends (· ∈ R) z)))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost
      (defectDist K.ends (relBd K.ends (· ∈ R) z))
      (defectBdist K.ends (· ∈ R) (relBd K.ends (· ∈ R) z)) e) M) :
    z + chainOf K.ends (· ∈ R) (pullPairing M) ∈ (K.code R S).C_Z := by
  obtain ⟨hs, hmin⟩ := chainOf_pullPairing_minimum rfl hC hM
  have hw := hmin z rfl
  refine CSSCode.le_zDistance_iff.mp hd _ ((K.mem_C_X_dual_iff_relBd R S _).2 ?_) ?_
  · rw [map_add, hs, F2.vec_add_self]
  · have := hammingNorm_add_le z (chainOf K.ends (· ∈ R) (pullPairing M))
    omega

omit [DecidableEq E] in
/-- **The matching decoder corrects `X` errors of weight below half the distance.** The syndrome
of an `X` error is its relative boundary in the dual cellulation, with the smooth boundaries `S`
open; the decoder is the one of `matching_corrects` on the dual cellulation. -/
theorem matching_corrects_X {d : ℕ} (hd : (d : ℕ∞) ≤ (K.code R S).xDistance) {x : E → F2}
    (hx : 2 * hammingNorm x < d) {C : ℚ}
    (hC : Fintype.card (Defect (relBd K.sides (· ∈ S) x)) * ((Fintype.card E : ℚ) + 1) < C)
    {M : Finset (Sym2 (Defect (relBd K.sides (· ∈ S) x) ⊕ Defect (relBd K.sides (· ∈ S) x)))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost
      (defectDist K.sides (relBd K.sides (· ∈ S) x))
      (defectBdist K.sides (· ∈ S) (relBd K.sides (· ∈ S) x)) e) M) :
    x + chainOf K.sides (· ∈ S) (pullPairing M) ∈ (K.code R S).C_X :=
  K.dual.matching_corrects S R hd hx hC hM

end BoundedSurface.Cellulation

namespace Toric

variable {L : ℕ}

/-- The toric vertex syndrome is the boundary in the graph whose edge `q` joins the two ends
`edgeEnds q`. -/
theorem boundary_eq_bd : (boundary : (Edge L → F2) →ₗ[F2] (Site L → F2)) = bd edgeEnds := by
  refine LinearMap.pi_ext fun q x => ?_
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · simp
  · rw [boundary_single_edge, bd_single]
    rfl

/-- **The toric distance is the graph distance.** The weight `pairCost a b` of a shortest chain
with boundary `{a, b}` on the torus is the distance from `a` to `b` in the graph of the lattice
(`edgeEnds`). -/
theorem pairCost_eq_pairDist (hL : 2 ≤ L) (a b : Site L) :
    pairCost a b = pairDist edgeEnds a b := by
  have hb : ∀ w : Edge L → F2, bd edgeEnds w = boundary w := fun w => by rw [boundary_eq_bd]
  have hle : pairDist edgeEnds a b ≤ pairCost a b :=
    pairDist_le_hammingNorm ((hb _).trans (boundary_pairCorrection a b))
  have hr := reachable_of_pairDist_lt
    (hle.trans_lt (Nat.lt_succ_of_le (hammingNorm_le_card_fintype (x := pairCorrection a b))))
  exact le_antisymm ((pairCorrection_minimal hL a b ((hb _).symm.trans (bd_pathVec hr))).trans
    (hammingNorm_pathVec_le a b)) hle

/-- **Decoding the toric code by maximum-weight matching** (§17.2.1 without boundaries). For a `Z`
error `e` and `C > 2 L²`, every maximum-weight matching of the complete graph on the defects of
`boundary e`, with weights `C` minus the distance in the torus (`pairCost_eq_pairDist`), gives a
chain routed along shortest paths with syndrome `boundary e` and minimum weight among all chains
with that syndrome. If `2|e| < L` it corrects `e`. This is
`MatchingDecoder.chainOf_minimum_of_isMaxWeight_complete` on the torus. -/
theorem decode_via_maxWeight (hL : 2 ≤ L) (e : Edge L → F2) {C : ℚ}
    (hC : (2 * L ^ 2 : ℚ) < C) {M : Finset (Sym2 (Defect (boundary e)))}
    (hM : IsMaxWeight completeEdges (fun f => C - defectDist edgeEnds (boundary e) f) M) :
    boundary (chainOf edgeEnds (fun _ => False) M) = boundary e ∧
      (∀ e', boundary e' = boundary e →
        hammingNorm (chainOf edgeEnds (fun _ => False) M) ≤ hammingNorm e') ∧
      (2 * hammingNorm e < L → e + chainOf edgeEnds (fun _ => False) M ∈ (toricCode L hL).C_Z) := by
  have hd : ∀ f ∈ (completeEdges : Finset (Sym2 (Defect (boundary e)))),
      defectDist edgeEnds (boundary e) f < C := fun f _ => by
    induction f using Sym2.ind with
    | mk a b =>
      have hc : Fintype.card (Edge L) = 2 * L ^ 2 := by simp [Edge, Site]; ring
      have h : pairCost a.val b.val ≤ 2 * L ^ 2 := hc ▸ hammingNorm_le_card_fintype
      rw [defectDist_mk, ← pairCost_eq_pairDist hL]
      exact (Nat.cast_le.2 h).trans_lt (by exact_mod_cast hC)
  have h := chainOf_minimum_of_isMaxWeight_complete (ends := edgeEnds) (O := fun _ => False)
    (fun _ h => h) (w₀ := e) (by rw [boundary_eq_bd]) hd hM
  have hb : ∀ z : Edge L → F2, relBd edgeEnds (fun _ => False) z = boundary z := fun z => by
    rw [boundary_eq_bd]
  simp only [hb] at h
  refine ⟨h.1, fun e' he' => h.2 e' he', fun hsmall => ?_⟩
  exact corrects_of_weight_le hL h.1 (h.2 e rfl) hsmall

end Toric
