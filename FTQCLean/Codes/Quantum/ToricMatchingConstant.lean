/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricMatchingReduction

/-!
# The matching constant `C = 2L` for the toric code

In the reduction of §17.2.1 from toric decoding to maximum-weight matching, the edge between two
defects gets the weight `C - d`, where `d` is their toric distance and `C` exceeds every
distance. The book notes (§17.2.1, p. 336) that `C ≤ 2L` suffices on an `L × L` torus: two sites
are joined by a path of at most `L - 1` horizontal and `L - 1` vertical steps.

## Main results

* `Toric.hammingNorm_segment_le`: a segment of `n` steps has at most `n` edges.
* `Toric.pairCost_lt_two_mul`: every toric distance is below `2L`.
* `Toric.decode_via_maxWeight_two_mul`: decoding by maximum-weight matching with `C = 2L`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1.
-/

namespace Toric

open Finset Edmonds

variable {L : ℕ}

/-- A segment of `n` steps along a row or column has Hamming weight at most `n`. -/
theorem hammingNorm_segment_le (a : Axis) (fixed start : Fin L) (n : ℕ) :
    hammingNorm (segment a fixed start n) ≤ n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment]
    refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ih ?_)
    exact (hammingNorm_le_card_of_forall_notMem (S := {a.edge fixed ((finRotate L)^[n] start)})
      fun e he => Pi.single_eq_of_ne (by simpa using he) _).trans (card_singleton _).le

/-- **The constant `C ≤ 2L` of §17.2.1 (p. 336).** The toric distance of two sites of the
`L × L` torus is below `2L`: the reference path runs at most `L - 1` steps along a row and at
most `L - 1` steps along a column. -/
theorem pairCost_lt_two_mul (hL : 2 ≤ L) (a b : Site L) : pairCost a b < 2 * L := by
  have h := pairCorrection_minimal hL a b (boundary_pairPath a b)
  have h1 := hammingNorm_segment_le .horizontal a.2 a.1 (b.1 - a.1).val
  have h2 := hammingNorm_segment_le .vertical b.1 a.2 (b.2 - a.2).val
  have h3 := (b.1 - a.1).isLt
  have h4 := (b.2 - a.2).isLt
  have h5 := hammingNorm_add_le (segment .horizontal a.2 a.1 (b.1 - a.1).val)
    (segment .vertical b.1 a.2 (b.2 - a.2).val)
  rw [pairCost]
  rw [pairPath] at h
  omega

/-- **Decoding by maximum-weight matching with `C = 2L` (§17.2.1, p. 336).** For an even
syndrome, route the pairs of any maximum-weight matching of the defect graph with weights
`2L - d`: the resulting chain has the measured syndrome and minimum Hamming weight among all
chains with that syndrome. -/
theorem decode_via_maxWeight_two_mul (hL : 2 ≤ L) {s : Site L → F2} (hs : ∑ v, s v = 0)
    {M : Finset (Sym2 (Defect s))}
    (hM : IsMaxWeight completeEdges (fun e => (2 * L : ℚ) - defectDist hL s e) M) :
    boundary (correctionOfPairs (pairsOf M)) = s ∧
      ∀ e, boundary e = s → hammingNorm (correctionOfPairs (pairsOf M)) ≤ hammingNorm e := by
  have hp := isMinimumPairing_of_isMaxWeight hL hs
    (fun a b => by exact_mod_cast pairCost_lt_two_mul hL a b) hM
  obtain ⟨hb, hw⟩ := correctionOfPairs_minimum hL hp
  exact ⟨hb, fun e he => (weight_eq_matchingCost hL hp).symm ▸ hw e he⟩

end Toric
