/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDecoding

/-!
# Minimum-weight correction for a pair of toric defects

On a periodic square lattice the shortest chain connecting a fixed pair of defects can
be chosen on one row and one column. Folding a competing chain onto this cross preserves
the winding of its difference from a reference path and never increases weight. The
executable decoder compares the four possible choices of periodic arcs.

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.2, pp. 335–336.
This computes the cost of pairing two primal defects for the matching problem.
-/

namespace Toric

variable {L : ℕ}

/-- Fold horizontal qubits to a single row and vertical qubits to a single column. -/
def foldEdge (base : Site L) : Edge L → Edge L
  | .inl (i, _) => .inl (i, base.2)
  | .inr (_, j) => .inr (base.1, j)

/-- Push a chain onto the cross by summing coefficients in each fiber modulo two. -/
def straighten (base : Site L) : (Edge L → F2) →ₗ[F2] (Edge L → F2) :=
  (Matrix.of (fun r q => if foldEdge base q = r then (1 : F2) else 0)).mulVecLin

theorem straighten_single (base : Site L) (q : Edge L) :
    straighten base (Pi.single q 1) = Pi.single (foldEdge base q) 1 := by
  funext r
  simp [straighten, Matrix.col_apply, Pi.single_apply, eq_comm]

private theorem straighten_inl (base : Site L) (e : Edge L → F2) (i j : Fin L) :
    straighten base e (.inl (i, j)) =
      if j = base.2 then ∑ k, e (.inl (i, k)) else 0 := by
  by_cases hj : j = base.2 <;>
    simp [straighten, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right,
      foldEdge, Prod.mk.injEq, hj, Ne.symm, ite_mul]

private theorem straighten_inr (base : Site L) (e : Edge L → F2) (i j : Fin L) :
    straighten base e (.inr (i, j)) =
      if i = base.1 then ∑ k, e (.inr (k, j)) else 0 := by
  by_cases hi : i = base.1 <;>
    simp [straighten, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      foldEdge, Prod.mk.injEq, hi, Ne.symm, ite_mul]

/-- The support of a folded chain lies in the image of the original support. -/
theorem hammingNorm_straighten_le (base : Site L) (e : Edge L → F2) :
    hammingNorm (straighten base e) ≤ hammingNorm e := by
  let S := Finset.univ.filter fun q => e q ≠ 0
  apply le_trans (hammingNorm_le_card_of_forall_notMem (S := S.image (foldEdge base)) ?_)
    Finset.card_image_le
  intro r hr
  change (∑ q, (if foldEdge base q = r then (1 : F2) else 0) * e q) = 0
  apply Finset.sum_eq_zero
  intro q _
  by_cases hq : e q = 0
  · simp [hq]
  · have hne : foldEdge base q ≠ r := fun heq =>
      hr (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, heq⟩)
    simp [hne]

/-- Folding a closed chain produces its two fundamental circuits with the measured winding. -/
theorem straighten_closed (hL : 2 ≤ L) (base : Site L) {e : Edge L → F2}
    (he : boundary e = 0) : straighten base e = loops base (winding base e) := by
  funext q
  rcases q with ⟨i, j⟩ | ⟨i, j⟩
  · rw [straighten_inl]
    exact congrArg (fun z => if j = base.2 then z else 0)
      (congrArg Prod.fst (winding_eq_of_closed hL (i, base.2) base he))
  · rw [straighten_inr]
    exact congrArg (fun z => if i = base.1 then z else 0)
      (congrArg Prod.snd (winding_eq_of_closed hL (base.1, j) base he))

/-- A reference path between two vertices, traveling first along the source row and
then the target column in the positive coordinate directions. -/
def pairPath (u v : Site L) : Edge L → F2 :=
  segment .horizontal u.2 u.1 (v.1 - u.1).val + segment .vertical v.1 u.2 (v.2 - u.2).val

theorem boundary_pairPath (u v : Site L) :
    boundary (pairPath u v) = pairSyndrome u v := by
  have := u.1.neZero
  have hx : u.1 + (v.1 - u.1) = v.1 := by abel
  have hy : u.2 + (v.2 - u.2) = v.2 := by abel
  simp only [pairPath, map_add, boundary_segment, ← finCycle_eq_finRotate_iterate,
    finCycle_apply, hx, hy, Axis.site]
  exact pairSyndrome_add u (v.1, u.2) v

private theorem straighten_segment (a : Axis) (base : Site L) (start : Fin L) (n : ℕ) :
    let fixed := match a with
      | .horizontal => base.2
      | .vertical => base.1
    straighten base (segment a fixed start n) = segment a fixed start n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [segment, map_add, ih, straighten_single]
    cases a <;> rfl

theorem straighten_pairPath (u v : Site L) :
    straighten (v.1, u.2) (pairPath u v) = pairPath u v := by
  simp only [pairPath, map_add, straighten_segment .horizontal (v.1, u.2),
    straighten_segment .vertical (v.1, u.2)]

private def sectors : List (F2 × F2) := [(0, 0), (1, 0), (0, 1), (1, 1)]

private theorem mem_sectors : ∀ w : F2 × F2, w ∈ sectors := by decide

/-- The four choices of periodic arcs between the same two endpoints. -/
def pairCandidate (u v : Site L) (w : F2 × F2) : Edge L → F2 :=
  pairPath u v + loops (v.1, u.2) w

theorem boundary_pairCandidate (u v : Site L) (w : F2 × F2) :
    boundary (pairCandidate u v w) = pairSyndrome u v := by
  rw [pairCandidate, map_add, boundary_pairPath, boundary_loops, add_zero]

/-- The shortest of the four candidate chains, with ties resolved by the sector order. -/
def pairCorrection (u v : Site L) : Edge L → F2 :=
  pairCandidate u v (sectors.minOn (fun w => hammingNorm (pairCandidate u v w)) (by decide))

/-- The returned chain has precisely the two given endpoints, which cancel if equal. -/
theorem boundary_pairCorrection (u v : Site L) :
    boundary (pairCorrection u v) = pairSyndrome u v :=
  boundary_pairCandidate _ _ _

/-- Every competing chain folds to one of the four candidates. -/
theorem exists_pairCandidate_eq_straighten (hL : 2 ≤ L) (u v : Site L) {e : Edge L → F2}
    (he : boundary e = pairSyndrome u v) :
    ∃ w, pairCandidate u v w = straighten (v.1, u.2) e := by
  have hclosed : boundary (e + pairPath u v) = 0 := by
    rw [map_add, boundary_pairPath, he, F2.vec_add_self]
  refine ⟨winding (v.1, u.2) (e + pairPath u v), ?_⟩
  rw [pairCandidate, ← straighten_closed hL _ hclosed, map_add, straighten_pairPath,
    add_left_comm, F2.vec_add_self, add_zero]

/-- The chosen pair correction has minimum weight among *all* chains with these defects. -/
theorem pairCorrection_minimal (hL : 2 ≤ L) (u v : Site L) {e : Edge L → F2}
    (he : boundary e = pairSyndrome u v) :
    hammingNorm (pairCorrection u v) ≤ hammingNorm e := by
  obtain ⟨w, hw⟩ := exists_pairCandidate_eq_straighten hL u v he
  have h := List.apply_minOn_le_of_mem (f := fun p => hammingNorm (pairCandidate u v p))
    (mem_sectors w)
  exact h.trans (hw ▸ hammingNorm_straighten_le _ _)

/-- The executable pair decoder corrects every sufficiently light error with this syndrome. -/
theorem pairCorrection_corrects (hL : 2 ≤ L) (u v : Site L) {e : Edge L → F2}
    (he : boundary e = pairSyndrome u v) (hw : 2 * hammingNorm e < L) :
    e + pairCorrection u v ∈ (toricCode L hL).C_Z :=
  corrects_of_weight_le hL ((boundary_pairCorrection u v).trans he.symm)
    (pairCorrection_minimal hL u v he) hw

/-- The minimum chain weight used as the edge cost in the complete graph of defects. -/
def pairCost (u v : Site L) : ℕ := hammingNorm (pairCorrection u v)

theorem pairCost_eq_zero_iff (hL : 2 ≤ L) (u v : Site L) : pairCost u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hz : pairCorrection u v = 0 := hammingNorm_eq_zero.mp h
    have hs := congrFun (boundary_pairCorrection u v) u
    by_contra hne
    simp [hz, pairSyndrome, hne] at hs
  · rintro rfl
    have h := pairCorrection_minimal hL u u (e := 0) (by simp [pairSyndrome, F2.vec_add_self])
    simpa [pairCost] using h

theorem pairCost_comm (hL : 2 ≤ L) (u v : Site L) : pairCost u v = pairCost v u := by
  apply le_antisymm <;> apply pairCorrection_minimal hL <;>
    rw [boundary_pairCorrection, pairSyndrome, pairSyndrome, add_comm]

theorem pairCost_triangle (hL : 2 ≤ L) (u v w : Site L) :
    pairCost u w ≤ pairCost u v + pairCost v w := by
  calc
    _ ≤ hammingNorm (pairCorrection u v + pairCorrection v w) := by
      apply pairCorrection_minimal hL
      rw [map_add, boundary_pairCorrection, boundary_pairCorrection, pairSyndrome_add]
    _ ≤ _ := hammingNorm_add_le _ _

/-- Sum the chosen shortest chains for a supplied pairing. Shared edges cancel. -/
def correctionOfPairs (pairs : List (Site L × Site L)) : Edge L → F2 :=
  (pairs.map fun (u, v) => pairCorrection u v).sum

/-- The correction realizes the endpoint syndrome of the entire supplied pairing. -/
theorem boundary_correctionOfPairs (pairs : List (Site L × Site L)) :
    boundary (correctionOfPairs pairs) = (pairs.map fun (u, v) => pairSyndrome u v).sum := by
  induction pairs with
  | nil => simp [correctionOfPairs]
  | cons p ps ih =>
    simpa only [correctionOfPairs, List.map_cons, List.sum_cons, map_add,
      boundary_pairCorrection, add_right_inj] using ih

/-- The sum of the pair costs bounds the actual correction weight, even when paths overlap. -/
theorem hammingNorm_correctionOfPairs_le (pairs : List (Site L × Site L)) :
    hammingNorm (correctionOfPairs pairs) ≤ (pairs.map fun (u, v) => pairCost u v).sum := by
  induction pairs with
  | nil => simp [correctionOfPairs]
  | cons p ps ih =>
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih (pairCost p.1 p.2))

/-- On the 3 by 3 torus, the minimum pair correction chooses the one-edge wraparound. -/
example : pairCorrection ((0, 0) : Site 3) (2, 0) = Pi.single (.inl (0, 0)) 1 := by decide

end Toric
