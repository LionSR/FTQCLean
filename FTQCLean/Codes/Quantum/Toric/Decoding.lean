/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.Codes.Quantum.Toric.Geometry

/-!
# Decoding toric Z errors from perfect vertex measurements

A spanning tree gives an executable correction for every even syndrome. A tree correction
can leave a logical loop. A minimum-weight correction succeeds modulo plaquettes for every
error of weight strictly less than half the period. These results use one perfect syndrome.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.2,
pp. 335–336 (primal defects and minimum-weight correction up to stabilizers).
-/

namespace Toric

variable {L : ℕ}

/-- The four edges incident to a site of the toric lattice. -/
def incidentEdges (v : Site L) : Finset (Edge L) :=
  [Sum.inl v, Sum.inl (finRotate L v.1, v.2), Sum.inr v,
    Sum.inr (v.1, (finRotate L).symm v.2)].toFinset

/-- The coordinate along which a path segment advances. -/
inductive Axis where
  | horizontal
  | vertical

/-- The vertex at a given running coordinate on a fixed row or column. -/
def Axis.site (a : Axis) (fixed i : Fin L) : Site L :=
  match a with
  | .horizontal => (i, fixed)
  | .vertical => (fixed, i)

/-- The outgoing edge in a positive coordinate direction, in HGP qubit coordinates. -/
def Axis.edge (a : Axis) (fixed i : Fin L) : Edge L :=
  match a with
  | .horizontal => .inl (finRotate L i, fixed)
  | .vertical => .inr (fixed, i)

/-- A unit edge creates exactly the defects at its two endpoints. -/
theorem boundary_edge (a : Axis) (fixed i : Fin L) :
    boundary (Pi.single (a.edge fixed i) 1) =
      Pi.single (a.site fixed i) 1 + Pi.single (a.site fixed (finRotate L i)) 1 := by
  funext ⟨x, y⟩
  cases a <;>
    simp only [Axis.edge, Axis.site, boundary, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Pi.add_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq, add_zero, zero_add]
  exact add_comm _ _

/-- A segment of a prescribed length on a row or column, including periodic crossings. -/
def segment (a : Axis) (fixed start : Fin L) : ℕ → Edge L → F2
  | 0 => 0
  | n + 1 => segment a fixed start n +
      Pi.single (a.edge fixed ((finRotate L)^[n] start)) 1

/-- A segment of `n` steps flips at most `n` edges. -/
theorem hammingNorm_segment_le (a : Axis) (fixed start : Fin L) (n : ℕ) :
    hammingNorm (segment a fixed start n) ≤ n := by
  induction n with
  | zero => simp [segment, hammingNorm]
  | succ n ih =>
    rw [segment]
    refine (hammingNorm_add_le _ _).trans ?_
    rw [hammingNorm_single _ one_ne_zero]
    omega

private theorem cancel_middle {ι : Type*} (u v w : ι → F2) : u + v + (v + w) = u + w := by
  rw [add_assoc, ← add_assoc v v w, F2.vec_add_self, zero_add]

/-- The syndrome consisting of two endpoints, with coincident endpoints canceling. -/
def pairSyndrome (u v : Site L) : Site L → F2 := Pi.single u 1 + Pi.single v 1

/-- When two paths are joined, the common endpoint disappears from the syndrome. -/
theorem pairSyndrome_add (u v w : Site L) :
    pairSyndrome u v + pairSyndrome v w = pairSyndrome u w := cancel_middle _ _ _

/-- Interior vertices of a segment cancel, including on paths that wind around the torus. -/
theorem boundary_segment (a : Axis) (fixed start : Fin L) (n : ℕ) :
    boundary (segment a fixed start n) = Pi.single (a.site fixed start) 1 +
      Pi.single (a.site fixed ((finRotate L)^[n] start)) 1 := by
  induction n with
  | zero => simp [segment, F2.vec_add_self]
  | succ n ih =>
    rw [segment, map_add, ih, boundary_edge, Function.iterate_succ_apply']
    exact cancel_middle _ _ _

/-- Route from the origin first along its row, then along the target column. -/
def rootPath [NeZero L] (v : Site L) : Edge L → F2 :=
  segment .horizontal 0 0 v.1.val + segment .vertical v.1 0 v.2.val

theorem boundary_rootPath [NeZero L] (v : Site L) :
    boundary (rootPath v) = Pi.single (0, 0) 1 + Pi.single v 1 := by
  rcases v with ⟨i, j⟩
  simp only [rootPath, map_add, boundary_segment, ← finCycle_eq_finRotate_iterate,
    finCycle_apply, zero_add, Axis.site]
  exact cancel_middle _ _ _

/-- Route each defect to the origin and take the mod-two sum of its paths. -/
def treeCorrection [NeZero L] (s : Site L → F2) : Edge L → F2 :=
  ∑ v, s v • rootPath v

/-- An odd syndrome leaves one extra defect at the root. For even parity the output
has exactly the requested syndrome. -/
theorem boundary_treeCorrection [NeZero L] (s : Site L → F2) :
    boundary (treeCorrection s) = (∑ v, s v) • Pi.single (0, 0) 1 + s := by
  simp only [treeCorrection, map_sum, map_smul, boundary_rootPath, smul_add,
    Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 1
  funext v
  simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]

/-- A Z error has even syndrome since each edge contributes two incident endpoints. -/
theorem sum_boundary (e : Edge L → F2) : ∑ v, boundary e v = 0 := by
  simp only [Fintype.sum_prod_type, boundary, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_add_distrib]
  have hh := Equiv.sum_comp (finRotate L) (fun i => ∑ j, e (.inl (i, j)))
  have hv (i : Fin L) := (finRotate L).symm.sum_comp (fun j => e (.inr (i, j)))
  simp_rw [hv]
  rw [hh]
  simp [F2.add_self]

/-- The physically attainable vertex syndromes are exactly the even ones. -/
theorem exists_boundary_iff [NeZero L] (s : Site L → F2) :
    (∃ e, boundary e = s) ↔ ∑ v, s v = 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    exact sum_boundary e
  · intro hs
    exact ⟨treeCorrection s, by rw [boundary_treeCorrection, hs, zero_smul, zero_add]⟩

/-- With a measured syndrome, tree decoding succeeds exactly in the matching winding sector. -/
theorem treeCorrection_corrects_iff (hL : 2 ≤ L) [NeZero L] (cut : Site L) (e : Edge L → F2) :
    e + treeCorrection (boundary e) ∈ (toricCode L hL).C_Z ↔
      winding cut e = winding cut (treeCorrection (boundary e)) := by
  rw [correction_iff hL cut, boundary_treeCorrection, sum_boundary, zero_smul, zero_add]
  simp

/-- Any correction with the same syndrome and no greater weight succeeds strictly below
half the period. This includes every choice between minimum-weight ties. -/
theorem corrects_of_weight_le (hL : 2 ≤ L) {e c : Edge L → F2}
    (hs : boundary c = boundary e) (hw : hammingNorm c ≤ hammingNorm e)
    (hsmall : 2 * hammingNorm e < L) : e + c ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  apply hd
  · apply (mem_dual_xStabilizers_iff hL _).2
    rw [map_add, hs, F2.vec_add_self]
  · have := hammingNorm_add_le e c
    omega

/-- The library coset-leader decoder applied to the toric vertex checks. -/
noncomputable def minCorrection (hL : 2 ≤ L) (s : Site L → F2) : Edge L → F2 :=
  LinearCode.minWeightDecoder (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)) s

/-- Minimum-weight perfect-syndrome decoding corrects every Z error of weight below half the period
up to an actual Z stabilizer of the HGP code. -/
theorem minCorrection_corrects (hL : 2 ≤ L) (e : Edge L → F2) (hsmall : 2 * hammingNorm e < L) :
    e + minCorrection hL (boundary e) ∈ (toricCode L hL).C_Z := by
  have he := checks_mulVec_eq_boundary hL e
  apply corrects_of_weight_le hL _ (LinearCode.hammingNorm_minWeightDecoder_le he) hsmall
  rw [← checks_mulVec_eq_boundary hL]
  exact LinearCode.mulVec_minWeightDecoder ⟨e, he⟩

/-- On a 3 by 3 torus, tree decoding recovers an interior horizontal edge exactly. -/
example : let e : Edge 3 → F2 := Pi.single (.inl (1, 0)) 1
    treeCorrection (boundary e) = e := by decide

/-- A single wraparound edge has a weight-two tree correction in the other winding
sector. Thus solving the measured parity checks alone can leave a logical error. -/
example : let e : Edge 3 → F2 := Pi.single (.inl (0, 0)) 1
    let c := treeCorrection (boundary e)
    boundary e = boundary c ∧ hammingNorm c = 2 ∧
      winding (0, 0) e = (1, 0) ∧ winding (0, 0) c = (0, 0) := by decide

/-- At exactly half the distance on the 2 by 2 torus, parallel horizontal edges have
the same syndrome and weight, but differ by a logical loop. -/
example : let e : Edge 2 → F2 := Pi.single (.inl (0, 0)) 1
    let c : Edge 2 → F2 := Pi.single (.inl (1, 0)) 1
    hammingNorm e = 1 ∧ hammingNorm c = 1 ∧ boundary e = boundary c ∧
      winding (0, 0) e ≠ winding (0, 0) c := by decide

end Toric
