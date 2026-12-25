/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.GreedyToric
import FTQCLean.ForMathlib.Combinatorics.SelfAvoidingWords

/-!
# Walks on the toric lattice as words of steps

A walk on the `L × L` toric lattice is a start vertex `u` and a word `w` over the four steps
`Fin 4` (`+x, -x, +y, -y`, as in `SqWalk.step`). This file sets up the vertices and edges of such
walks and relates them to the vertex boundary of the toric code.

## Main definitions

* `Toric.nb v d`, `Toric.edgeOf v d`: the neighbour of `v` in direction `d` and the edge to it.
* `Toric.endpt u w`, `Toric.edges u w`: the last vertex and the list of edges of the walk.

## Main statements

* `Toric.boundary_eq_sum_edgeOf`: the boundary at `v` sums the four edges at `v`.
* `Toric.walk_edges`: the edges form a walk of the toric graph.
* `Toric.endpt_eq_of_disp_eq_zero`: a piece of zero displacement returns to the same vertex.
-/

open Finset

namespace Toric

variable {L : ℕ}

/-- The neighbour of `v` in direction `d`. -/
def nb (v : Site L) : Fin 4 → Site L
  | 0 => (finRotate L v.1, v.2)
  | 1 => ((finRotate L).symm v.1, v.2)
  | 2 => (v.1, finRotate L v.2)
  | 3 => (v.1, (finRotate L).symm v.2)

/-- The edge from `v` in direction `d`. -/
def edgeOf (v : Site L) : Fin 4 → Edge L
  | 0 => .inl (finRotate L v.1, v.2)
  | 1 => .inl v
  | 2 => .inr v
  | 3 => .inr (v.1, (finRotate L).symm v.2)

/-- The opposite direction. -/
def opp : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

theorem nb_opp (v : Site L) (d : Fin 4) : nb (nb v d) (opp d) = v := by
  fin_cases d <;> simp only [nb, opp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem edgeOf_opp (v : Site L) (d : Fin 4) : edgeOf (nb v d) (opp d) = edgeOf v d := by
  fin_cases d <;> simp only [nb, edgeOf, opp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem joins_edgeOf (v : Site L) (d : Fin 4) :
    GreedyMatching.Joins toricEnds (edgeOf v d) v (nb v d) := by
  fin_cases d <;> simp only [GreedyMatching.Joins, toricEnds, edgeOf, nb, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply, true_or, or_true]

theorem boundary_eq_sum_edgeOf (e : Edge L → F2) (v : Site L) :
    boundary e v = ∑ d, e (edgeOf v d) := by
  rw [Fin.sum_univ_four]
  simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, edgeOf]
  abel

theorem exists_edgeOf (e : Edge L) : ∃ v d, edgeOf v d = e := by
  rcases e with x | x
  · exact ⟨x, 1, rfl⟩
  · exact ⟨x, 2, rfl⟩

theorem rotate_ne (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply] at h
  simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

theorem nb_ne (hL : 2 ≤ L) (v : Site L) (d : Fin 4) : nb v d ≠ v := by
  have h1 := rotate_ne hL v.1
  have h2 := rotate_ne hL v.2
  have h3 : (finRotate L).symm v.1 ≠ v.1 := fun h => h1 (by
    conv_lhs => rw [← h]
    exact Equiv.apply_symm_apply _ _)
  have h4 : (finRotate L).symm v.2 ≠ v.2 := fun h => h2 (by
    conv_lhs => rw [← h]
    exact Equiv.apply_symm_apply _ _)
  fin_cases d <;> simp only [nb, ne_eq, Prod.ext_iff, h1, h2, h3, h4, false_and, and_false,
    not_false_eq_true]

/-- An end of an edge `edgeOf v d` is `v` or `nb v d`. -/
theorem eq_or_eq_of_edgeOf_eq {v v' : Site L} {d d' : Fin 4} (h : edgeOf v d = edgeOf v' d') :
    v' = v ∨ v' = nb v d := by
  have h1 := joins_edgeOf v d
  have h2 := joins_edgeOf v' d'
  rw [h] at h1
  unfold GreedyMatching.Joins at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Prod.mk.injEq] at h2 <;> tauto

theorem edgeOf_injective (hL : 2 ≤ L) (v : Site L) : Function.Injective (edgeOf v) := by
  intro d d' h
  have h1 := rotate_ne hL v.1
  have h2 := rotate_ne hL v.2
  have h3 : (finRotate L).symm v.2 ≠ v.2 := fun h => h2 (by
    conv_lhs => rw [← h]
    exact Equiv.apply_symm_apply _ _)
  have h4 : (finRotate L).symm v.1 ≠ v.1 := fun h => h1 (by
    conv_lhs => rw [← h]
    exact Equiv.apply_symm_apply _ _)
  have h5 : v.2 ≠ (finRotate L).symm v.2 := fun h => h3 h.symm
  have h6 : v.1 ≠ finRotate L v.1 := fun h => h1 h.symm
  fin_cases d <;> fin_cases d' <;>
    simp_all only [edgeOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.ext_iff,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, and_true, true_and]

/-- The last vertex of the walk. -/
def endpt (u : Site L) : List (Fin 4) → Site L
  | [] => u
  | d :: w => endpt (nb u d) w

/-- The edges of the walk. -/
def edges (u : Site L) : List (Fin 4) → List (Edge L)
  | [] => []
  | d :: w => edgeOf u d :: edges (nb u d) w

@[simp] theorem endpt_nil (u : Site L) : endpt u [] = u := rfl
@[simp] theorem endpt_cons (u : Site L) (d : Fin 4) (w : List (Fin 4)) :
    endpt u (d :: w) = endpt (nb u d) w := rfl
@[simp] theorem edges_nil (u : Site L) : edges u [] = [] := rfl
@[simp] theorem edges_cons (u : Site L) (d : Fin 4) (w : List (Fin 4)) :
    edges u (d :: w) = edgeOf u d :: edges (nb u d) w := rfl

theorem endpt_append (u : Site L) (a b : List (Fin 4)) :
    endpt u (a ++ b) = endpt (endpt u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons d a ih => exact ih _

theorem edges_append (u : Site L) (a b : List (Fin 4)) :
    edges u (a ++ b) = edges u a ++ edges (endpt u a) b := by
  induction a generalizing u with
  | nil => rfl
  | cons d a ih => simp [ih]

theorem length_edges (u : Site L) (w : List (Fin 4)) : (edges u w).length = w.length := by
  induction w generalizing u with
  | nil => rfl
  | cons d w ih => simp [ih]

theorem walk_edges (u : Site L) (w : List (Fin 4)) :
    GreedyMatching.Walk toricEnds u (endpt u w) (edges u w) := by
  induction w generalizing u with
  | nil => exact .nil u
  | cons d w ih => exact .cons (joins_edgeOf u d) (ih _)

theorem rot_zpow_rot (a : ℤ) (x : Fin L) :
    (finRotate L ^ a) (finRotate L x) = (finRotate L ^ (1 + a)) x := by
  rw [add_comm, zpow_add_one, Equiv.Perm.mul_apply]

theorem rot_zpow_rot_symm (a : ℤ) (x : Fin L) :
    (finRotate L ^ a) ((finRotate L).symm x) = (finRotate L ^ (-1 + a)) x := by
  rw [add_comm, ← sub_eq_add_neg, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- The vertex reached is the start rotated by the displacement. -/
theorem endpt_eq (u : Site L) (w : List (Fin 4)) :
    endpt u w = ((finRotate L ^ (SqWalk.disp w).1) u.1, (finRotate L ^ (SqWalk.disp w).2) u.2) := by
  induction w generalizing u with
  | nil => simp
  | cons d w ih =>
    rw [endpt_cons, ih, SqWalk.disp_cons]
    fin_cases d <;>
      simp only [nb, SqWalk.step, Prod.fst_add, Prod.snd_add, rot_zpow_rot, rot_zpow_rot_symm,
        zero_add, Int.reduceNeg]

theorem endpt_eq_of_disp_eq_zero (u : Site L) {w : List (Fin 4)} (h : SqWalk.disp w = 0) :
    endpt u w = u := by
  rw [endpt_eq, h]
  simp

end Toric
