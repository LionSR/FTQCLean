/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Max-cut by local search

Let `adj` be a symmetric irreflexive relation on a finite vertex set `V` (a simple graph). For a
side `S ⊆ V`, `cross S u` counts the neighbours of `u` on the other side of the cut, so
`C S = ∑_u cross S u` is twice the number of cut edges and `D = ∑_u deg u` is twice the number
of edges.

* `MaxCutLS.local_opt`: if no single vertex can profitably switch sides
  (`deg v ≤ 2 cross S v` for all `v`), then `D ≤ 2 C S`: the cut contains at least half the
  edges.
* `MaxCutLS.C_flip`: moving `v` to the other side changes `C` by `2 (deg v - 2 cross S v)`;
  so (`MaxCutLS.flip_improves`) moving any vertex that violates local optimality strictly
  increases the cut. As `C ≤ D` (`MaxCutLS.C_le_D`), local search stops after at most `|E|`
  moves, at a `1/2`-approximate cut.

The random-cut argument for the same bound is `FTQCLean.ForMathlib.Combinatorics.MaxCut`.

## References

* S. Sahni, T. Gonzalez, *P-complete approximation problems*, J. ACM 23 (1976).
-/

open Finset

namespace MaxCutLS

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

/-- Neighbours on the other side. -/
def cross (S : Finset V) (u : V) : ℕ := #{w | adj u w ∧ ((u ∈ S) ↔ w ∉ S)}

/-- Degree. -/
def deg (u : V) : ℕ := #{w | adj u w}

/-- Twice the cut size. -/
def C (S : Finset V) : ℕ := ∑ u, cross adj S u

/-- Twice the number of edges. -/
def D : ℕ := ∑ u, deg adj u

/-- **Local optima cut at least half the edges.** -/
theorem local_opt {S : Finset V} (h : ∀ v, deg adj v ≤ 2 * cross adj S v) :
    D adj ≤ 2 * C adj S := by
  unfold D C
  rw [mul_sum]
  exact sum_le_sum fun v _ => h v

theorem cross_le_deg (S : Finset V) (u : V) : cross adj S u ≤ deg adj u :=
  card_le_card fun w => by simp only [mem_filter, mem_univ, true_and]; exact fun h => h.1

theorem C_le_D (S : Finset V) : C adj S ≤ D adj :=
  sum_le_sum fun u _ => cross_le_deg adj S u

omit [Fintype V] in
/-- Move a vertex to the other side. -/
def tog (v : V) (S : Finset V) : Finset V := if v ∈ S then S.erase v else insert v S

omit [Fintype V] in
theorem mem_tog_self (v : V) (S : Finset V) : v ∈ tog v S ↔ v ∉ S := by
  unfold tog; split_ifs with h <;> simp [h]

omit [Fintype V] in
theorem mem_tog_ne {v w : V} (h : w ≠ v) (S : Finset V) : w ∈ tog v S ↔ w ∈ S := by
  unfold tog; split_ifs <;> simp [h]

/-- Indicator form of `C`. -/
theorem C_eq (S : Finset V) :
    C adj S = ∑ u, ∑ w, if adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 1 else 0 := by
  unfold C cross
  exact sum_congr rfl fun u _ => card_filter _ _

variable {adj}

/-- **Effect of moving one vertex.** -/
theorem C_flip (hsymm : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬adj u u) (S : Finset V)
    (v : V) : C adj (tog v S) + 2 * (2 * cross adj S v) = C adj S + 2 * deg adj v := by
  have key : ∀ u w, (if adj u w ∧ ((u ∈ tog v S) ↔ w ∉ tog v S) then 1 else 0) +
      ((if u = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0) +
      (if w = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0)) =
      (if adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 1 else 0) + ((if u = v ∧ adj u w then 1 else 0) +
      (if w = v ∧ adj u w then 1 else 0)) := by
    intro u w
    by_cases huv : u = v
    · subst huv
      by_cases hwu : w = u
      · subst hwu; simp [hirr]
      · simp only [mem_tog_self, mem_tog_ne hwu, true_and, hwu, false_and, ite_false]
        by_cases ha : adj u w <;> by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
          simp [ha, hu, hw]
    · by_cases hwv : w = v
      · subst hwv
        simp only [mem_tog_self, mem_tog_ne huv, true_and, huv, false_and, ite_false]
        by_cases ha : adj u w <;> by_cases hu : u ∈ S <;> by_cases hw : w ∈ S <;>
          simp [ha, hu, hw]
      · simp [mem_tog_ne huv, mem_tog_ne hwv, huv, hwv]
  have hsum : ∑ u, ∑ w, ((if adj u w ∧ ((u ∈ tog v S) ↔ w ∉ tog v S) then 1 else 0) +
      ((if u = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0) +
      (if w = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0))) =
      ∑ u, ∑ w, ((if adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 1 else 0) +
      ((if u = v ∧ adj u w then 1 else 0) + (if w = v ∧ adj u w then 1 else 0))) :=
    sum_congr rfl fun u _ => sum_congr rfl fun w _ => key u w
  simp only [sum_add_distrib] at hsum
  rw [← C_eq, ← C_eq] at hsum
  have e1 : ∑ u, ∑ w, (if u = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0) =
      2 * cross adj S v := by
    rw [sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
    unfold cross; rw [card_filter, mul_sum]
    exact sum_congr rfl fun w _ => by simp only [true_and]; split_ifs <;> simp
  have e2 : ∑ u, ∑ w, (if w = v ∧ adj u w ∧ ((u ∈ S) ↔ w ∉ S) then 2 else 0) =
      2 * cross adj S v := by
    rw [sum_comm, sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
    unfold cross; rw [card_filter, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [true_and]
    by_cases ha : adj v u
    · have := hsymm v u ha
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [ha, this, hu, hv]
    · have : ¬adj u v := fun h => ha (hsymm u v h)
      simp [ha, this]
  have e3 : ∑ u, ∑ w, (if u = v ∧ adj u w then 1 else 0) = deg adj v := by
    rw [sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
    unfold deg; rw [card_filter]; simp
  have e4 : ∑ u, ∑ w, (if w = v ∧ adj u w then 1 else 0) = deg adj v := by
    rw [sum_comm, sum_eq_single v (fun w _ hw => by simp [hw]) (by simp)]
    unfold deg; rw [card_filter]
    exact sum_congr rfl fun u _ => by
      simp only [true_and]
      exact if_congr ⟨hsymm u v, hsymm v u⟩ rfl rfl
  rw [e1, e2, e3, e4] at hsum
  linarith

/-- **Moving a vertex with more neighbours on its own side strictly improves the cut.** -/
theorem flip_improves (hsymm : ∀ u w, adj u w → adj w u) (hirr : ∀ u, ¬adj u u)
    {S : Finset V} {v : V} (hv : 2 * cross adj S v < deg adj v) :
    C adj S < C adj (tog v S) := by
  have := C_flip hsymm hirr S v
  omega

end MaxCutLS
