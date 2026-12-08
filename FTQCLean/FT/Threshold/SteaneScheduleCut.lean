/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.NoncommProd

/-!
# Moving shared-boundary operators across a finite schedule

At cut `k` the pending operators are exactly the selected edges whose producer
has executed and whose consumer has yet to execute. Operators on different cuts
can fail to commute. Each step only exchanges the gate with the operators on
edges passing strictly through that step.
-/

open Finset
open scoped Function

namespace Steane713.Syndrome.Wiring

/-- The intervals of the selected shared edges in serialized gate time. -/
structure Intervals (E : Type*) (n : ℕ) where
  selected : Finset E
  source : E → ℕ
  target : E → ℕ
  ordered : ∀ e ∈ selected, source e < target e
  bounded : ∀ e ∈ selected, target e < n

namespace Intervals

variable {E M : Type*} {n : ℕ} (a : Intervals E n)

def pending (k : ℕ) := a.selected.filter fun e => a.source e < k ∧ k ≤ a.target e
def incoming (k : ℕ) := a.selected.filter fun e => a.target e = k
def outgoing (k : ℕ) := a.selected.filter fun e => a.source e = k
def through (k : ℕ) := a.selected.filter fun e => a.source e < k ∧ k < a.target e

@[simp] theorem pending_zero : a.pending 0 = ∅ := by simp [pending]

@[simp] theorem pending_end : a.pending n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨h, _, hk⟩ := mem_filter.mp he
  exact (a.bounded e h).not_ge hk

variable [DecidableEq E]

theorem before_partition (k : ℕ) : a.pending k = a.through k ∪ a.incoming k := by
  ext e
  simp only [pending, incoming, through, mem_filter, mem_union]
  by_cases he : e ∈ a.selected
  · have h := a.ordered e he
    simp only [he, true_and]
    omega
  · simp [he]

theorem after_partition (k : ℕ) : a.pending (k+1) = a.outgoing k ∪ a.through k := by
  ext e
  simp only [pending, outgoing, through, mem_filter, mem_union]
  by_cases he : e ∈ a.selected
  · have h := a.ordered e he
    simp only [he, true_and]
    omega
  · simp [he]

omit [DecidableEq E] in
private theorem before_disjoint (k : ℕ) : Disjoint (a.through k) (a.incoming k) := by
  apply disjoint_left.mpr
  intro e he hi
  exact (mem_filter.mp he).2.2.ne' (mem_filter.mp hi).2

omit [DecidableEq E] in
private theorem after_disjoint (k : ℕ) : Disjoint (a.outgoing k) (a.through k) := by
  apply disjoint_left.mpr
  intro e ho he
  exact (mem_filter.mp he).2.1.ne (mem_filter.mp ho).2

variable [Monoid M]

/-- Conditions for exchanging operators on a *joint* space, including any active bath. -/
structure Compatible (D : E → M) (G : Fin n → M) : Prop where
  together : ∀ k, (a.pending k : Set E).Pairwise (Commute on D)
  passes : ∀ (i : Fin n) e, e ∈ a.through i.val → Commute (G i) (D e)

namespace Compatible

variable {a} {D : E → M} {G : Fin n → M} (h : a.Compatible D G)

def cut (k : ℕ) := (a.pending k).noncommProd D (h.together k)

def take (k : ℕ) := (a.incoming k).noncommProd D ((h.together k).mono (by
  rw [a.before_partition]; exact coe_subset.mpr subset_union_right))

def give (k : ℕ) := (a.outgoing k).noncommProd D ((h.together (k+1)).mono (by
  rw [a.after_partition]; exact coe_subset.mpr subset_union_left))

omit [DecidableEq E] in
theorem cut_empty {k : ℕ} (he : a.pending k = ∅) : h.cut k = 1 := by
  unfold cut
  rw! [he]
  rfl

theorem give_empty {k : ℕ} (he : a.outgoing k = ∅) : h.give k = 1 := by
  unfold give
  rw! [he]
  rfl

private def carry (k : ℕ) := (a.through k).noncommProd D ((h.together k).mono (by
  rw [a.before_partition]; exact coe_subset.mpr subset_union_left))

private theorem split_before (k : ℕ) : h.cut k = h.carry k * h.take k := by
  unfold cut
  rw! [a.before_partition, noncommProd_union_of_disjoint (a.before_disjoint k)]
  rfl

private theorem split_after (k : ℕ) : h.cut (k+1) = h.give k * h.carry k := by
  unfold cut
  rw! [a.after_partition, noncommProd_union_of_disjoint (a.after_disjoint k)]
  rfl

theorem step (i : Fin n) : (h.give i.val * G i) * h.cut i.val =
    h.cut (i.val+1) * (G i * h.take i.val) := by
  have pass : Commute (G i) (h.carry i.val) :=
    noncommProd_commute _ _ _ _ (h.passes i)
  rw [h.split_before, h.split_after]
  simp only [mul_assoc, pass.left_comm]

end Compatible

/-- Chronological product with the latest physical operator on the left. -/
def runPrefix (G : Fin n → M) : ℕ → M
  | 0 => 1
  | k+1 => if hk : k < n then G ⟨k,hk⟩ * runPrefix G k else runPrefix G k

variable {a} {D : E → M} {G : Fin n → M}

/-- At every chronological cut, applying the pending syndrome maps converts the
consumer-side prefix into the producer-side prefix on the entire joint space. -/
theorem Compatible.prefix_invariant (h : a.Compatible D G) (k : ℕ) (hk : k ≤ n) :
    runPrefix (fun i => h.give i.val * G i) k =
      h.cut k * runPrefix (fun i => G i * h.take i.val) k := by
  induction k with
  | zero => simp [runPrefix, h.cut_empty a.pending_zero]
  | succ k ih =>
    have lt : k < n := hk
    simp only [runPrefix, dite_eq_left lt]
    rw [ih lt.le, ← mul_assoc, h.step ⟨k,lt⟩, mul_assoc]

theorem Compatible.schedule_eq (h : a.Compatible D G) :
    runPrefix (fun i => h.give i.val * G i) n = runPrefix (fun i => G i * h.take i.val) n := by
  simpa only [h.cut_empty a.pending_end, one_mul] using h.prefix_invariant n le_rfl

end Intervals

end Steane713.Syndrome.Wiring
