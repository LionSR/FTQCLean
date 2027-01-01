/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Schedule
import Mathlib.Data.List.Sort

/-!
# Ordered Pauli products for a parallel interaction clock

The phase of a Pauli product is the sum of the individual phases
and one binary pairing per ordered pair. Equal times need no
tie breaker in the formula when their data sites are disjoint.
-/

open Finset GenPauli

namespace PauliReadout

variable {ι X : Type*} [Fintype ι] [DecidableEq X] {L : List X}

/-- The binary coordinates of an ordered product do not depend on
the order when every index is visited exactly once. -/
theorem coordinates (P : X → Pauli ι) (hn : L.Nodup) :
    (L.map P).prod.x = ∑ e ∈ L.toFinset, (P e).x ∧
    (L.map P).prod.z = ∑ e ∈ L.toFinset, (P e).z := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    obtain ⟨hx, hz⟩ := ih hl
    simp only [List.map_cons, List.prod_cons, mul_x, mul_z, List.toFinset_cons,
      sum_insert (show a ∉ l.toFinset by simpa), hx, hz, and_self]

/-- The triangular correction term for an ordered product.
For simultaneous factors the forward contribution must vanish. -/
theorem phase_formula (P : X → Pauli ι) (R : X → X → Prop) [DecidableRel R]
    (hir : ∀ e, ¬ R e e) (hn : L.Nodup)
    (ho : L.Pairwise fun e f => ¬ R f e ∧ (R e f ∨ (P e).z ⬝ᵥ (P f).x = 0)) :
    (L.map P).prod.phase = ∑ e ∈ L.toFinset, (P e).phase +
      F2.toPhase (∑ e ∈ L.toFinset, ∑ f ∈ L.toFinset,
        if R e f then (P e).z ⬝ᵥ (P f).x else 0) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    obtain ⟨ho, ht⟩ := List.pairwise_cons.mp ho
    have ha' : a ∉ l.toFinset := by simpa
    have hh (e : X) (he : e ∈ l.toFinset) := ho e (List.mem_toFinset.mp he)
    have h₁ : ∑ f ∈ l.toFinset, (if R a f then (P a).z ⬝ᵥ (P f).x else 0) =
        (P a).z ⬝ᵥ (l.map P).prod.x := by
      rw [(coordinates P hl).1, dotProduct_sum]
      refine sum_congr rfl fun f hf => ?_
      split
      · rfl
      exact ((hh f hf).2.resolve_left (by assumption)).symm
    have h₂ : (∑ e ∈ l.toFinset, ∑ f ∈ insert a l.toFinset,
        if R e f then (P e).z ⬝ᵥ (P f).x else 0) =
        ∑ e ∈ l.toFinset, ∑ f ∈ l.toFinset, if R e f then (P e).z ⬝ᵥ (P f).x else 0 := by
      refine sum_congr rfl fun e he => ?_
      rw [sum_insert ha', ite_eq_right (hh e he).1, zero_add]
    rw [List.map_cons, List.prod_cons, mul_phase, ih hl ht, List.toFinset_cons,
      sum_insert ha', sum_insert ha', h₂, sum_insert ha', ite_eq_right (hir _), zero_add,
      h₁, map_add]
    abel

variable {r : ℕ}

/-- The product in the order of the ideal projector expansion. -/
def serial (P : Fin r → Pauli ι) := (List.ofFn P).prod

theorem serial_coordinates (P : Fin r → Pauli ι) :
    (serial P).x = ∑ j, (P j).x ∧ (serial P).z = ∑ j, (P j).z := by
  simpa only [serial, List.ofFn_eq_map, List.toFinset_finRange] using
    coordinates P (List.nodup_finRange r)

theorem serial_phase (P : Fin r → Pauli ι) :
    (serial P).phase = ∑ j, (P j).phase +
      F2.toPhase (∑ j, ∑ k, if j < k then (P j).z ⬝ᵥ (P k).x else 0) := by
  rw [serial, List.ofFn_eq_map, phase_formula P (· < ·) lt_irrefl (List.nodup_finRange _)
    ((List.pairwise_lt_finRange _).imp (fun h => ⟨not_lt.mpr h.le, .inl h⟩)),
    List.toFinset_finRange]

/-- List the factors in reverse chronological order for matrix
multiplication. The list used initially can be arbitrary. -/
noncomputable def order [Fintype X] {d : ℕ} (τ : X → Fin d) :=
  (univ : Finset X).toList.mergeSort (fun e f => decide (τ f ≤ τ e))

variable [Fintype X] {d : ℕ}

omit [DecidableEq X] in
theorem order_nodup (τ : X → Fin d) : (order τ).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)

theorem order_all (τ : X → Fin d) : (order τ).toFinset = univ := by
  ext e
  simp only [order, List.mem_toFinset, (List.mergeSort_perm _ _).mem_iff, mem_toList]

omit [DecidableEq X] in
theorem order_sorted (τ : X → Fin d) : (order τ).Pairwise fun e f => τ f ≤ τ e := by
  unfold order
  refine List.Pairwise.imp (R := fun e f => decide (τ f ≤ τ e) = true)
    (fun h => of_decide_eq_true h) ?_
  exact List.pairwise_mergeSort (le := fun e f => decide (τ f ≤ τ e))
    (fun _ _ _ h h' => decide_eq_true ((of_decide_eq_true h').trans (of_decide_eq_true h)))
    (fun _ _ => by simp [le_total]) _

omit [DecidableEq X] in
theorem clock_phase (P : X → Pauli ι) (τ : X → Fin d)
    (ht : ∀ e f, e ≠ f → τ e = τ f → (P e).z ⬝ᵥ (P f).x = 0) :
    ((order τ).map P).prod.phase = ∑ e, (P e).phase +
      F2.toPhase (∑ e, ∑ f, if τ f < τ e then (P e).z ⬝ᵥ (P f).x else 0) := by
  classical
  have ho : (order τ).Pairwise fun e f =>
      ¬ τ e < τ f ∧ (τ f < τ e ∨ (P e).z ⬝ᵥ (P f).x = 0) := by
    have hn : (order τ).Pairwise (· ≠ ·) := order_nodup τ
    refine (hn.and (order_sorted τ)).imp ?_
    intro e f h
    exact ⟨not_lt.mpr h.2, h.2.lt_or_eq.imp_right (fun he => ht e f h.1 he.symm)⟩
  rw [phase_formula P (fun e f => τ f < τ e) (fun e => lt_irrefl _) (order_nodup τ) ho,
    order_all]

end PauliReadout
