/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityFaultSupport

/-!
# Coherent Pauli histories in the native comparator

Each list entry is one chronological native SUM occurrence followed by its
Pauli. The folded error retains its central phase as well as both coordinates.
An edge phase mask accounts for all controls sharing a dirty verifier wire.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

/-- A native time slot and its full post-gate Pauli, including phase. -/
abbrev ComparePauli (I K : Type) (p : ℕ) := (K × Bool) × Error I K p

/-- Move each accumulated Pauli through the next native comparator, then
multiply the new fault on the left. Order controls the central Weyl phase. -/
def comparePauliFold (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (P : Error I K p) : Error I K p :=
  xs.foldl (fun Q entry => entry.2 * evolve p edges entry.1 Q) P

/-- The actual matrix history, without any intermediate measurement. -/
noncomputable def compareHistory (edges : Addresses I K) :
    List (ComparePauli I K p) → Matrix (Packet I K p) (Packet I K p) ℂ
  | [] => 1
  | x :: xs => compareHistory edges xs * (x.2.toMatrix * (stepGate p edges x.1).op)

/-- Exact matrix factorization, so the simplification is valid on every
coherent superposition and with an untouched reference register. -/
theorem compareHistory_mul_pauli (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (P : Error I K p) :
    compareHistory p edges xs * P.toMatrix =
      (comparePauliFold p edges xs P).toMatrix *
        (steps p edges (xs.map Prod.fst)).op := by
  induction xs generalizing P with
  | nil => simp [compareHistory, comparePauliFold, steps]
  | cons x xs ih =>
    rw [compareHistory, Matrix.mul_assoc, Matrix.mul_assoc, stepGate_mul_error,
      ← Matrix.mul_assoc x.2.toMatrix, ← map_mul, ← Matrix.mul_assoc, ih]
    simp only [comparePauliFold, List.foldl_cons, List.map_cons, steps, UnitaryCircuit.op_comp,
      Matrix.mul_assoc]

/-- The folded operator agrees with the physical history at the full
output packet, not just after taking absolute squares of the entries. -/
theorem compareHistory_eq (edges : Addresses I K) (xs : List (ComparePauli I K p)) :
    compareHistory p edges xs =
      (comparePauliFold p edges xs 1).toMatrix *
        (steps p edges (xs.map Prod.fst)).op := by
  simpa only [map_one, Matrix.mul_one] using compareHistory_mul_pauli p edges xs 1

/-- A coherent expansion over histories on one fixed schedule retains
complex weights. The matrix identity does not dephase across faults. -/
theorem sum_compareHistory_eq {A : Type} (edges : Addresses I K) (S : Finset A)
    (w : A → ℂ) (xs : A → List (ComparePauli I K p)) (bs : List (K × Bool))
    (h : ∀ a ∈ S, (xs a).map Prod.fst = bs) :
    (∑ a ∈ S, w a • compareHistory p edges (xs a)) =
      (∑ a ∈ S, w a • (comparePauliFold p edges (xs a) 1).toMatrix) *
        (steps p edges bs).op := by
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [compareHistory_eq, h a ha, Matrix.smul_mul]

omit [Fintype I] [Fintype K] in
private theorem evolve_cat_x (edges : Addresses I K) (b : K × Bool)
    (P : Error I K p) (i : I) : (evolve p edges b P).x (.inl i) = P.x (.inl i) := by
  by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun, target]

/-- Every cat X shift comes from an incoming shift or a direct cat shift
at a fault occurrence. In contrast, cat Z can propagate from a verifier. -/
theorem comparePauliFold_cat_x (edges : Addresses I K) (xs : List (ComparePauli I K p))
    (P : Error I K p) (i : I) :
    (comparePauliFold p edges xs P).x (.inl i) =
      P.x (.inl i) + (xs.map fun x => x.2.x (.inl i)).sum := by
  induction xs generalizing P with
  | nil => simp [comparePauliFold]
  | cons x xs ih =>
    rw [show comparePauliFold p edges (x :: xs) P =
      comparePauliFold p edges xs (x.2 * evolve p edges x.1 P) from rfl, ih]
    simp only [GenPauli.mul_x, Pi.add_apply, evolve_cat_x, List.map_cons, List.sum_cons]
    abel

/-- The support budget separates direct cat errors from verifier phase
errors, which can return to the cat at either endpoint of their edge. -/
def ComparePhaseMask (T : Set I) (J : Set K)
    (P : Error I K p) : Prop :=
  (∀ i ∉ T, P.x (.inl i) = 0 ∧ P.z (.inl i) = 0) ∧ (∀ j ∉ J, P.z (.inr j) = 0)

omit [DecidableEq I] [DecidableEq K] in
private theorem comparePhaseMask_mul (T : Set I) (J : Set K)
    (P Q : Error I K p) (hP : ComparePhaseMask p T J P)
    (hQ : ComparePhaseMask p T J Q) :
    ComparePhaseMask p T J (P * Q) := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · simp [GenPauli.mul_x, GenPauli.mul_z, (hP.1 i hi).1, (hP.1 i hi).2,
      (hQ.1 i hi).1, (hQ.1 i hi).2]
  · simp [GenPauli.mul_z, hP.2 j hj, hQ.2 j hj]

omit [Fintype I] [Fintype K] in
private theorem comparePhaseMask_evolve (edges : Addresses I K) (T : Set I) (J : Set K)
    (hJ : ∀ j ∈ J, (edges j).1 ∈ T ∧ (edges j).2 ∈ T)
    (b : K × Bool) (P : Error I K p) (hP : ComparePhaseMask p T J P) :
    ComparePhaseMask p T J (evolve p edges b P) := by
  refine ⟨fun i hi => ⟨(evolve_cat_x p edges b P i).trans (hP.1 i hi).1, ?_⟩, fun j hj => ?_⟩
  · have hz := (hP.1 i hi).2
    by_cases hc : (Sum.inl i : Site I K) = control edges b
    · have hnot : b.1 ∉ J := by
        intro hm
        cases hb : b.2
        · apply hi
          rw [show i = (edges b.1).1 by simpa [control, hb] using hc]
          exact (hJ b.1 hm).1
        · apply hi
          rw [show i = (edges b.1).2 by simpa [control, hb] using hc]
          exact (hJ b.1 hm).2
      have ht : P.z (target b) = 0 := hP.2 b.1 hnot
      rw [hc] at hz
      by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
        hc, hz, ht]
    · by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
        Function.update_of_ne hc, hz]
  · have hz := hP.2 j hj
    by_cases hb : b.2 <;> simp [evolve, hb, QuditPauli.sumGateFun, QuditPauli.sumGateInvFun,
      control, hz]

/-- A fixed support mask for every branch of a coherent fault expansion.
The mask need not be tight and its justification does not depend on
cancellation of phases or measurement probabilities. -/
theorem comparePauliFold_mask (edges : Addresses I K) (T : Set I) (J : Set K)
    (hJ : ∀ j ∈ J, (edges j).1 ∈ T ∧ (edges j).2 ∈ T)
    (xs : List (ComparePauli I K p)) (P : Error I K p)
    (hP : ComparePhaseMask p T J P)
    (hx : ∀ x ∈ xs, ComparePhaseMask p T J x.2) :
    ComparePhaseMask p T J (comparePauliFold p edges xs P) := by
  induction xs generalizing P with
  | nil => exact hP
  | cons x xs ih =>
    exact ih _ (comparePhaseMask_mul p T J _ _
      (hx x (List.mem_cons_self ..)) (comparePhaseMask_evolve p edges T J hJ x.1 P hP))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

end FTQCLean.AharonovBenOr.Cat.Equality
