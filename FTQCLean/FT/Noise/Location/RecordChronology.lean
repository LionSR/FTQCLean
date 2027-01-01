/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.SignedDecodedBound
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Signed chronological bounds with changing record spaces

The budget is a specified seminorm on each interface, not the ambient
matrix operator norm. A forced physical location is evaluated once,
even when several minimal witnesses contain it.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.RecordChronology

/-- Only the seminorm properties needed by the signed estimate. -/
structure Gauge (V : Type) [AddCommGroup V] where
  size : V → ℝ
  nonneg : ∀ x, 0 ≤ size x
  zero : size 0 = 0
  add_le : ∀ x y, size (x + y) ≤ size x + size y
  zsmul_le : ∀ (c : ℤ) x, size (c • x) ≤ c.natAbs * size x

attribute [simp] Gauge.zero

variable {V : Type} [AddCommGroup V]

theorem Gauge.sum_le {I : Type} (g : Gauge V) (s : Finset I) (f : I → V) :
    g.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (g.add_le _ _).trans (add_le_add_right ih _)

/-- The input and output types of successive occurrences need not agree.
A state may already include every classical record and an external reference. -/
abbrev Slot (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    {n : ℕ} (i : Fin n) : Type :=
  V i.val →ₗ[ℝ] V (i.val + 1)

variable (States : ℕ → Type) [∀ k, AddCommGroup (States k)] [∀ k, Module ℝ (States k)]

/-- Evaluate in increasing time order. Currying exposes multi-linearity
in exactly the physical slots, while keeping the initial state linear. -/
def evalAt : (n : ℕ) → (V : ℕ → Type) → [∀ k, AddCommGroup (V k)] →
    [∀ k, Module ℝ (V k)] → V 0 →ₗ[ℝ] ((∀ i : Fin n, Slot V i) →ₘₗ[ℝ] V n)
  | 0, V, _, _ => {
      toFun := MultilinearMap.constOfIsEmpty (RingHom.id ℝ) (Slot V)
      map_add' := by intro x y; ext f; rfl
      map_smul' := by intro c x; ext f; rfl }
  | n + 1, V, _, _ => {
      toFun x := LinearMap.uncurryLeft {
        toFun op := evalAt n (fun k => V (k + 1)) (op x)
        map_add' := by
          intro a b
          exact (evalAt n (fun k => V (k + 1))).map_add (a x) (b x)
        map_smul' := by
          intro c a
          exact (evalAt n (fun k => V (k + 1))).map_smul c (a x) }
      map_add' := by
        intro x y
        ext f
        let a : V 0 →ₗ[ℝ] V 1 := f 0
        let E := evalAt n (fun k => V (k + 1))
        let t := Fin.tail f
        change E (a (x + y)) t = E (a x) t + E (a y) t
        rw [map_add, map_add, add_apply]
      map_smul' := by
        intro c x
        ext f
        let a : V 0 →ₗ[ℝ] V 1 := f 0
        let E := evalAt n (fun k => V (k + 1))
        let t := Fin.tail f
        change E (a (c • x)) t = c • E (a x) t
        rw [map_smul, map_smul, smul_apply] }

/-- The chronological evaluation along the supplied interface sequence. -/
abbrev eval (n : ℕ) : States 0 →ₗ[ℝ] ((∀ i : Fin n, Slot States i) →ₘₗ[ℝ] States n) :=
  evalAt n States

@[simp] theorem eval_zero (x : States 0) (f : ∀ i : Fin 0, Slot States i) :
    eval States 0 x f = x := rfl

theorem eval_succ (n : ℕ) (x : States 0) (f : ∀ i : Fin (n + 1), Slot States i) :
    eval States (n + 1) x f =
      eval (fun k => States (k + 1)) n (f 0 x) (fun i => f i.succ) := rfl

/-- Propagate the full column budget, not the largest individual
branch, through a schedule of changing finite record interfaces. -/
theorem eval_le (n : ℕ) (g : ∀ k, Gauge (States k)) (x : States 0)
    (f : ∀ i : Fin n, Slot States i) (b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ i y, (g (i.val + 1)).size (f i y) ≤ b i * (g i.val).size y) :
    (g n).size (eval States n x f) ≤ (∏ i, b i) * (g 0).size x := by
  induction n generalizing States with
  | zero => simp
  | succ n ih =>
    rw [eval_succ, Fin.prod_univ_succ]
    have h := ih (fun k => States (k + 1)) (fun k => g (k + 1))
      (f 0 x) (fun i => f i.succ) (fun i => b i.succ) (fun i => hb i.succ) (fun i y => hf i.succ y)
    refine h.trans ?_
    have hp : 0 ≤ ∏ i : Fin n, b i.succ := prod_nonneg fun i _ => hb i.succ
    calc
      _ ≤ (∏ i : Fin n, b i.succ) * (b 0 * (g 0).size x) :=
        mul_le_mul_of_nonneg_left (hf 0 x) hp
      _ = _ := by rw [← mul_assoc, mul_comm (∏ i : Fin n, b i.succ)]

open SignedExpansion

variable {States} {n : ℕ}

/-- An inclusive sum is the circuit with the forced differences and
the actual instrument elsewhere, including its physical reports. -/
theorem inclusive_le (g : ∀ k, Gauge (States k)) (x : States 0)
    (ideal actual : ∀ i : Fin n, Slot States i) (ε : Fin n → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (ha : ∀ i y, (g (i.val + 1)).size (actual i y) ≤ (g i.val).size y)
    (hd : ∀ i y, (g (i.val + 1)).size ((actual i - ideal i) y) ≤ ε i * (g i.val).size y)
    (S : Finset (Fin n)) :
    (g n).size (inclusiveTerm
        (fun F => eval States n x (markedInput (fun _ => (1 : ℝ)) ideal actual F)) S) ≤
      (∏ i ∈ S, ε i) * (g 0).size x := by
  rw [inclusiveTerm_markedInput]
  simp only [one_smul]
  let b (i : Fin n) := if i ∈ S then ε i else 1
  have he : (∏ i ∈ S, ε i) = ∏ i, b i := by
    rw [← prod_subset S.subset_univ (f := b)]
    · exact prod_congr rfl fun i hi => by simp [b, hi]
    · intro i _ hi
      simp [b, hi]
  rw [he]
  refine eval_le States n g x _ b (fun i => by by_cases hi : i ∈ S <;> simp [b, hi, hε]) ?_
  intro i y
  by_cases hi : i ∈ S
  · simpa [b, hi] using hd i y
  · simpa [b, hi] using ha i y

/-- Sum the signed coefficients after coalescing coincident witnesses.
The bound scales with the gauge of the initial state, not its trace. -/
theorem bad_le (g : ∀ k, Gauge (States k)) (x : States 0)
    (ideal actual : ∀ i : Fin n, Slot States i) (ε : Fin n → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (ha : ∀ i y, (g (i.val + 1)).size (actual i y) ≤ (g i.val).size y)
    (hd : ∀ i y, (g (i.val + 1)).size ((actual i - ideal i) y) ≤ ε i * (g i.val).size y)
    (ws : List (Finset (Fin n))) :
    (g n).size (badOperator
        (fun F => eval States n x (markedInput (fun _ => (1 : ℝ)) ideal actual F)) ws) ≤
      (∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (g 0).size x := by
  rw [badOperator_eq_inclusive, sum_mul]
  refine ((g n).sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  rw [mul_assoc]
  exact ((g n).zsmul_le _ _).trans
    (mul_le_mul_of_nonneg_left (inclusive_le g x ideal actual ε hε ha hd S) (Nat.cast_nonneg _))

/-- Once witness-free hybrid correctness has been proved for one and
the same physical decoder, the signed output estimate is immediate.
There is no conditioning on success or trace renormalization. -/
theorem decoded_le {Out : Type} [AddCommGroup Out] [Module ℝ Out]
    (g : ∀ k, Gauge (States k)) (gOut : Gauge Out) (x : States 0)
    (decode : States n →ₗ[ℝ] Out)
    (ideal actual : ∀ i : Fin n, Slot States i) (ε : Fin n → ℝ)
    (hε : ∀ i, 0 ≤ ε i)
    (ha : ∀ i y, (g (i.val + 1)).size (actual i y) ≤ (g i.val).size y)
    (hd : ∀ i y, (g (i.val + 1)).size ((actual i - ideal i) y) ≤ ε i * (g i.val).size y)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hgood : ∀ F ∈ witnessFree ws,
      decode (eval States n x (F.piecewise actual ideal)) = decode (eval States n x ideal))
    (hdecode : ∀ y, gOut.size (decode y) ≤ (g n).size y) :
    gOut.size (decode (eval States n x actual) - decode (eval States n x ideal)) ≤
      (∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i) *
        (g 0).size x := by
  rw [observe_sub_ideal_eq_bad (eval States n x) decode ideal actual ws h0 hgood]
  exact (hdecode _).trans (bad_le g x ideal actual ε hε ha hd ws)

end FTQCLean.RecordChronology
