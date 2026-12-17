/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-!
# Spectral clustering: RatioCut as a Laplacian quadratic form

For a finite simple graph `G` on `n` vertices and a vertex set `A` with complement `Ā`
(`a = |A|`, `b = |Ā|`, both positive), let `cut(A)` be the number of edges between `A` and `Ā`
and `RatioCut(A) = cut(A)/a + cut(A)/b`. Define the vector
`f = √(b/a)` on `A` and `f = -√(a/b)` on `Ā`.

* `RatioCut.sum_f`: `f ⟂ 𝟙`.
* `RatioCut.sum_f_sq`: `‖f‖² = n`.
* `RatioCut.quad_f` (**von Luxburg, Prop. 5.1**): `fᵀ L f = n · RatioCut(A)`, where `L` is the
  graph Laplacian. Hence minimizing RatioCut is minimizing the Rayleigh quotient `fᵀLf / ‖f‖²`
  over this discrete family of vectors orthogonal to `𝟙`; relaxing to all real `f ⟂ 𝟙` gives
  the second Laplacian eigenvector, i.e. spectral clustering
  (`RatioCut.lap_f`: the same identity for `Matrix.toLinearMap₂'` of `G.lapMatrix ℝ`).

## References

* L. Hagen, A. B. Kahng, *New spectral methods for ratio cut partitioning and clustering*,
  IEEE Trans. CAD 11 (1992), 1074–1085.
* U. von Luxburg, *A tutorial on spectral clustering*, Stat. Comput. 17 (2007), 395–416, §5.
-/

open Finset Real

namespace RatioCut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of edges between `A` and its complement. -/
def cut (A : Finset V) : ℝ := ∑ i ∈ A, ∑ j ∈ Aᶜ, if G.Adj i j then 1 else 0

/-- The RatioCut objective. -/
noncomputable def ratioCut (A : Finset V) : ℝ := cut G A / #A + cut G A / #Aᶜ

/-- The relaxation vector of the cut `A`. -/
noncomputable def f (A : Finset V) (i : V) : ℝ :=
  if i ∈ A then √((#Aᶜ : ℝ) / #A) else -√((#A : ℝ) / #Aᶜ)

variable {A : Finset V}

theorem f_mem {i : V} (hi : i ∈ A) : f A i = √((#Aᶜ : ℝ) / #A) := by
  simp only [f, hi, ↓reduceIte]

theorem f_not_mem {i : V} (hi : i ∈ Aᶜ) : f A i = -√((#A : ℝ) / #Aᶜ) := by
  simp only [f, mem_compl.1 hi, ↓reduceIte]

theorem sum_f (ha : 0 < #A) (hb : 0 < #Aᶜ) : ∑ i, f A i = 0 := by
  have ha' : (0 : ℝ) < #A := by exact_mod_cast ha
  have hb' : (0 : ℝ) < #Aᶜ := by exact_mod_cast hb
  rw [← sum_add_sum_compl A, sum_congr rfl fun i hi => f_mem hi,
    sum_congr rfl fun i hi => f_not_mem hi, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    sqrt_div' _ hb'.le, sqrt_div' _ ha'.le]
  have h1 : √(#A : ℝ) ≠ 0 := (sqrt_pos.2 ha').ne'
  have h2 : √(#Aᶜ : ℝ) ≠ 0 := (sqrt_pos.2 hb').ne'
  field_simp
  rw [sq_sqrt ha'.le, sq_sqrt hb'.le]
  ring

theorem card_add (A : Finset V) : (Fintype.card V : ℝ) = #A + #Aᶜ := by
  rw [← Nat.cast_add, card_add_card_compl]

theorem sum_f_sq (ha : 0 < #A) (hb : 0 < #Aᶜ) : ∑ i, f A i ^ 2 = Fintype.card V := by
  have ha' : (0 : ℝ) < #A := by exact_mod_cast ha
  have hb' : (0 : ℝ) < #Aᶜ := by exact_mod_cast hb
  rw [← sum_add_sum_compl A,
    sum_congr rfl (fun i hi => by rw [f_mem hi] :
      ∀ i ∈ A, f A i ^ 2 = √((#Aᶜ : ℝ) / #A) ^ 2),
    sum_congr rfl (fun i hi => by rw [f_not_mem hi] :
      ∀ i ∈ Aᶜ, f A i ^ 2 = (-√((#A : ℝ) / #Aᶜ)) ^ 2), sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, neg_sq, sq_sqrt (by positivity), sq_sqrt (by positivity), card_add A]
  field_simp
  ring

/-- The Laplacian quadratic form, as a sum over ordered adjacent pairs. -/
noncomputable def quad (x : V → ℝ) : ℝ := (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2

theorem cut_symm (A : Finset V) :
    ∑ i ∈ Aᶜ, ∑ j ∈ A, (if G.Adj i j then (1 : ℝ) else 0) = cut G A := by
  rw [cut, sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [G.adj_comm]

/-- **RatioCut is a Laplacian quadratic form.** -/
theorem quad_f (ha : 0 < #A) (hb : 0 < #Aᶜ) :
    quad G (f A) = Fintype.card V * ratioCut G A := by
  have ha' : (0 : ℝ) < #A := by exact_mod_cast ha
  have hb' : (0 : ℝ) < #Aᶜ := by exact_mod_cast hb
  set p := √((#Aᶜ : ℝ) / #A)
  set q := √((#A : ℝ) / #Aᶜ)
  have hp : p ^ 2 = #Aᶜ / #A := sq_sqrt (by positivity)
  have hq : q ^ 2 = #A / #Aᶜ := sq_sqrt (by positivity)
  have hpq : p * q = 1 := by
    rw [← sqrt_mul (by positivity), div_mul_div_comm, mul_comm (#Aᶜ : ℝ),
      div_self (by positivity), sqrt_one]
  have inner : ∀ i, ∑ j, (if G.Adj i j then (f A i - f A j) ^ 2 else 0) =
      ∑ j ∈ A, (if G.Adj i j then (f A i - p) ^ 2 else 0) +
        ∑ j ∈ Aᶜ, (if G.Adj i j then (f A i + q) ^ 2 else 0) := by
    intro i
    rw [← sum_add_sum_compl A]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [f_mem hj]
    · exact sum_congr rfl fun j hj => by rw [f_not_mem hj, sub_neg_eq_add]
  simp only [quad, inner]
  rw [← sum_add_sum_compl A]
  have e1 : ∑ i ∈ A, (∑ j ∈ A, (if G.Adj i j then (f A i - p) ^ 2 else 0) +
      ∑ j ∈ Aᶜ, (if G.Adj i j then (f A i + q) ^ 2 else 0)) = (p + q) ^ 2 * cut G A := by
    rw [cut, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [f_mem hi, sub_self, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero,
      zero_add, mul_ite, mul_one, mul_zero]
    rfl
  have e2 : ∑ i ∈ Aᶜ, (∑ j ∈ A, (if G.Adj i j then (f A i - p) ^ 2 else 0) +
      ∑ j ∈ Aᶜ, (if G.Adj i j then (f A i + q) ^ 2 else 0)) = (p + q) ^ 2 * cut G A := by
    rw [← cut_symm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [f_not_mem hi, neg_add_cancel, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self, sum_const_zero,
      add_zero, mul_ite, mul_one, mul_zero]
    exact sum_congr rfl fun j _ => by rw [show -q - p = -(p + q) by ring, neg_sq]
  rw [e1, e2, ratioCut, card_add A]
  have hsq : (p + q) ^ 2 = #Aᶜ / #A + #A / #Aᶜ + 2 := by
    rw [add_sq, hp, hq, mul_assoc, hpq]; ring
  rw [hsq]
  field_simp
  ring

/-- The same identity for the Laplacian matrix of `G`. -/
theorem lap_f (ha : 0 < #A) (hb : 0 < #Aᶜ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) (f A) (f A) = Fintype.card V * ratioCut G A := by
  rw [SimpleGraph.lapMatrix_toLinearMap₂', ← quad_f G ha hb]
  rfl

end RatioCut
