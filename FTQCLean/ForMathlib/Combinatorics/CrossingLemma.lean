/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The crossing lemma (probabilistic amplification)

A drawing of a graph with `n` vertices and `m` edges in the plane has at least `m - 3n`
crossings: delete one edge per crossing and apply Euler's bound `m ≤ 3n` for planar graphs.
Applying this linear bound to a random induced subdrawing amplifies it to the **crossing
lemma** of Ajtai–Chvátal–Newborn–Szemerédi and Leighton: if `m ≥ 4n` then the number of
crossings is at least `m³ / (64 n²)`.

We isolate the combinatorial content. Edges are abstract objects `e` with a set `ends e` of at
most two vertices, crossings are abstract objects `c` with a set `cr c` of exactly four vertices
(the endpoints of the two crossing edges), and the linear bound is assumed for every induced
subdrawing: `#{e : ends e ⊆ S} ≤ #{c : cr c ⊆ S} + 3 #S` for all vertex sets `S`.

* `sum_w_superset`: for the `p`-random subset `S`, `P(A ⊆ S) = p^#A`;
* `expectation_ineq`: `m p² ≤ X p⁴ + 3 n p` for `0 ≤ p ≤ 1`, where `X` is the number of
  crossings;
* `crossing_lemma`: if `4n ≤ m` then `m³ ≤ 64 n² X`.

## References

* M. Ajtai, V. Chvátal, M. M. Newborn and E. Szemerédi, *Crossing-free subgraphs*, Ann.
  Discrete Math. 12 (1982); F. T. Leighton, *Complexity Issues in VLSI* (MIT Press, 1983).
* M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, Ch. 40 (the proof here).
-/

open Finset

namespace CrossingLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of `S` under the `p`-random subset distribution. -/
noncomputable def w (p : ℝ) (S : Finset V) : ℝ := p ^ #S * (1 - p) ^ #(univ \ S)

theorem sum_w_superset (p : ℝ) (A : Finset V) :
    ∑ S ∈ (univ : Finset V).powerset, w p S * (if A ⊆ S then 1 else 0) = p ^ #A := by
  have h := prod_add (fun _ => p) (fun v => if v ∈ A then 0 else 1 - p) (univ : Finset V)
  have hL : ∏ v ∈ (univ : Finset V), (p + if v ∈ A then 0 else 1 - p) = p ^ #A := by
    rw [← prod_filter_mul_prod_filter_not univ (· ∈ A)]
    have h1 : ∏ v ∈ univ.filter (· ∈ A), (p + if v ∈ A then 0 else 1 - p) = p ^ #A := by
      rw [prod_congr rfl fun v hv => by rw [ite_eq_left (mem_filter.1 hv).2, add_zero]]
      rw [prod_const, filter_mem_eq_inter, univ_inter]
    have h2 : ∏ v ∈ univ.filter (· ∉ A), (p + if v ∈ A then 0 else 1 - p) = 1 := by
      refine prod_eq_one fun v hv => ?_
      rw [ite_eq_right (mem_filter.1 hv).2]; ring
    rw [h1, h2, mul_one]
  rw [hL] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_const, w]
  by_cases hA : A ⊆ S
  · rw [ite_eq_left hA, mul_one]
    congr 1
    rw [prod_congr rfl fun v hv => ite_eq_right (fun h => (mem_sdiff.1 hv).2 (hA h)), prod_const]
  · rw [ite_eq_right hA, mul_zero]
    obtain ⟨v, hvA, hvS⟩ := not_subset.1 hA
    rw [Finset.prod_eq_zero (f := fun v => if v ∈ A then (0 : ℝ) else 1 - p)
      (mem_sdiff.2 ⟨mem_univ v, hvS⟩) (by simp [hvA]), mul_zero]

theorem w_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset V) : 0 ≤ w p S :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- The expected number of objects whose vertex set survives. -/
theorem expect_count {ι : Type*} [Fintype ι] (p : ℝ) (A : ι → Finset V) :
    ∑ S ∈ (univ : Finset V).powerset, w p S * ∑ e, (if A e ⊆ S then (1 : ℝ) else 0) =
      ∑ e, p ^ #(A e) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_w_superset p (A e)

theorem card_eq_sum (S : Finset V) : (#S : ℝ) = ∑ v, (if ({v} : Finset V) ⊆ S then 1 else 0) := by
  simp only [singleton_subset_iff]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {ends : ι → Finset V} {cr : κ → Finset V}

/-- **The expectation inequality** `m p² ≤ X p⁴ + 3 n p`. -/
theorem expectation_ineq (hends : ∀ e, #(ends e) ≤ 2) (hcr : ∀ c, #(cr c) = 4)
    (hlin : ∀ S : Finset V, ∑ e, (if ends e ⊆ S then (1 : ℝ) else 0) ≤
      ∑ c, (if cr c ⊆ S then (1 : ℝ) else 0) + 3 * #S) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Fintype.card ι : ℝ) * p ^ 2 ≤ Fintype.card κ * p ^ 4 + 3 * Fintype.card V * p := by
  have hsum := sum_le_sum fun S (_ : S ∈ (univ : Finset V).powerset) =>
    mul_le_mul_of_nonneg_left (hlin S) (w_nonneg hp0 hp1 S)
  simp only [mul_add, sum_add_distrib, card_eq_sum, mul_sum] at hsum
  have h3 : ∑ S ∈ (univ : Finset V).powerset, ∑ v, w p S * (3 * (if ({v} : Finset V) ⊆ S
      then (1 : ℝ) else 0)) = 3 * Fintype.card V * p := by
    rw [sum_comm]
    have : ∀ v : V, ∑ S ∈ (univ : Finset V).powerset,
        w p S * (3 * (if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0)) = 3 * p := by
      intro v
      have := sum_w_superset p ({v} : Finset V)
      rw [card_singleton, pow_one] at this
      calc ∑ S ∈ (univ : Finset V).powerset,
            w p S * (3 * (if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0))
          = 3 * ∑ S ∈ (univ : Finset V).powerset,
              w p S * (if ({v} : Finset V) ⊆ S then (1 : ℝ) else 0) := by
            rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
        _ = 3 * p := by rw [this]
    rw [sum_congr rfl fun v _ => this v, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hE : ∑ S ∈ (univ : Finset V).powerset, ∑ e, w p S * (if ends e ⊆ S then (1 : ℝ) else 0)
      = ∑ e, p ^ #(ends e) := by
    rw [← expect_count]; simp only [mul_sum]
  have hC : ∑ S ∈ (univ : Finset V).powerset, ∑ c, w p S * (if cr c ⊆ S then (1 : ℝ) else 0)
      = Fintype.card κ * p ^ 4 := by
    rw [← sum_congr rfl fun S _ => mul_sum _ _ _, expect_count]
    simp only [hcr, sum_const, card_univ, nsmul_eq_mul]
  have hm : (Fintype.card ι : ℝ) * p ^ 2 ≤ ∑ e, p ^ #(ends e) := by
    have : ∀ e, p ^ 2 ≤ p ^ #(ends e) := fun e => pow_le_pow_of_le_one hp0 hp1 (hends e)
    calc (Fintype.card ι : ℝ) * p ^ 2 = ∑ _e : ι, p ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ e, p ^ #(ends e) := sum_le_sum fun e _ => this e
  rw [hE, hC, h3] at hsum
  linarith

/-- **The crossing lemma**: `m ≥ 4n` gives at least `m³ / (64 n²)` crossings. -/
theorem crossing_lemma (hends : ∀ e, #(ends e) ≤ 2) (hcr : ∀ c, #(cr c) = 4)
    (hlin : ∀ S : Finset V, ∑ e, (if ends e ⊆ S then (1 : ℝ) else 0) ≤
      ∑ c, (if cr c ⊆ S then (1 : ℝ) else 0) + 3 * #S) (hn : 0 < Fintype.card V)
    (hm : 4 * Fintype.card V ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) ^ 3 ≤ 64 * (Fintype.card V : ℝ) ^ 2 * Fintype.card κ := by
  set m : ℝ := (Fintype.card ι : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set X : ℝ := (Fintype.card κ : ℝ)
  have hn' : 0 < n := by simp only [n]; exact_mod_cast hn
  have hm' : 4 * n ≤ m := by simp only [n, m]; exact_mod_cast hm
  have hmpos : 0 < m := by linarith
  set p := 4 * n / m
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by rw [div_le_one hmpos]; exact hm'
  have h := expectation_ineq hends hcr hlin hp0 hp1
  simp only [p] at h
  rw [← sub_nonneg] at h ⊢
  have key : 64 * n ^ 2 * X - m ^ 3 =
      (X * (4 * n / m) ^ 4 + 3 * n * (4 * n / m) - m * (4 * n / m) ^ 2) * (m ^ 4 / (4 * n ^ 2))
    := by
    field_simp
    ring
  rw [key]
  exact mul_nonneg h (by positivity)

end CrossingLemma
