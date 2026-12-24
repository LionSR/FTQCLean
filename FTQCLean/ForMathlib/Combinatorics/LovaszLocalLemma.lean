/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The Lovász Local Lemma

Let `Ω` be a finite set with nonnegative weights `m ω` (a finite measure, `w E = ∑_{ω ∈ E} m ω`)
and let `(A_i)_{i ∈ ι}` be finitely many "bad" events. Each event `i` has a set `Γ i` of
neighbours. Write `avoid S` for the outcomes in none of the `A_j`, `j ∈ S`.

**Theorem** (`LLL.prod_le_avoid`, lopsided asymmetric form). Suppose `0 ≤ x_i < 1` and, for every
`i` and every `S` disjoint from `Γ i` with `i ∉ S`,

`w(A_i ∩ avoid S) ≤ x_i ∏_{j ∈ Γ i} (1 - x_j) · w(avoid S)`.

Then `w(avoid ι) ≥ ∏_i (1 - x_i) · w(Ω)`. In particular, if `w(Ω) > 0` some outcome avoids all
the events (`LLL.exists_avoid`). The hypothesis holds when `A_i` is independent of the events
outside `Γ i ∪ {i}` and `w(A_i) ≤ x_i ∏_{Γ i} (1 - x_j) w(Ω)`; the lopsided form (Erdős–Spencer)
asks only for the inequality.

**Proof.** By strong induction on `S`, `w(A_i ∩ avoid S) ≤ x_i w(avoid S)` for `i ∉ S`
(`LLL.key`). Split `S` into `S₁ = S ∩ Γ i` and `S₂ = S \ Γ i`. The numerator is at most
`w(A_i ∩ avoid S₂) ≤ x_i ∏_{Γ i} (1 - x_j) w(avoid S₂)`. Adding the elements `j` of `S₁` one at a
time, each step keeps at least a `1 - x_j` fraction by the induction hypothesis for a smaller
set, so `w(avoid S) ≥ ∏_{S₁} (1 - x_j) w(avoid S₂) ≥ ∏_{Γ i} (1 - x_j) w(avoid S₂)`.

**Symmetric form** (`LLL.exists_avoid_symm`). If every `|Γ i| ≤ d`, the lopsided hypothesis
holds with `p` in place of `x_i ∏ (1 - x_j)`, and `e p (d + 1) ≤ 1`, some outcome avoids all
events: take `x_i = 1/(d + 2)` and use `(1 + 1/(d + 1))^{d + 1} ≤ e`.

## References

* P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related
  questions*, in Infinite and Finite Sets (1975).
* P. Erdős and J. Spencer, *Lopsided Lovász Local Lemma and Latin transversals*, Discrete Appl.
  Math. 30 (1991).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley (2016), Ch. 5.
-/

open Finset

namespace LLL

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The weight of a set of outcomes. -/
def w (m : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, m ω

/-- The outcomes avoiding all events `A_j`, `j ∈ S`. -/
def avoid (A : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

variable {m : Ω → ℝ} {A : ι → Finset Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem w_nonneg (hm : ∀ ω, 0 ≤ m ω) (E : Finset Ω) : 0 ≤ w m E :=
  sum_nonneg fun ω _ => hm ω

omit [Fintype Ω] [DecidableEq Ω] in
theorem w_mono (hm : ∀ ω, 0 ≤ m ω) {E F : Finset Ω} (h : E ⊆ F) : w m E ≤ w m F :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hm ω

theorem avoid_empty : avoid A ∅ = univ := by
  ext ω
  simp [avoid]

theorem avoid_anti {S T : Finset ι} (h : S ⊆ T) : avoid A T ⊆ avoid A S := by
  intro ω hω
  simp only [avoid, mem_filter, mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (h hj)

/-- Adding an event: `w(avoid S) = w(avoid (S ∪ {j})) + w(A_j ∩ avoid S)`. -/
theorem w_avoid_insert [DecidableEq ι] (j : ι) (S : Finset ι) :
    w m (avoid A S) = w m (avoid A (insert j S)) + w m (A j ∩ avoid A S) := by
  have h1 : avoid A (insert j S) = (avoid A S).filter fun ω => ω ∉ A j := by
    ext ω
    simp only [avoid, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    tauto
  have h2 : A j ∩ avoid A S = (avoid A S).filter fun ω => ¬ ω ∉ A j := by
    ext ω
    simp only [mem_inter, mem_filter, not_not]
    tauto
  rw [h1, h2, w, w, w, sum_filter_add_sum_filter_not]

variable {Γ : ι → Finset ι} {x : ι → ℝ}

/-- One step: if the bound holds for `(j, T)`, adding `j` keeps a `1 - x_j` fraction. -/
theorem step [DecidableEq ι] {j : ι} {T : Finset ι}
    (h : w m (A j ∩ avoid A T) ≤ x j * w m (avoid A T)) :
    (1 - x j) * w m (avoid A T) ≤ w m (avoid A (insert j T)) := by
  have := w_avoid_insert (m := m) (A := A) j T
  linarith

/-- **The key inequality** `w(A_i ∩ avoid S) ≤ x_i w(avoid S)` for `i ∉ S`. -/
theorem key (hm : ∀ ω, 0 ≤ m ω) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hdep : ∀ i (S : Finset ι), Disjoint S (Γ i) → i ∉ S →
      w m (A i ∩ avoid A S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * w m (avoid A S))
    (S : Finset ι) : ∀ i, i ∉ S → w m (A i ∩ avoid A S) ≤ x i * w m (avoid A S) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
  intro i hi
  set S₁ := S.filter (· ∈ Γ i)
  set S₂ := S.filter (· ∉ Γ i)
  have hS : S = S₁ ∪ S₂ := (filter_union_filter_not_eq (p := (· ∈ Γ i)) S).symm
  -- the denominator: removing `S₁` one element at a time
  have hden : ∀ U ⊆ S₁,
      (∏ j ∈ U, (1 - x j)) * w m (avoid A S₂) ≤ w m (avoid A (U ∪ S₂)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert j U hjU ihU =>
      intro hU
      have hjS₁ : j ∈ S₁ := hU (mem_insert_self j U)
      have hjΓ : j ∈ Γ i := (mem_filter.1 hjS₁).2
      have hjS₂ : j ∉ S₂ := fun h => (mem_filter.1 h).2 hjΓ
      have hsub : U ∪ S₂ ⊂ S := by
        refine ssubset_of_subset_of_ne ?_ fun h => ?_
        · refine union_subset (fun y hy => ?_) (filter_subset _ _)
          exact (mem_filter.1 (hU (mem_insert_of_mem hy))).1
        · have : j ∈ U ∪ S₂ := h ▸ (mem_filter.1 hjS₁).1
          rcases mem_union.1 this with h' | h'
          · exact hjU h'
          · exact hjS₂ h'
      have hjT : j ∉ U ∪ S₂ := by
        rw [mem_union]
        tauto
      have hstep := step (ih _ hsub j hjT)
      have hU' := ihU ((subset_insert j U).trans hU)
      rw [prod_insert hjU, insert_union]
      have h1 : 0 ≤ 1 - x j := by linarith [hx1 j]
      calc (1 - x j) * (∏ k ∈ U, (1 - x k)) * w m (avoid A S₂)
          = (1 - x j) * ((∏ k ∈ U, (1 - x k)) * w m (avoid A S₂)) := by ring
        _ ≤ (1 - x j) * w m (avoid A (U ∪ S₂)) := mul_le_mul_of_nonneg_left hU' h1
        _ ≤ _ := hstep
  have hden' := hden S₁ le_rfl
  rw [← hS] at hden'
  -- `∏_{Γ i} ≤ ∏_{S₁}` since the factors lie in `[0, 1]`
  have hprod : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
    have hsub : S₁ ⊆ Γ i := fun j hj => (mem_filter.1 hj).2
    rw [← prod_sdiff hsub]
    have h0 : 0 ≤ ∏ j ∈ S₁, (1 - x j) := prod_nonneg fun j _ => by linarith [hx1 j]
    have hle1 : ∏ j ∈ Γ i \ S₁, (1 - x j) ≤ 1 :=
      prod_le_one₀ (fun j _ => by linarith [hx1 j]) fun j _ => by linarith [hx0 j]
    nlinarith
  have hnum : w m (A i ∩ avoid A S) ≤ w m (A i ∩ avoid A S₂) :=
    w_mono hm (inter_subset_inter le_rfl (avoid_anti (hS ▸ subset_union_right)))
  have hdis : Disjoint S₂ (Γ i) := disjoint_left.2 fun j hj hj' => (mem_filter.1 hj).2 hj'
  have hiS₂ : i ∉ S₂ := fun h => hi (mem_filter.1 h).1
  have h2 := hdep i S₂ hdis hiS₂
  have hw2 := w_nonneg hm (avoid A S₂)
  calc w m (A i ∩ avoid A S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * w m (avoid A S₂) := hnum.trans h2
    _ = x i * ((∏ j ∈ Γ i, (1 - x j)) * w m (avoid A S₂)) := by ring
    _ ≤ x i * ((∏ j ∈ S₁, (1 - x j)) * w m (avoid A S₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hw2) (hx0 i)
    _ ≤ x i * w m (avoid A S) := mul_le_mul_of_nonneg_left hden' (hx0 i)

/-- **The Lovász Local Lemma** (lopsided, asymmetric form):
`w(avoid ι) ≥ ∏_i (1 - x_i) w(Ω)`. -/
theorem prod_le_avoid [Fintype ι] (hm : ∀ ω, 0 ≤ m ω) (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hdep : ∀ i (S : Finset ι), Disjoint S (Γ i) → i ∉ S →
      w m (A i ∩ avoid A S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * w m (avoid A S)) :
    (∏ i, (1 - x i)) * w m univ ≤ w m (avoid A univ) := by
  classical
  have : ∀ U : Finset ι, (∏ i ∈ U, (1 - x i)) * w m univ ≤ w m (avoid A U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [avoid_empty]
    | insert j U hjU ihU =>
      have hstep := step (key hm hx0 hx1 hdep U j hjU)
      rw [prod_insert hjU]
      have h1 : 0 ≤ 1 - x j := by linarith [hx1 j]
      calc (1 - x j) * (∏ k ∈ U, (1 - x k)) * w m univ
          = (1 - x j) * ((∏ k ∈ U, (1 - x k)) * w m univ) := by ring
        _ ≤ (1 - x j) * w m (avoid A U) := mul_le_mul_of_nonneg_left ihU h1
        _ ≤ _ := hstep
  exact this univ

/-- **Some outcome avoids all the events** when the total weight is positive. -/
theorem exists_avoid [Finite ι] (hm : ∀ ω, 0 ≤ m ω) (hpos : 0 < w m univ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hdep : ∀ i (S : Finset ι), Disjoint S (Γ i) → i ∉ S →
      w m (A i ∩ avoid A S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * w m (avoid A S)) :
    ∃ ω, ∀ i, ω ∉ A i := by
  cases nonempty_fintype ι
  have h := prod_le_avoid hm hx0 hx1 hdep
  have hprod : 0 < ∏ i, (1 - x i) := prod_pos fun i _ => by linarith [hx1 i]
  have hne : (avoid A univ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne] at h
    simp only [w, sum_empty] at h hpos
    nlinarith
  obtain ⟨ω, hω⟩ := hne
  simp only [avoid, mem_filter, mem_univ, true_and, forall_const] at hω
  exact ⟨ω, hω⟩

/-- `(d / (d + 1))^d ≥ 1 / e`, from `(1 + 1/d)^d ≤ e`. -/
theorem inv_exp_le (d : ℕ) : Real.exp (-1) ≤ ((d : ℝ) / (d + 1)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [pow_zero]
    exact Real.exp_le_one_iff.2 (by norm_num)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- `(1 + 1/d)^d ≤ exp 1`
  have h1 : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 / (d : ℝ))
    calc (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp (1 / d) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = Real.exp 1 := by rw [← Real.exp_natCast_mul]; field_simp
  have h2 : ((d : ℝ) / (d + 1)) ^ d = 1 / (1 + 1 / (d : ℝ)) ^ d := by
    rw [one_div, ← inv_pow]
    congr 1
    field_simp
  rw [h2, Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) h1

/-- **The symmetric Lovász Local Lemma** (lopsided form). If each event has at most `d`
neighbours, `w(A_i ∩ avoid S) ≤ p w(avoid S)` whenever `S` avoids `Γ i ∪ {i}`, and
`e p (d + 1) ≤ 1`, then some outcome avoids all the events. -/
theorem exists_avoid_symm [Finite ι] (hm : ∀ ω, 0 ≤ m ω) (hpos : 0 < w m univ) {p : ℝ}
    {d : ℕ} (hΓ : ∀ i, #(Γ i) ≤ d)
    (hdep : ∀ i (S : Finset ι), Disjoint S (Γ i) → i ∉ S →
      w m (A i ∩ avoid A S) ≤ p * w m (avoid A S))
    (hp : Real.exp 1 * p * (d + 1) ≤ 1) :
    ∃ ω, ∀ i, ω ∉ A i := by
  set y : ℝ := 1 / (d + 2)
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hd2 : (0 : ℝ) < d + 2 := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by
    rw [div_lt_one hd2]
    linarith
  refine exists_avoid (Γ := Γ) (x := fun _ => y) hm hpos (fun _ => hy0) (fun _ => hy1)
    fun i S hS hi => ?_
  refine (hdep i S hS hi).trans (mul_le_mul_of_nonneg_right ?_ (w_nonneg hm _))
  have hr : 1 - y = ((d : ℝ) + 1) / (d + 2) := by
    simp only [y]
    field_simp
    ring
  have hyr : y * (1 - y) ^ d = (1 - y) ^ (d + 1) / (d + 1) := by
    rw [hr, pow_succ]
    simp only [y]
    field_simp
  have hexp : Real.exp (-1) ≤ (1 - y) ^ (d + 1) := by
    have := inv_exp_le (d + 1)
    push_cast at this
    rw [hr, show (d : ℝ) + 2 = d + 1 + 1 by ring]
    exact this
  have hpe : p ≤ Real.exp (-1) / (d + 1) := by
    have hinv : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ hd1]
    calc p * (d + 1) = Real.exp (-1) * (Real.exp 1 * p * (d + 1)) := by
          linear_combination (-(p * (d + 1))) * hinv
      _ ≤ Real.exp (-1) * 1 := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = Real.exp (-1) := mul_one _
  have hprod : (1 - y) ^ d ≤ ∏ _j ∈ Γ i, (1 - y) := by
    rw [prod_const]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (hΓ i)
  calc p ≤ Real.exp (-1) / (d + 1) := hpe
    _ ≤ (1 - y) ^ (d + 1) / (d + 1) := div_le_div_of_nonneg_right hexp hd1.le
    _ = y * (1 - y) ^ d := hyr.symm
    _ ≤ y * ∏ _j ∈ Γ i, (1 - y) := mul_le_mul_of_nonneg_left hprod hy0

end LLL
