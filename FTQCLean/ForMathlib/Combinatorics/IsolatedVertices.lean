/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Janson
import Mathlib.Data.Sym.Card

/-!
# Isolated vertices in the Erdős–Rényi graph

In the product measure on `V → Bool` from `Janson`, let `X` count the indices `i` for which
every coordinate in `A i` is absent. Then:

* `IsolatedVertices.pr_exists_le`: `Pr[X > 0] ≤ E X = ∑ᵢ ∏_{v ∈ Aᵢ} (1 - p v)`.
* `IsolatedVertices.pr_forall_le`: `Pr[X = 0] ≤ E[X²]/(E X)² - 1`, where `E[X²]` is a double
  sum over `Aᵢ ∪ Aⱼ` (`ex_cnt_sq`).

For `G(n, p)` the edges at vertex `i` (`star i`) number `n - 1`, and two stars share one edge.
With `μ = n (1 - p)^(n-1)`, the expected number of isolated vertices, this gives:

* `IsolatedVertices.pr_exists_isolated_le`: `Pr[some vertex isolated] ≤ μ`.
* `IsolatedVertices.pr_no_isolated_le`: `Pr[no vertex isolated] ≤ 1/μ + p/(1-p)`.

These are the two halves of the sharp threshold at `p = (log n)/n` for isolated vertices.

## References

* P. Erdős and A. Rényi, *On random graphs I*, Publ. Math. Debrecen 6 (1959).
* N. Alon and J. Spencer, *The Probabilistic Method*, Chapter 4.
-/

open Finset Janson

namespace IsolatedVertices

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → ℝ}

/-- All coordinates in `B` are absent. -/
def absent (B : Finset V) (x : V → Bool) : Prop := ∀ v ∈ B, x v = false

instance (B : Finset V) : DecidablePred (absent B) := fun _ => by
  unfold absent; infer_instance

theorem pr_absent (B : Finset V) : pr p (absent B) = ∏ v ∈ B, (1 - p v) := by
  set g : V → Bool → ℝ := fun v b => if v ∈ B then (if b then 0 else 1) else 1
  have hind : ∀ x, ind (absent B) x = ∏ v, g v (x v) := by
    intro x
    simp only [ind, absent, g]
    rw [← prod_filter]
    split_ifs with h
    · refine (prod_eq_one fun v hv => ?_).symm
      simp [h v (by simpa using hv)]
    · push Not at h
      obtain ⟨v, hv, hxv⟩ := h
      refine (prod_eq_zero (i := v) (by simpa using hv) ?_).symm
      simp [hxv]
  simp only [pr, ex, hind, wt, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v b => q p v b * g v b),
    ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ B)]
  rw [prod_eq_one (s := univ.filter fun v => v ∉ B) fun v hv => by
    simp [g, (mem_filter.1 hv).2, q]]
  rw [mul_one, filter_mem_eq_inter, univ_inter]
  refine prod_congr rfl fun v hv => ?_
  simp [g, hv, q]

theorem ind_absent_mul (B C : Finset V) (x : V → Bool) :
    ind (absent B) x * ind (absent C) x = ind (absent (B ∪ C)) x := by
  have h : absent (B ∪ C) x ↔ absent B x ∧ absent C x :=
    ⟨fun h => ⟨fun v hv => h v (mem_union_left _ hv), fun v hv => h v (mem_union_right _ hv)⟩,
      fun h v hv => (mem_union.1 hv).elim (h.1 v) (h.2 v)⟩
  by_cases hB : absent B x <;> by_cases hC : absent C x <;> simp [ind, hB, hC, h]

theorem ex_add (F G : (V → Bool) → ℝ) : ex p (fun x => F x + G x) = ex p F + ex p G := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_const_mul (c : ℝ) (F : (V → Bool) → ℝ) : ex p (fun x => c * F x) = c * ex p F := by
  simp only [ex, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

section Moments

variable {I : Type*} [Fintype I] (A : I → Finset V)

/-- The number of `i` with all of `A i` absent (e.g. the number of isolated vertices). -/
noncomputable def cnt (x : V → Bool) : ℝ := ∑ i, ind (absent (A i)) x

theorem ex_cnt : ex p (cnt A) = ∑ i, ∏ v ∈ A i, (1 - p v) := by
  unfold cnt
  rw [ex_sum]
  exact sum_congr rfl fun i _ => pr_absent (A i)

theorem ex_cnt_sq :
    ex p (fun x => cnt A x ^ 2) = ∑ i, ∑ j, ∏ v ∈ A i ∪ A j, (1 - p v) := by
  have h : (fun x => cnt A x ^ 2) = fun x => ∑ i, ∑ j, ind (absent (A i ∪ A j)) x := by
    funext x
    simp only [cnt, sq, sum_mul_sum, ind_absent_mul]
  rw [h, ex_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ex_sum]
  exact sum_congr rfl fun j _ => pr_absent _

variable (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
include hp0 hp1

/-- **First moment**: `Pr[some Aᵢ entirely absent] ≤ ∑ᵢ ∏_{v ∈ Aᵢ} (1 - p v)`. -/
theorem pr_exists_le [DecidablePred fun x => ∃ i, absent (A i) x] :
    pr p (fun x => ∃ i, absent (A i) x) ≤ ∑ i, ∏ v ∈ A i, (1 - p v) := by
  classical
  rw [← ex_cnt]
  refine ex_le_ex hp0 hp1 fun x => ?_
  simp only [ind, cnt]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc (1 : ℝ) = ind (absent (A i)) x := by simp [ind, hi]
      _ ≤ ∑ j, ind (absent (A j)) x :=
        single_le_sum (f := fun j => ind (absent (A j)) x) (fun j _ => ind_nonneg _ _)
          (mem_univ i)
  · exact sum_nonneg fun j _ => ind_nonneg _ _

/-- **Second moment**: `Pr[no Aᵢ entirely absent] ≤ E[X²]/μ² - 1` with `μ = E[X]`. -/
theorem pr_forall_le [DecidablePred fun x => ∀ i, ¬absent (A i) x]
    (hμ : 0 < ∑ i, ∏ v ∈ A i, (1 - p v)) :
    pr p (fun x => ∀ i, ¬absent (A i) x) ≤
      (∑ i, ∑ j, ∏ v ∈ A i ∪ A j, (1 - p v)) / (∑ i, ∏ v ∈ A i, (1 - p v)) ^ 2 - 1 := by
  classical
  set μ := ∑ i, ∏ v ∈ A i, (1 - p v)
  have key : pr p (fun x => ∀ i, ¬absent (A i) x) ≤
      ex p (fun x => (1 / μ ^ 2) * (cnt A x ^ 2 + (-2 * μ) * cnt A x + μ ^ 2)) := by
    refine ex_le_ex hp0 hp1 fun x => ?_
    simp only [ind]
    split_ifs with h
    · have h0 : cnt A x = 0 := sum_eq_zero fun i _ => by simp [ind, h i]
      rw [h0]
      simp [hμ.ne']
    · have : cnt A x ^ 2 + -2 * μ * cnt A x + μ ^ 2 = (cnt A x - μ) ^ 2 := by ring
      rw [this]
      positivity
  refine key.trans (le_of_eq ?_)
  rw [ex_const_mul, ex_add, ex_add, ex_const_mul, ex_const, ex_cnt_sq, ex_cnt]
  field_simp
  ring

end Moments

/-! ### The Erdős–Rényi graph `G(n, p)` -/

section ER

variable {n : ℕ}

/-- The edges of `Kₙ` at the vertex `i`. -/
def star (i : Fin n) : Finset (Sym2 (Fin n)) := univ.filter fun e => i ∈ e ∧ ¬e.IsDiag

theorem star_eq (i : Fin n) : star i = (univ.erase i).image fun j => s(i, j) := by
  ext e
  simp only [star, mem_filter, mem_univ, true_and, mem_image, mem_erase, ne_eq]
  constructor
  · rintro ⟨hi, hd⟩
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hi
    exact ⟨b, ⟨fun h => hd (by simp [h]), trivial⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Sym2.mem_mk_left _ _, by simpa [eq_comm] using hb⟩

theorem card_star (i : Fin n) : (star i).card = n - 1 := by
  rw [star_eq, card_image_of_injective _ fun a b h => Sym2.congr_right.1 h, card_erase_of_mem
    (mem_univ _), card_univ, Fintype.card_fin]

theorem star_inter {i j : Fin n} (h : i ≠ j) : star i ∩ star j = {s(i, j)} := by
  ext e
  simp only [star, mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨⟨hi, -⟩, hj, -⟩
    exact (Sym2.mem_and_mem_iff h).1 ⟨hi, hj⟩
  · rintro rfl
    have hd : ¬(s(i, j)).IsDiag := by simpa using h
    exact ⟨⟨Sym2.mem_mk_left _ _, hd⟩, Sym2.mem_mk_right _ _, hd⟩

theorem card_star_union {i j : Fin n} (h : i ≠ j) :
    (star i ∪ star j).card = 2 * (n - 1) - 1 := by
  have := card_union_add_card_inter (star i) (star j)
  rw [star_inter h, card_singleton, card_star, card_star] at this
  omega

variable {p₀ : ℝ}

theorem sum_star (p₀ : ℝ) :
    ∑ i : Fin n, ∏ _e ∈ star i, (1 - p₀) = n * (1 - p₀) ^ (n - 1) := by
  simp [card_star]

theorem sum_sum_star (hn : 2 ≤ n) (hp : p₀ < 1) :
    ∑ i : Fin n, ∑ j : Fin n, ∏ _e ∈ star i ∪ star j, (1 - p₀) =
      n * (1 - p₀) ^ (n - 1) + n * (n - 1) * (1 - p₀) ^ (n - 1) * (1 - p₀) ^ (n - 1) /
        (1 - p₀) := by
  have h1 : (1 - p₀) ≠ 0 := by linarith
  have hsum : ∀ i : Fin n, ∑ j : Fin n, ∏ _e ∈ star i ∪ star j, (1 - p₀) =
      (1 - p₀) ^ (n - 1) + (n - 1) * ((1 - p₀) ^ (2 * (n - 1) - 1)) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i), union_self, prod_const, card_star]
    rw [sum_congr rfl fun j hj => by
      rw [prod_const, card_star_union (Ne.symm (ne_of_mem_erase hj))]]
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    simp
  rw [sum_congr rfl fun i _ => hsum i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : 2 * (n - 1) - 1 + 1 = (n - 1) + (n - 1) := by omega
  have : (1 - p₀) ^ (2 * (n - 1) - 1) = (1 - p₀) ^ (n - 1) * (1 - p₀) ^ (n - 1) / (1 - p₀) := by
    rw [eq_div_iff h1, ← pow_succ, he, pow_add]
  rw [this]
  ring

variable (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1)
include hp0 hp1

/-- **First moment for isolated vertices**: in `G(n, p)` (edge indicators on `Sym2 (Fin n)`;
loops are never looked at), `Pr[some vertex is isolated] ≤ n (1 - p)^(n-1)`. -/
theorem pr_exists_isolated_le :
    pr (fun _ => p₀) (fun x : Sym2 (Fin n) → Bool => ∃ i, absent (star i) x) ≤
      n * (1 - p₀) ^ (n - 1) := by
  rw [← sum_star p₀]
  exact pr_exists_le star (fun _ => hp0) fun _ => hp1

/-- **Second moment for isolated vertices**: with `μ = n (1 - p)^(n-1)`,
`Pr[G(n, p) has no isolated vertex] ≤ 1/μ + p/(1-p)`. -/
theorem pr_no_isolated_le (hn : 2 ≤ n) (hp : p₀ < 1) :
    pr (fun _ => p₀) (fun x : Sym2 (Fin n) → Bool => ∀ i, ¬absent (star i) x) ≤
      1 / (n * (1 - p₀) ^ (n - 1)) + p₀ / (1 - p₀) := by
  have h1 : 0 < 1 - p₀ := by linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have ha : 0 < (1 - p₀) ^ (n - 1) := pow_pos h1 _
  have hμ : 0 < ∑ i : Fin n, ∏ _e ∈ star i, (1 - p₀) := by
    rw [sum_star]
    positivity
  refine (pr_forall_le star (fun _ => hp0) (fun _ => hp1) hμ).trans ?_
  rw [sum_sum_star hn hp, sum_star]
  set a := (1 - p₀) ^ (n - 1)
  have hn1 : ((n : ℝ) - 1) / n ≤ 1 := by
    rw [div_le_one hn0]
    linarith
  have key : (n * a + n * (n - 1) * a * a / (1 - p₀)) / (n * a) ^ 2 - 1 =
      1 / (n * a) + ((n - 1) / n) / (1 - p₀) - 1 := by
    field_simp
  have hp' : p₀ / (1 - p₀) = 1 / (1 - p₀) - 1 := by
    field_simp
    ring
  rw [key, hp']
  have : ((n : ℝ) - 1) / n / (1 - p₀) ≤ 1 / (1 - p₀) := div_le_div_of_nonneg_right hn1 h1.le
  linarith

end ER

end IsolatedVertices
