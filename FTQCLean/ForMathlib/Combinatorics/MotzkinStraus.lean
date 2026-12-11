/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Motzkin–Straus theorem

The *Lagrangian* of a graph `G` at a probability vector `x` is `∑_{u ~ v} x_u x_v`, here summed
over ordered pairs (`MotzkinStraus.lag`, twice the usual normalisation).

**Theorem** (`MotzkinStraus.lag_le`, `MotzkinStraus.lag_clique`; Motzkin and Straus 1965). If `G`
has no `(r + 1)`-clique then `lag x ≤ 1 - 1/r` for every probability vector `x`, with equality for
the uniform vector on an `r`-clique. So the maximum of the Lagrangian over the simplex is
`1 - 1/ω(G)`.

**Corollary** (`MotzkinStraus.two_mul_card_edgeFinset_le`). Turán's bound: a `K_{r+1}`-free graph
on `n` vertices has at most `(1 - 1/r) n² / 2` edges (evaluate at the uniform vector).

**Proof.** Induction on the size of the support of `x`. If the support is a clique, it has at most
`r` vertices, and `lag x ≤ (∑ x)² - ∑ x² ≤ 1 - 1/r` by Cauchy–Schwarz. Otherwise take
non-adjacent `u ≠ v` in the support; moving all the mass of `u` to `v` changes the Lagrangian by
`2 x_u (∂_v - ∂_u)`, with no quadratic term since `u ≁ v` (`MotzkinStraus.lag_shift`). Moving in
the direction of the larger partial derivative does not decrease `lag`, and shrinks the support.

## References

* T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a theorem of Turán*,
  Canad. J. Math. 17 (1965).
-/

open Finset

namespace MotzkinStraus

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency matrix entry. -/
noncomputable def a (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The (ordered) Lagrangian `∑_{u ~ v} x_u x_v` of `G`; twice the usual one. -/
noncomputable def lag (x : V → ℝ) : ℝ := ∑ u, ∑ v, a G u v * x u * x v

/-- The support of `x`. -/
noncomputable def supp (x : V → ℝ) : Finset V := univ.filter fun v => x v ≠ 0

/-- The direction moving mass from `u` to `v`. -/
noncomputable def dir [DecidableEq V] (u v w : V) : ℝ :=
  (if w = v then 1 else 0) - (if w = u then 1 else 0)

variable {G}

omit [Fintype V] in
theorem a_symm (u v : V) : a G u v = a G v u := by
  simp only [a, G.adj_comm]

omit [Fintype V] in
theorem a_self (u : V) : a G u u = 0 := by simp [a]

/-- Moving mass `t` from `u` to `v`, for non-adjacent `u ≠ v`, changes the Lagrangian linearly. -/
theorem lag_shift [DecidableEq V] (x : V → ℝ) {u v : V} (huv : ¬ G.Adj u v) (t : ℝ) :
    lag G (fun w => x w + t * dir u v w) =
      lag G x + 2 * t * (∑ w, a G v w * x w - ∑ w, a G u w * x w) := by
  set d : V → ℝ := dir u v with hd
  have h1 : ∀ p : V, ∑ q, a G p q * d q = a G p v - a G p u := by
    intro p
    simp only [d, dir, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte]
  have h2 : ∑ p, ∑ q, a G p q * d p * d q = 0 := by
    have : ∀ p, ∑ q, a G p q * d p * d q = d p * (a G p v - a G p u) := by
      intro p
      rw [← h1 p, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [sum_congr rfl fun p _ => this p]
    simp only [d, dir, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
      ↓reduceIte, a_self]
    have : a G u v = 0 := by simp [a, huv]
    rw [this, a_symm v u, this]
    ring
  have h3 : ∑ p, ∑ q, a G p q * x p * d q = ∑ w, a G v w * x w - ∑ w, a G u w * x w := by
    have : ∀ p, ∑ q, a G p q * x p * d q = x p * (a G p v - a G p u) := by
      intro p
      rw [← h1 p, mul_sum]
      exact sum_congr rfl fun q _ => by ring
    rw [sum_congr rfl fun p _ => this p, ← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by rw [a_symm p v, a_symm p u]; ring
  have h4 : ∑ p, ∑ q, a G p q * d p * x q = ∑ w, a G v w * x w - ∑ w, a G u w * x w := by
    rw [← h3, sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [a_symm]; ring
  unfold lag
  have : ∀ p q, a G p q * (x p + t * d p) * (x q + t * d q) =
      a G p q * x p * x q + t * (a G p q * x p * d q) + t * (a G p q * d p * x q) +
        t ^ 2 * (a G p q * d p * d q) := fun p q => by ring
  simp only [this, sum_add_distrib, ← mul_sum, h2, h3, h4]
  ring

/-- For `x ≥ 0`, `lag x ≤ (∑ x)² - ∑ x²`. -/
theorem lag_le_sq_sub (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    lag G x ≤ (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
  classical
  have h : ∀ u v, a G u v * x u * x v ≤ x u * x v - (if u = v then x u * x v else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [a_self]
    · simp only [huv, ↓reduceIte, sub_zero, a]
      split_ifs
      · simp
      · simp only [zero_mul]; exact mul_nonneg (hx u) (hx v)
  calc lag G x ≤ ∑ u, ∑ v, (x u * x v - (if u = v then x u * x v else 0)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => h u v
    _ = (∑ v, x v) ^ 2 - ∑ v, x v ^ 2 := by
        simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sq, sum_mul_sum]

/-- **The Motzkin–Straus theorem** (upper bound). If `G` has no `(r + 1)`-clique, then
`∑_{u ~ v} x_u x_v ≤ 1 - 1/r` (sum over ordered pairs) for every probability vector `x`. -/
theorem lag_le {r : ℕ} (hG : G.CliqueFree (r + 1)) (x : V → ℝ)
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) : lag G x ≤ 1 - 1 / r := by
  classical
  induction hn : #(supp x) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hcl : ∀ u ∈ supp x, ∀ v ∈ supp x, u ≠ v → G.Adj u v
  · have hk : #(supp x) ≤ r := by
      by_contra h
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq (show r + 1 ≤ #(supp x) by omega)
      exact hG t ⟨fun u hu v hv huv => hcl u (hts hu) v (hts hv) huv, htc⟩
    have hsum : ∑ v ∈ supp x, x v = 1 := by
      rw [← hx1, supp, sum_filter_ne_zero]
    have hk1 : 0 < #(supp x) := by
      rw [card_pos]
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, sum_empty] at hsum
      exact zero_ne_one hsum
    have hCS : (∑ v ∈ supp x, x v) ^ 2 ≤ #(supp x) * ∑ v ∈ supp x, x v ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsq : ∑ v ∈ supp x, x v ^ 2 ≤ ∑ v, x v ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    rw [hsum, one_pow] at hCS
    have hlag := lag_le_sq_sub (G := G) x hx0
    rw [hx1, one_pow] at hlag
    have hkr : (#(supp x) : ℝ) ≤ r := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < #(supp x) := by exact_mod_cast hk1
    have : 1 / (r : ℝ) ≤ 1 / #(supp x) := one_div_le_one_div_of_le hk0 hkr
    have : 1 / (#(supp x) : ℝ) ≤ ∑ v, x v ^ 2 := by
      rw [div_le_iff₀ hk0]
      have := mul_le_mul_of_nonneg_left hsq hk0.le
      linarith
    linarith
  · push Not at hcl
    have step : ∀ u v, u ∈ supp x → v ∈ supp x → u ≠ v → ¬ G.Adj u v →
        ∑ w, a G u w * x w ≤ ∑ w, a G v w * x w → lag G x ≤ 1 - 1 / r := by
      intro u v hu hv huv hadj hg
      set x' : V → ℝ := fun w => x w + x u * dir u v w with hx'
      have hdu : dir u v u = -1 := by simp [dir, huv]
      have hdv : dir u v v = 1 := by simp [dir, Ne.symm huv]
      have hdw : ∀ w, w ≠ u → w ≠ v → dir u v w = 0 := fun w h1 h2 => by simp [dir, h1, h2]
      have hx'0 : ∀ w, 0 ≤ x' w := by
        intro w
        by_cases hwu : w = u
        · subst hwu; simp [x', hdu]
        by_cases hwv : w = v
        · subst hwv; simp only [x', hdv, mul_one]; linarith [hx0 u, hx0 w]
        · simp only [x', hdw w hwu hwv, mul_zero, add_zero]; exact hx0 w
      have hx'1 : ∑ w, x' w = 1 := by
        simp only [x', sum_add_distrib, ← mul_sum, dir, sum_sub_distrib, sum_ite_eq', mem_univ,
          ↓reduceIte, sub_self, mul_zero, add_zero, hx1]
      have hsupp : supp x' ⊆ (supp x).erase u := by
        intro w hw
        simp only [supp, mem_filter, mem_univ, true_and] at hw
        refine mem_erase.2 ⟨fun hwu => hw ?_, ?_⟩
        · subst hwu; simp [x', hdu]
        · by_cases hwv : w = v
          · exact hwv ▸ hv
          · by_cases hwu : w = u
            · subst hwu; simp [x', hdu] at hw
            · simp only [supp, mem_filter, mem_univ, true_and]
              simpa [x', hdw w hwu hwv] using hw
      have hlt : #(supp x') < n := by
        rw [← hn]
        exact (card_le_card hsupp).trans_lt (card_erase_lt_of_mem hu)
      have hl := lag_shift x hadj (x u)
      have hxu : 0 ≤ x u := hx0 u
      have := ih _ hlt x' hx'0 hx'1 rfl
      rw [hl] at this
      nlinarith
    obtain ⟨u, hu, v, hv, huv, hadj⟩ := hcl
    rcases le_total (∑ w, a G u w * x w) (∑ w, a G v w * x w) with h | h
    · exact step u v hu hv huv hadj h
    · exact step v u hv hu (Ne.symm huv) (fun h' => hadj h'.symm) h

/-- The Motzkin–Straus bound is attained by the uniform vector on an `r`-clique. -/
theorem lag_clique [DecidableEq V] {r : ℕ} {s : Finset V} (hs : G.IsNClique r s) (hr : 0 < r) :
    lag G (fun v => if v ∈ s then 1 / r else 0) = 1 - 1 / r := by
  have hterm : ∀ u v, a G u v * (if u ∈ s then 1 / (r : ℝ) else 0) *
      (if v ∈ s then 1 / (r : ℝ) else 0) =
      if u ∈ s ∧ v ∈ s ∧ u ≠ v then 1 / (r : ℝ) ^ 2 else 0 := by
    intro u v
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s <;> simp only [hu, hv, ↓reduceIte, mul_zero,
      zero_mul, true_and, false_and, and_false]
    by_cases huv : u = v
    · subst huv; simp [a_self]
    · simp only [a, hs.isClique hu hv huv, ↓reduceIte, ne_eq, huv, not_false_eq_true]
      ring
  unfold lag
  simp only [hterm]
  have : ∀ u, (∑ v, if u ∈ s ∧ v ∈ s ∧ u ≠ v then 1 / (r : ℝ) ^ 2 else 0) =
      if u ∈ s then (r - 1) / (r : ℝ) ^ 2 else 0 := by
    intro u
    by_cases hu : u ∈ s
    · simp only [hu, true_and, ↓reduceIte]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (univ.filter fun v => v ∈ s ∧ u ≠ v) = s.erase u := by
        ext v; simp [and_comm, eq_comm]
      rw [this, card_erase_of_mem hu, hs.card_eq, Nat.cast_sub (by omega)]
      push_cast
      ring
    · simp [hu]
  simp only [this]
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, hs.card_eq]
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

/-- **Turán's bound from Motzkin–Straus.** A `K_{r+1}`-free graph on `n` vertices has at most
`(1 - 1/r) n² / 2` edges. -/
theorem two_mul_card_edgeFinset_le {r : ℕ} (hG : G.CliqueFree (r + 1)) :
    (2 * #G.edgeFinset : ℝ) ≤ (1 - 1 / r) * Fintype.card V ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have h := G.sum_degrees_eq_twice_card_edges
    rw [univ_eq_empty, sum_empty] at h
    rw [hV]
    have : #G.edgeFinset = 0 := by omega
    simp [this]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
  have h := lag_le hG (fun _ => 1 / (Fintype.card V : ℝ)) (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; field_simp)
  have hlag : lag G (fun _ => 1 / (Fintype.card V : ℝ)) =
      (1 / (Fintype.card V : ℝ)) ^ 2 * (2 * #G.edgeFinset : ℝ) := by
    have hdeg : ∀ u, ∑ v, a G u v = G.degree u := by
      intro u
      simp only [a, sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.neighborFinset_eq_filter]
    have : lag G (fun _ => 1 / (Fintype.card V : ℝ)) =
        (1 / (Fintype.card V : ℝ)) ^ 2 * ∑ u, ∑ v, a G u v := by
      unfold lag
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [this]
    simp only [hdeg]
    rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
    push_cast
    ring
  rw [hlag] at h
  have hn2 : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by positivity
  have : (2 * #G.edgeFinset : ℝ) = (Fintype.card V : ℝ) ^ 2 *
      ((1 / (Fintype.card V : ℝ)) ^ 2 * (2 * #G.edgeFinset : ℝ)) := by
    field_simp
  rw [this, mul_comm (1 - 1 / (r : ℝ))]
  exact mul_le_mul_of_nonneg_left h hn2.le

end MotzkinStraus
